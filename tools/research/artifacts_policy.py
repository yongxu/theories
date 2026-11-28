#!/usr/bin/env python3
"""Git-object artifact admission policy for the Becoming repository.

AI-written (28 November 2026). Pure Python 3 standard library only, `-B -O` safe.

Prevents disposable verification snapshots (`*-checks/`, `verification-history/`,
`verification-runs/`), build products (`.build/`, `.lake/`, `.olean`, `.ilean`),
and oversized unapproved blobs (> 10,000,000 bytes) from entering Git via staged
index entries, committed trees, or intermediate commits in a range.

Supports an explicit, non-growing grandfather baseline keyed by exact
`(path, git_object_id)` so deleting legacy debt always succeeds while adding any
new forbidden path, modifying an existing forbidden path, or renaming an old blob
fails closed.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Iterable

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]

MAX_BLOB_BYTES = 10_000_000  # 10 MB decimal

# Narrowly scoped generated-index size ceilings for pre-existing repo-wide JSON
# indexes that legitimately exceed 10 MB when regenerated on Lean additions.
# Every other path in the repository remains capped strictly at `MAX_BLOB_BYTES`.
EXPLICIT_PATH_MAX_BYTES: dict[str, int] = {
    "theories/becoming/results/data/lean-index.json": 25_000_000,
}

FORBIDDEN_DIR_NAMES = frozenset({
    "verification-history",
    "verification-runs",
    ".build",
    ".lake",
})

FORBIDDEN_EXTS = frozenset({
    ".olean",
    ".ilean",
})

# Legitimate JSON/doc filenames such as `crosswalk-checks.json` are files, NOT directories.
# Only directory components ending in `-checks` are forbidden snapshot trees.
FORBIDDEN_DIR_SUFFIX = "-checks"


class ArtifactPolicyError(RuntimeError):
    """Fail-closed error when Git inspection or policy input is malformed."""


def _git_bytes(root: Path, *args: str) -> bytes:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise ArtifactPolicyError(f"git {' '.join(args)} failed (rc={proc.returncode}): {err}")
    return proc.stdout


def classify_path(rel_path: str) -> list[str]:
    """Return rule codes triggered solely by `rel_path` (POSIX-style relative path)."""
    reasons: list[str] = []
    parts = [p for p in rel_path.split("/") if p]
    if not parts:
        return reasons
    dirs, filename = parts[:-1], parts[-1]
    for d in dirs:
        if d in FORBIDDEN_DIR_NAMES:
            reasons.append(f"forbidden_dir:{d}")
        elif d.endswith(FORBIDDEN_DIR_SUFFIX):
            reasons.append("forbidden_dir:*-checks")
    for ext in FORBIDDEN_EXTS:
        if filename.endswith(ext):
            reasons.append(f"forbidden_ext:{ext}")
    return sorted(set(reasons))


def _blob_sizes(root: Path, oids: Iterable[str]) -> dict[str, int]:
    unique = sorted(set(oids))
    if not unique:
        return {}
    proc = subprocess.run(
        ["git", "cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)"],
        cwd=str(root),
        input=("\n".join(unique) + "\n").encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise ArtifactPolicyError(f"git cat-file --batch-check failed: {err}")
    sizes: dict[str, int] = {}
    for line in proc.stdout.decode("utf-8", errors="replace").splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] == "blob":
            sizes[parts[0]] = int(parts[2])
    return sizes


def load_tree_entries(root: Path, treeish: str) -> list[tuple[str, str, int]]:
    """Return `(rel_path, oid, size)` for every blob in `treeish` (NUL-safe)."""
    raw = _git_bytes(root, "ls-tree", "-r", "-l", "-z", treeish)
    out: list[tuple[str, str, int]] = []
    for rec in raw.split(b"\0"):
        if not rec:
            continue
        tab = rec.find(b"\t")
        if tab < 0:
            raise ArtifactPolicyError(f"Malformed ls-tree record: {rec!r}")
        meta = rec[:tab].decode("utf-8", errors="replace").split()
        if len(meta) < 4:
            raise ArtifactPolicyError(f"Malformed ls-tree metadata: {meta!r}")
        _mode, obj_type, oid, size_str = meta[0], meta[1], meta[2], meta[3]
        if obj_type != "blob":
            continue
        rel_path = rec[tab + 1 :].decode("utf-8", errors="surrogateescape")
        out.append((rel_path, oid, int(size_str)))
    return out


def load_staged_entries(root: Path) -> tuple[list[tuple[str, str, int]], list[str]]:
    """Return `(entries, conflict_paths)` from the Git index (`git ls-files -s -z`)."""
    raw = _git_bytes(root, "ls-files", "-s", "-z")
    parsed: list[tuple[str, str]] = []
    conflicts: list[str] = []
    for rec in raw.split(b"\0"):
        if not rec:
            continue
        tab = rec.find(b"\t")
        if tab < 0:
            raise ArtifactPolicyError(f"Malformed ls-files record: {rec!r}")
        meta = rec[:tab].decode("utf-8", errors="replace").split()
        if len(meta) < 3:
            raise ArtifactPolicyError(f"Malformed ls-files metadata: {meta!r}")
        mode, oid, stage = meta[0], meta[1], meta[2]
        rel_path = rec[tab + 1 :].decode("utf-8", errors="surrogateescape")
        if stage != "0":
            conflicts.append(rel_path)
            continue
        if mode == "160000":  # gitlink submodule
            continue
        parsed.append((rel_path, oid))
    sizes = _blob_sizes(root, (oid for _, oid in parsed))
    entries = [(path, oid, sizes.get(oid, 0)) for path, oid in parsed]
    return entries, sorted(set(conflicts))


def grandfather_set_from_ref(root: Path, ref: str) -> set[tuple[str, str]]:
    """Exact `(path, oid)` pairs already present in `ref` (e.g. `HEAD` or baseline commit)."""
    return {(path, oid) for path, oid, _ in load_tree_entries(root, ref)}


def evaluate_entries(
    entries: Iterable[tuple[str, str, int]],
    *,
    grandfather: set[tuple[str, str]] | None = None,
    max_bytes: int = MAX_BLOB_BYTES,
) -> list[dict]:
    """Check `(path, oid, size)` entries; return list of violation dicts."""
    gf = grandfather or set()
    violations: list[dict] = []
    for path, oid, size in entries:
        reasons = classify_path(path)
        limit = EXPLICIT_PATH_MAX_BYTES.get(path, max_bytes)
        if size > limit:
            reasons.append(f"blob_over_limit:{size}>{limit}")
        if not reasons:
            continue
        if (path, oid) in gf:
            continue
        violations.append({
            "path": path,
            "oid": oid,
            "size": size,
            "reasons": reasons,
        })
    violations.sort(key=lambda v: (v["path"], v["oid"]))
    return violations


def check_staged(
    root: Path = ROOT,
    *,
    grandfather_ref: str | None = "HEAD",
    max_bytes: int = MAX_BLOB_BYTES,
) -> dict:
    entries, conflicts = load_staged_entries(root)
    gf: set[tuple[str, str]] = set()
    if grandfather_ref:
        probe = subprocess.run(
            ["git", "rev-parse", "--verify", "--quiet", grandfather_ref + "^{tree}"],
            cwd=str(root),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            gf = grandfather_set_from_ref(root, grandfather_ref)
    violations = evaluate_entries(entries, grandfather=gf, max_bytes=max_bytes)
    return {
        "mode": "staged",
        "grandfather_ref": grandfather_ref if gf else None,
        "checked_entries": len(entries),
        "unresolved_conflicts": conflicts,
        "violation_count": len(violations),
        "violations": violations,
        "ok": not conflicts and not violations,
    }


def check_tree(
    root: Path = ROOT,
    treeish: str = "HEAD",
    *,
    grandfather_ref: str | None = None,
    max_bytes: int = MAX_BLOB_BYTES,
) -> dict:
    entries = load_tree_entries(root, treeish)
    gf = grandfather_set_from_ref(root, grandfather_ref) if grandfather_ref else set()
    violations = evaluate_entries(entries, grandfather=gf, max_bytes=max_bytes)
    return {
        "mode": "tree",
        "tree": treeish,
        "grandfather_ref": grandfather_ref,
        "checked_entries": len(entries),
        "violation_count": len(violations),
        "violations": violations,
        "ok": not violations,
    }


def _commit_introduced_blobs(root: Path, commit: str) -> list[tuple[str, str]]:
    """Return `(path, new_oid)` added or modified in `commit` relative to its first parent (or empty tree)."""
    parents_raw = _git_bytes(root, "rev-list", "--parents", "-n", "1", commit).decode("utf-8").strip().split()
    parents = parents_raw[1:]
    if not parents:
        raw = _git_bytes(root, "diff-tree", "--root", "-r", "--no-renames", "--raw", "-z", commit)
    else:
        raw = _git_bytes(root, "diff-tree", "-r", "--no-renames", "--raw", "-z", parents[0], commit)
    tokens = raw.split(b"\0")
    out: list[tuple[str, str]] = []
    i = 0
    # Skip leading commit header when --root is used (if present).
    if tokens and not tokens[0].startswith(b":") and b"\n" in tokens[0]:
        parts = tokens[0].split(b"\n", 1)
        tokens[0] = parts[1]
    while i + 1 < len(tokens):
        header = tokens[i]
        if not header:
            i += 1
            continue
        if not header.startswith(b":"):
            i += 1
            continue
        meta = header[1:].decode("utf-8", errors="replace").split()
        if len(meta) < 5:
            i += 2
            continue
        _old_mode, new_mode, _old_oid, new_oid, status = meta[0], meta[1], meta[2], meta[3], meta[4]
        path = tokens[i + 1].decode("utf-8", errors="surrogateescape")
        i += 2
        if status.startswith("D") or new_mode == "000000" or new_mode == "160000":
            continue
        out.append((path, new_oid))
    return out


def check_range(
    root: Path = ROOT,
    rev_range: str = "main..HEAD",
    *,
    grandfather_ref: str | None = None,
    max_bytes: int = MAX_BLOB_BYTES,
) -> dict:
    """Inspect every commit in `rev_range`, catching intermediate add-then-delete artifacts too."""
    commits_raw = _git_bytes(root, "rev-list", "--reverse", rev_range).decode("utf-8").splitlines()
    commits = [c.strip() for c in commits_raw if c.strip()]
    gf = grandfather_set_from_ref(root, grandfather_ref) if grandfather_ref else set()
    if grandfather_ref is None and ".." in rev_range:
        base_expr = rev_range.split("..", 1)[0]
        if base_expr:
            probe = subprocess.run(
                ["git", "rev-parse", "--verify", "--quiet", base_expr + "^{tree}"],
                cwd=str(root),
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            if probe.returncode == 0:
                gf = grandfather_set_from_ref(root, base_expr)
                grandfather_ref = base_expr

    all_introduced: list[tuple[str, str, str]] = []
    for commit in commits:
        for path, oid in _commit_introduced_blobs(root, commit):
            all_introduced.append((commit, path, oid))
    sizes = _blob_sizes(root, (oid for _, _, oid in all_introduced))
    violations: list[dict] = []
    for commit, path, oid in all_introduced:
        size = sizes.get(oid, 0)
        v_list = evaluate_entries([(path, oid, size)], grandfather=gf, max_bytes=max_bytes)
        for v in v_list:
            v["commit"] = commit
            violations.append(v)
    return {
        "mode": "range",
        "range": rev_range,
        "commits_checked": len(commits),
        "grandfather_ref": grandfather_ref,
        "violation_count": len(violations),
        "violations": violations,
        "ok": not violations,
    }


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--staged", action="store_true", help="Check the staged Git index")
    mode.add_argument("--tree", metavar="REF", help="Check a Git tree/commit (e.g. HEAD)")
    mode.add_argument("--range", metavar="A..B", help="Check all commits introduced in A..B")
    ap.add_argument(
        "--grandfather",
        metavar="REF",
        default=None,
        help="Optional ref whose exact (path, oid) entries are grandfathered legacy debt",
    )
    ap.add_argument(
        "--no-grandfather",
        action="store_true",
        help="Disable default grandfathering against HEAD / range base",
    )
    ap.add_argument("--max-bytes", type=int, default=MAX_BLOB_BYTES, help="Max new blob size in bytes")
    ap.add_argument("--limit", type=int, default=50, help="Max violations printed in JSON output")
    args = ap.parse_args(argv)

    try:
        if args.staged:
            gf = None if args.no_grandfather else (args.grandfather or "HEAD")
            res = check_staged(root, grandfather_ref=gf, max_bytes=args.max_bytes)
        elif args.tree:
            gf = None if args.no_grandfather else args.grandfather
            res = check_tree(root, args.tree, grandfather_ref=gf, max_bytes=args.max_bytes)
        else:
            gf = None if args.no_grandfather else args.grandfather
            res = check_range(root, args.range, grandfather_ref=gf, max_bytes=args.max_bytes)
    except ArtifactPolicyError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        return 2

    out = dict(res)
    if args.limit >= 0 and len(out.get("violations", [])) > args.limit:
        out["violations_truncated_to"] = args.limit
        out["violations"] = out["violations"][: args.limit]
    print(json.dumps(out, ensure_ascii=False, indent=2))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
