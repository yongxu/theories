#!/usr/bin/env python3
"""Zero-build-check, worktree-free local fast-collaboration head (`integration/physics-frontier`).

Pure Python stdlib, `-B -O -W error`-safe (zero bare `assert`, zero literal home paths).
Advances a local integration head atomically via `git merge-tree --write-tree`,
`git commit-tree`, and compare-and-swap `git update-ref` with zero Lean builds,
zero extra worktrees/disk usage, and a strict global hotspot guard so `main` stays
gated by `HC1` + `CC2` while peer physics sessions collaborate at full speed.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import fcntl
import json
from pathlib import Path
import subprocess
import sys
from typing import Iterator

sys.dont_write_bytecode = True

DEFAULT_HEAD = "integration/physics-frontier"
DEFAULT_BASE = "main"
REPO_ROOT = Path(__file__).resolve().parents[2]

HOTSPOT_EXACT = frozenset({
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "theories/becoming/LIVING-LENSES.md",
    "theories/becoming/LIVING-LENSES.zh.md",
    "theories/becoming/results/KERNEL-INDEX.md",
    "theories/becoming/results/data/living-lenses.json",
    "theories/becoming/results/data/m5_retirement_manifest.json",
    "theories/becoming/ONE-PAGE.md",
    "theories/becoming/ONE-PAGE.zh.md",
    "theories/becoming/KERNEL.md",
    "theories/becoming/KERNEL.zh.md",
    "theories/becoming/topics/START-HERE.md",
    "theories/becoming/topics/START-HERE.zh.md",
    "_process/navigation/zh-editions.json",
    "FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "sources/README.md",
    "README.md",
    "README.zh.md",
    "RESULTS.md",
    "TESTS.md",
})

HOTSPOT_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/",
)


class FastHeadError(RuntimeError):
    """Structured error raised on invalid ref, hotspot violation, or merge conflict."""

    def __init__(self, code: str, message: str, details: dict | None = None) -> None:
        super().__init__(message)
        self.code = code
        self.details = details or {}


def _git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise FastHeadError(
            "git_error",
            f"git {' '.join(args)} failed: {(proc.stderr or proc.stdout).strip()}",
            {"returncode": proc.returncode},
        )
    return proc


def _resolve_ref(repo: Path, ref: str) -> str:
    proc = _git(repo, "rev-parse", "--verify", f"{ref}^{{commit}}", check=False)
    if proc.returncode != 0:
        raise FastHeadError("unknown_ref", f"Cannot resolve commit ref: {ref}")
    return proc.stdout.strip()


def _try_resolve_ref(repo: Path, ref: str) -> str | None:
    proc = _git(repo, "rev-parse", "--verify", f"{ref}^{{commit}}", check=False)
    return proc.stdout.strip() if proc.returncode == 0 else None


def _is_ancestor(repo: Path, anc: str, desc: str) -> bool:
    proc = _git(repo, "merge-base", "--is-ancestor", anc, desc, check=False)
    return proc.returncode == 0


@contextmanager
def _lock_head(repo: Path) -> Iterator[None]:
    proc = _git(repo, "rev-parse", "--git-common-dir")
    common = Path(proc.stdout.strip())
    if not common.is_absolute():
        common = (repo / common).resolve()
    lock_path = common / "physics-fast-head.lock"
    with open(lock_path, "a+", encoding="utf-8") as fh:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(fh.fileno(), fcntl.LOCK_UN)


def _changed_files_against_heads(
    repo: Path,
    head_sha: str,
    branch_sha: str,
    base_sha: str | None,
) -> list[str]:
    """Return paths modified by `branch_sha` excluding already-landed `head_sha` or `base_sha` commits.

    Prevents false-positive hotspot rejections when a peer branches off a newer `main`
    containing `HC1` registration commits that `integration/physics-frontier` has not synced yet.
    """
    mb_head = _git(repo, "merge-base", head_sha, branch_sha).stdout.strip()
    if base_sha is not None:
        mb_base_proc = _git(repo, "merge-base", base_sha, branch_sha, check=False)
        if mb_base_proc.returncode == 0:
            mb_base = mb_base_proc.stdout.strip()
            if _is_ancestor(repo, mb_head, mb_base):
                out = _git(repo, "diff", "--name-only", f"{mb_base}..{branch_sha}").stdout
                return [ln.strip() for ln in out.splitlines() if ln.strip()]
            if _is_ancestor(repo, mb_base, mb_head):
                out = _git(repo, "diff", "--name-only", f"{mb_head}..{branch_sha}").stdout
                return [ln.strip() for ln in out.splitlines() if ln.strip()]
            out = _git(
                repo,
                "log",
                "--no-merges",
                "--name-only",
                "--pretty=format:",
                branch_sha,
                "--not",
                head_sha,
                base_sha,
            ).stdout
            return sorted({ln.strip() for ln in out.splitlines() if ln.strip()})
    out = _git(repo, "diff", "--name-only", f"{mb_head}..{branch_sha}").stdout
    return [ln.strip() for ln in out.splitlines() if ln.strip()]


def _find_hotspot_violations(paths: list[str]) -> list[str]:
    bad: list[str] = []
    for p in paths:
        if p in HOTSPOT_EXACT or any(p.startswith(pref) for pref in HOTSPOT_PREFIXES):
            bad.append(p)
    return sorted(bad)


def _merge_tree_and_commit(
    repo: Path,
    head_ref: str,
    head_sha: str,
    other_sha: str,
    note: str,
) -> str:
    proc = _git(repo, "merge-tree", "--write-tree", "--name-only", head_sha, other_sha, check=False)
    lines = [ln for ln in proc.stdout.splitlines() if ln != ""]
    if proc.returncode != 0:
        conflicts = lines[1:] if len(lines) > 1 else []
        raise FastHeadError(
            "merge_conflict",
            f"Merge conflict while integrating {other_sha[:10]} into {head_ref}",
            {"conflicts": conflicts, "stderr": proc.stderr.strip()},
        )
    if not lines:
        raise FastHeadError("merge_tree_empty", "git merge-tree returned empty output")
    tree_sha = lines[0].strip()
    new_commit = _git(
        repo,
        "commit-tree",
        tree_sha,
        "-p",
        head_sha,
        "-p",
        other_sha,
        "-m",
        note,
    ).stdout.strip()
    _git(repo, "update-ref", f"refs/heads/{head_ref}", new_commit, head_sha)
    return new_commit


def cmd_status(repo: Path, head_ref: str, base_ref: str) -> dict:
    base_sha = _resolve_ref(repo, base_ref)
    head_sha = _resolve_ref(repo, head_ref)
    ahead = int(_git(repo, "rev-list", "--count", f"{base_sha}..{head_sha}").stdout.strip())
    peer_refs: dict[str, dict[str, object]] = {}
    for pattern in ("refs/heads/antigravity/cfp11*", "refs/heads/antigravity/cfp12*", "refs/heads/antigravity/cfp13*"):
        out = _git(repo, "for-each-ref", "--format=%(refname:short) %(objectname)", pattern).stdout
        for ln in out.splitlines():
            parts = ln.strip().split(None, 1)
            if len(parts) == 2:
                bname, bsha = parts
                merged = _is_ancestor(repo, bsha, head_sha)
                ahead_of_head = 0 if merged else int(
                    _git(repo, "rev-list", "--count", f"{head_sha}..{bsha}").stdout.strip()
                )
                peer_refs[bname] = {
                    "sha": bsha,
                    "merged_into_head": merged,
                    "ahead_of_head": ahead_of_head,
                }
    return {
        "status": "ok",
        "build_check": False,
        "base": base_ref,
        "base_sha": base_sha,
        "head": head_ref,
        "head_sha": head_sha,
        "ahead_of_base": ahead,
        "peer_branches": peer_refs,
    }


def cmd_land(
    repo: Path,
    branch: str,
    note: str,
    head_ref: str,
    allow_hotspots: bool,
    base_ref: str = DEFAULT_BASE,
) -> dict:
    with _lock_head(repo):
        head_sha = _resolve_ref(repo, head_ref)
        branch_sha = _resolve_ref(repo, branch)
        base_sha = _try_resolve_ref(repo, base_ref)

        if not allow_hotspots:
            changed = _changed_files_against_heads(repo, head_sha, branch_sha, base_sha)
            violations = _find_hotspot_violations(changed)
            if violations:
                raise FastHeadError(
                    "hotspot_violation",
                    f"Refusing {branch}: touches protected global hotspots: {', '.join(violations)}",
                    {"violations": violations},
                )

        if _is_ancestor(repo, branch_sha, head_sha):
            return {
                "status": "already_merged",
                "head": head_ref,
                "old_sha": head_sha,
                "new_sha": head_sha,
                "merged_branch": branch,
                "merged_sha": branch_sha,
                "build_check": False,
            }

        if _is_ancestor(repo, head_sha, branch_sha):
            _git(repo, "update-ref", f"refs/heads/{head_ref}", branch_sha, head_sha)
            return {
                "status": "fast_forwarded",
                "head": head_ref,
                "old_sha": head_sha,
                "new_sha": branch_sha,
                "merged_branch": branch,
                "merged_sha": branch_sha,
                "build_check": False,
            }

        new_sha = _merge_tree_and_commit(repo, head_ref, head_sha, branch_sha, note)
        return {
            "status": "merged",
            "head": head_ref,
            "old_sha": head_sha,
            "new_sha": new_sha,
            "merged_branch": branch,
            "merged_sha": branch_sha,
            "build_check": False,
        }


def cmd_sync_main(repo: Path, head_ref: str, base_ref: str) -> dict:
    with _lock_head(repo):
        head_sha = _resolve_ref(repo, head_ref)
        base_sha = _resolve_ref(repo, base_ref)

        if _is_ancestor(repo, base_sha, head_sha):
            return {
                "status": "already_synced",
                "head": head_ref,
                "old_sha": head_sha,
                "new_sha": head_sha,
                "base": base_ref,
                "base_sha": base_sha,
                "build_check": False,
            }

        if _is_ancestor(repo, head_sha, base_sha):
            _git(repo, "update-ref", f"refs/heads/{head_ref}", base_sha, head_sha)
            return {
                "status": "fast_forwarded",
                "head": head_ref,
                "old_sha": head_sha,
                "new_sha": base_sha,
                "base": base_ref,
                "base_sha": base_sha,
                "build_check": False,
            }

        note = f"fast-head: sync {base_ref} ({base_sha[:10]}) into {head_ref}"
        new_sha = _merge_tree_and_commit(repo, head_ref, head_sha, base_sha, note)
        return {
            "status": "synced",
            "head": head_ref,
            "old_sha": head_sha,
            "new_sha": new_sha,
            "base": base_ref,
            "base_sha": base_sha,
            "build_check": False,
        }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Zero-build-check fast integration head manager for physics frontier collaboration."
    )
    parser.add_argument("--repo", type=Path, default=REPO_ROOT, help="Git repository/worktree root.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_status = sub.add_parser("status", help="Show fast-head, main, and CFP11-13 peer branch status.")
    p_status.add_argument("--head", default=DEFAULT_HEAD)
    p_status.add_argument("--base", default=DEFAULT_BASE)

    p_land = sub.add_parser("land", help="Atomically merge a branch onto fast-head without build checks.")
    p_land.add_argument("--branch", required=True, help="Source branch or commit SHA to land.")
    p_land.add_argument("--note", required=True, help="Merge commit message.")
    p_land.add_argument("--head", default=DEFAULT_HEAD)
    p_land.add_argument("--base", default=DEFAULT_BASE)
    p_land.add_argument("--allow-hotspots", action="store_true", help="Bypass hotspot guard (tests only).")

    p_sync = sub.add_parser("sync-main", help="Sync main into fast-head without build checks.")
    p_sync.add_argument("--head", default=DEFAULT_HEAD)
    p_sync.add_argument("--base", default=DEFAULT_BASE)
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    repo = args.repo.resolve()
    try:
        if args.cmd == "status":
            payload = cmd_status(repo, args.head, args.base)
        elif args.cmd == "land":
            payload = cmd_land(repo, args.branch, args.note, args.head, args.allow_hotspots, args.base)
        elif args.cmd == "sync-main":
            payload = cmd_sync_main(repo, args.head, args.base)
        else:
            raise FastHeadError("unknown_cmd", f"Unsupported command: {args.cmd}")
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0
    except FastHeadError as exc:
        print(
            json.dumps(
                {
                    "status": "error",
                    "error_code": exc.code,
                    "message": str(exc),
                    "details": exc.details,
                },
                indent=2,
                ensure_ascii=False,
            )
        )
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
