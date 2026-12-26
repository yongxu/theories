#!/usr/bin/env python3
"""Prune orphaned Lean build artifacts under <project>/.lake/build whose .lean source no longer exists.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert` statements).
Defaults to `--dry-run` (read-only); pass `--apply` to delete orphaned artifacts and now-empty
subdirectories strictly below `.lake/build/lib/lean/Dao` and `.lake/build/ir/Dao`.
Never touches `.lake/packages`, live modules, symlinks, or unknown file extensions.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import sys
import tomllib

# Explicit allowlist of Lake/Lean per-module build artifact suffixes.
# Sorted longest-first so compound suffixes (e.g. `.olean.hash`) match before shorter ones.
KNOWN_ARTIFACT_SUFFIXES: tuple[str, ...] = tuple(
    sorted(
        {
            ".olean",
            ".olean.hash",
            ".olean.server",
            ".olean.server.hash",
            ".olean.private",
            ".olean.private.hash",
            ".ilean",
            ".ilean.hash",
            ".ir",
            ".ir.hash",
            ".trace",
            ".ltar",
            ".ltar.hash",
            ".c",
            ".c.hash",
            ".c.trace",
            ".c.o",
            ".c.o.hash",
            ".c.o.export",
            ".c.o.export.hash",
            ".c.o.noexport",
            ".c.o.noexport.hash",
            ".bc",
            ".bc.hash",
            ".setup.json",
        },
        key=len,
        reverse=True,
    )
)

BUILD_ROOT_SUBDIRS: tuple[tuple[str, ...], ...] = (
    ("lib", "lean", "Dao"),
    ("ir", "Dao"),
)


@dataclass(frozen=True)
class PrunePlan:
    project_dir: Path
    dao_src_dir: Path
    live_module_count: int
    stale_files: tuple[Path, ...]
    stale_modules: tuple[str, ...]
    stale_bytes: int
    skipped_unknown: tuple[Path, ...]


def resolve_dao_src_dir(project_dir: Path, source_root: Path | None = None) -> Path:
    """Resolve the `Dao/` source directory for a Lake project (`formal/` or `formal/core-isolated/`)."""
    project_dir = project_dir.resolve()
    if source_root is not None:
        return source_root.resolve() / "Dao"
    lakefile = project_dir / "lakefile.toml"
    src_dir_rel = "."
    if lakefile.is_file():
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        raw = data.get("srcDir", ".")
        if not isinstance(raw, str) or not raw:
            raise ValueError(f"Invalid srcDir in {lakefile}: {raw!r}")
        src_dir_rel = raw
    return (project_dir / src_dir_rel).resolve() / "Dao"


def split_artifact_stem(filename: str) -> tuple[str, str] | None:
    """Return `(stem, suffix)` if `filename` has a known Lake/Lean artifact suffix, else `None`."""
    for suffix in KNOWN_ARTIFACT_SUFFIXES:
        if filename.endswith(suffix) and len(filename) > len(suffix):
            stem = filename[: -len(suffix)]
            if "." not in stem and stem:
                return stem, suffix
    return None


def _reject_symlink_chain(base: Path, parts: tuple[str, ...]) -> None:
    cur = base
    for part in parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"Refusing to traverse symlinked build path: {cur}")


def plan_prune(project_dir: Path, *, source_root: Path | None = None) -> PrunePlan:
    """Compute orphaned Dao artifacts under `<project_dir>/.lake/build` without modifying disk."""
    project_dir = project_dir.resolve()
    dao_src_dir = resolve_dao_src_dir(project_dir, source_root)
    if not dao_src_dir.is_dir() or dao_src_dir.is_symlink():
        raise ValueError(f"Dao source directory not found or is a symlink: {dao_src_dir}")

    live_modules: set[str] = set()
    for root, dirs, files in os.walk(dao_src_dir, followlinks=False):
        dirs[:] = sorted(d for d in dirs if not (Path(root) / d).is_symlink())
        rel_dir = Path(root).relative_to(dao_src_dir)
        for fname in sorted(files):
            if not fname.endswith(".lean"):
                continue
            fpath = Path(root) / fname
            if fpath.is_symlink():
                continue
            stem = fname[: -len(".lean")]
            if not stem:
                continue
            parts = ("Dao", *rel_dir.parts, stem) if rel_dir.parts else ("Dao", stem)
            live_modules.add(".".join(parts))

    if not live_modules:
        raise ValueError(f"Refusing to prune: zero live .lean files found under {dao_src_dir}")

    lake_dir = project_dir / ".lake"
    build_dir = lake_dir / "build"
    if lake_dir.is_symlink() or build_dir.is_symlink():
        raise ValueError(f"Refusing to traverse symlinked .lake/build under {project_dir}")

    stale_files: list[Path] = []
    stale_modules: set[str] = set()
    skipped_unknown: list[Path] = []
    stale_bytes = 0

    if not build_dir.is_dir():
        return PrunePlan(
            project_dir=project_dir,
            dao_src_dir=dao_src_dir,
            live_module_count=len(live_modules),
            stale_files=(),
            stale_modules=(),
            stale_bytes=0,
            skipped_unknown=(),
        )

    for rel_parts in BUILD_ROOT_SUBDIRS:
        _reject_symlink_chain(build_dir, rel_parts)
        dao_build_dir = build_dir.joinpath(*rel_parts)
        if not dao_build_dir.is_dir():
            continue
        for root, dirs, files in os.walk(dao_build_dir, followlinks=False):
            root_path = Path(root)
            kept_dirs: list[str] = []
            for d in sorted(dirs):
                dpath = root_path / d
                if dpath.is_symlink():
                    skipped_unknown.append(dpath)
                else:
                    kept_dirs.append(d)
            dirs[:] = kept_dirs

            rel_dir = root_path.relative_to(dao_build_dir)
            for fname in sorted(files):
                fpath = root_path / fname
                if fpath.is_symlink():
                    skipped_unknown.append(fpath)
                    continue
                parsed = split_artifact_stem(fname)
                if parsed is None:
                    skipped_unknown.append(fpath)
                    continue
                stem, _suffix = parsed
                mod_parts = ("Dao", *rel_dir.parts, stem) if rel_dir.parts else ("Dao", stem)
                mod_name = ".".join(mod_parts)
                if mod_name not in live_modules:
                    stale_files.append(fpath)
                    stale_modules.add(mod_name)
                    try:
                        stale_bytes += fpath.lstat().st_size
                    except OSError:
                        pass

    return PrunePlan(
        project_dir=project_dir,
        dao_src_dir=dao_src_dir,
        live_module_count=len(live_modules),
        stale_files=tuple(sorted(stale_files)),
        stale_modules=tuple(sorted(stale_modules)),
        stale_bytes=stale_bytes,
        skipped_unknown=tuple(sorted(skipped_unknown)),
    )


def apply_prune(plan: PrunePlan) -> tuple[int, int]:
    """Delete all stale files in `plan` and remove empty subdirectories below the Dao build roots.

    Returns `(deleted_files, deleted_dirs)`.
    """
    build_dir = plan.project_dir / ".lake" / "build"
    allowed_roots = tuple((build_dir.joinpath(*parts)).resolve() for parts in BUILD_ROOT_SUBDIRS)

    deleted_files = 0
    for fpath in plan.stale_files:
        if fpath.is_symlink():
            raise ValueError(f"Refusing to delete symlink: {fpath}")
        resolved_parent = fpath.parent.resolve()
        if not any(
            resolved_parent == root or root in resolved_parent.parents
            for root in allowed_roots
        ):
            raise ValueError(f"Refusing to delete path outside Dao build roots: {fpath}")
        fpath.unlink()
        deleted_files += 1

    deleted_dirs = 0
    for root in allowed_roots:
        if not root.is_dir() or root.is_symlink():
            continue
        # Walk bottom-up so nested empty directories collapse cleanly, never removing `root` itself.
        for cur, _dirs, _files in os.walk(root, topdown=False, followlinks=False):
            cur_path = Path(cur)
            if cur_path == root or cur_path.is_symlink():
                continue
            try:
                cur_path.rmdir()
                deleted_dirs += 1
            except OSError:
                pass

    return deleted_files, deleted_dirs


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Find and optionally remove orphaned Lean build artifacts under "
            "<project>/.lake/build whose .lean source no longer exists under Dao/."
        )
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--dry-run",
        action="store_true",
        default=True,
        help="Report orphaned artifacts without deleting anything (default).",
    )
    mode.add_argument(
        "--apply",
        action="store_true",
        default=False,
        help="Delete orphaned artifacts and now-empty Dao build subdirectories.",
    )
    parser.add_argument(
        "--project-dir",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Lake project directory (default: formal/; also works for formal/core-isolated).",
    )
    parser.add_argument(
        "--source-root",
        type=Path,
        default=None,
        help="Optional override for the directory containing Dao/ (default: lakefile.toml srcDir).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON summary.",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="List each orphaned module (and skipped unknown entries, if any).",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    try:
        plan = plan_prune(args.project_dir, source_root=args.source_root)
    except (OSError, ValueError, tomllib.TOMLDecodeError) as exc:
        print(f"prune_stale_oleans: error: {exc}", file=sys.stderr)
        return 1

    deleted_files = 0
    deleted_dirs = 0
    if args.apply:
        try:
            deleted_files, deleted_dirs = apply_prune(plan)
        except (OSError, ValueError) as exc:
            print(f"prune_stale_oleans: error while applying: {exc}", file=sys.stderr)
            return 1

    if args.json:
        payload = {
            "mode": "apply" if args.apply else "dry-run",
            "project_dir": str(plan.project_dir),
            "dao_src_dir": str(plan.dao_src_dir),
            "live_module_count": plan.live_module_count,
            "stale_module_count": len(plan.stale_modules),
            "stale_file_count": len(plan.stale_files),
            "stale_bytes": plan.stale_bytes,
            "skipped_unknown_count": len(plan.skipped_unknown),
            "deleted_files": deleted_files,
            "deleted_dirs": deleted_dirs,
            "stale_modules": list(plan.stale_modules),
        }
        print(json.dumps(payload, indent=2, sort_keys=True))
        return 0

    mb = plan.stale_bytes / (1024 * 1024)
    action = "Deleted" if args.apply else "Would delete"
    print(
        f"prune_stale_oleans ({'apply' if args.apply else 'dry-run'}): "
        f"{action} {len(plan.stale_files)} stale artifact files across "
        f"{len(plan.stale_modules)} orphaned modules ({mb:.2f} MiB) "
        f"under {plan.project_dir / '.lake/build'} "
        f"(live Dao modules: {plan.live_module_count}, skipped unknown: {len(plan.skipped_unknown)})"
    )
    if args.apply and deleted_dirs:
        print(f"prune_stale_oleans: removed {deleted_dirs} empty directories")
    if args.verbose:
        for mod in plan.stale_modules:
            print(f"  stale: {mod}")
        for unk in plan.skipped_unknown:
            print(f"  skipped (unknown): {unk}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
