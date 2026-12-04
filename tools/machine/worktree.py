#!/usr/bin/env python3
"""A new worktree as a copy-on-write clone of the main checkout: seconds, and almost no disk.

`git worktree add` writes every tracked file again: 3.7 GiB and some minutes for this repository, and thirty
worktrees stood at 98 GiB on 30 November 2026. On a file system that clones files (APFS), a file cloned from
the main checkout shares its blocks until one of the two is written. So this tool adds the worktree without
checking it out, clones into it the files of the main checkout's commit, and lets git set right the few files
that differ. Measured that day at load 35: 41,637 files in 36 seconds, 0.05 GiB.

  python3 -B tools/machine/worktree.py new PATH --branch NAME [--start REV] [--lake]
  python3 -B tools/machine/worktree.py new PATH --detach [--start REV] [--lake]

The result is an ordinary worktree, clean at REV (the main checkout's HEAD by default), whatever the main
checkout held uncommitted: an edit another session left there is cloned and then put back to the commit, in
the new worktree only; an untracked file is never cloned, nor one staged there and not yet committed. With
--lake the Lean folder's `.lake/packages` and `.lake/build` are cloned too, so
`lake +<toolchain> -d <Lean folder> build` only brings them up to date.
Where files cannot be cloned (another file system), it is `git worktree add` as before, and --lake clones nothing.

The packages are cloned, never linked. On 30 November 2026 a worktree's `.lake/packages` was made a link to the
main checkout's while a leftover `git clone` was still writing under the old folder; when that clone failed it
removed its target by path, through the link, and the shared Mathlib with its compiled files was gone for
every worktree linked there. A clone shares the blocks and nothing else: whatever removes or rebuilds a package
in one worktree leaves every other as it was. A main checkout whose Mathlib is not whole is not cloned. The main
checkout's packages are kept read-only (`tools/machine/packages.py`); a clone of them is made writable again,
since a worktree's own packages are its to rebuild.
"""
from __future__ import annotations

import argparse
import ctypes
import fnmatch
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tomllib

LEAN = 'experiments/integrated-correction/general-framework/generative-basis/lean'
CLONE_NOFOLLOW = 1


def git(*args, cwd, check=True) -> str:
    done = subprocess.run(['git', *args], cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if check and done.returncode != 0:
        raise ValueError(f'git {" ".join(args)}: {done.stderr.strip() or done.stdout.strip()}')
    return done.stdout


def main_checkout(here: Path) -> Path:
    """The repository's main checkout, the first worktree git lists."""
    first = next((line for line in git('worktree', 'list', '--porcelain', cwd=here).splitlines() if line.startswith('worktree ')), None)
    if not first:
        raise ValueError('no worktree listed: not in a git repository?')
    return Path(first[len('worktree '):])


def cloner():
    """The system's clonefile, or None where there is none (not macOS)."""
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        call = libc.clonefile
    except (OSError, AttributeError):
        return None
    call.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32]
    call.restype = ctypes.c_int
    return call


def clone_tracked(source: Path, target: Path, clone, rev: str = 'HEAD') -> dict:
    """Clone into the target every file of the source's commit `rev`, as it stands in the source's folder. A path
    the source lacks, or one that will not clone, is left for git to write. The list is the commit's and not the
    index's: a file another session has added to the index and not committed is in no commit yet, so it would
    stand untracked in the new worktree (seen three times on 30 November 2026 with a row's claim staged in the
    shared checkout)."""
    made, cloned, left = set(), 0, 0
    for name in git('ls-tree', '-r', '-z', '--name-only', rev, cwd=source).split('\0'):
        if not name:
            continue
        origin, copy = source / name, target / name
        if copy.parent not in made:
            copy.parent.mkdir(parents=True, exist_ok=True)
            made.add(copy.parent)
        if os.path.lexists(origin) and clone(os.fsencode(origin), os.fsencode(copy), CLONE_NOFOLLOW) == 0:
            cloned += 1
        else:
            left += 1
    return {'cloned': cloned, 'left_to_git': left}


def new(path: Path, branch: str | None, start: str | None, lake: bool, here: Path | None = None) -> dict:
    source = main_checkout(here or Path.cwd())
    path = path.expanduser().resolve()
    if path.exists():
        raise ValueError(f'{path} exists already')
    began = time.monotonic()
    source_head = git('rev-parse', 'HEAD', cwd=source).strip()
    start = git('rev-parse', '--verify', (start or source_head) + '^{commit}', cwd=source).strip()
    naming = ['-b', branch] if branch else ['--detach']
    clone = cloner()
    out = {'worktree': str(path), 'branch': branch, 'at': start[:12], 'from': str(source)}
    if clone is None:
        git('worktree', 'add', *naming, str(path), start, cwd=source)
        out.update(cloned=0, how='git worktree add (no clonefile here)')
    else:
        git('worktree', 'add', '--no-checkout', *naming, str(path), start, cwd=source)
        probe = clone_tracked(source, path, clone, source_head)
        if probe['cloned'] == 0:  # another file system: nothing clones, so git writes the files
            git('reset', '--hard', '-q', start, cwd=path)
            out.update(cloned=0, how='git wrote every file (the files would not clone)')
        else:
            # The index is told what was cloned (the source's commit), learns which files are those bytes, and git
            # then writes only the others: what the source held uncommitted, and what differs at `start`.
            git('read-tree', source_head, cwd=path)
            git('update-index', '-q', '--refresh', cwd=path, check=False)
            git('reset', '--hard', '-q', start, cwd=path)
            out.update(probe, how='cloned from the main checkout')
    unclean = git('status', '--porcelain', '--untracked-files=normal', cwd=path).strip()
    if unclean:
        raise ValueError(f'the new worktree is not clean at {start[:12]}:\n{unclean[:600]}')
    if lake:
        out['lake'] = lake_ready(source, path)
    out['seconds'] = round(time.monotonic() - began, 1)
    return out


def clone_tree(origin: Path, copy: Path, clone) -> int:
    """Clone a folder file by file, keeping its links as links, and return how many files were cloned. Nothing is
    ever copied: a file that will not clone raises, and the caller removes what was begun."""
    cloned = 0
    for folder, names, files in os.walk(origin):
        target = copy / os.path.relpath(folder, origin)
        target.mkdir(parents=True, exist_ok=True)
        for name in list(names):
            inner = os.path.join(folder, name)
            if os.path.islink(inner):  # a link to a folder: kept as a link, not walked
                os.symlink(os.readlink(inner), target / name)
                names.remove(name)
        for name in files:
            inner = os.path.join(folder, name)
            if clone(os.fsencode(inner), os.fsencode(target / name), CLONE_NOFOLLOW) != 0:
                raise OSError(ctypes.get_errno(), f'will not clone: {inner}')
            cloned += 1
    return cloned


# What shows that the main checkout's Mathlib is whole enough to clone: its first compiled module.
MATHLIB_BUILT = 'mathlib/.lake/build/lib/lean/Mathlib/Init.olean'


def lake_ready(source: Path, path: Path) -> dict:
    """Clone the Lean folder's packages and build from the main checkout, where it has them. Both are then as old
    as the main checkout's: `lake build` brings the build to this worktree's sources. Neither is ever a link, so
    nothing done in this worktree reaches the main checkout's packages."""
    theirs, mine = source / LEAN / '.lake', path / LEAN / '.lake'
    if not (path / LEAN).is_dir():
        return {'packages': 'no Lean folder at this commit', 'build': 'no Lean folder at this commit'}
    clone = cloner()
    said = {}
    for part in ('packages', 'build'):
        origin, copy = theirs / part, mine / part
        if not origin.is_dir():
            said[part] = 'none in the main checkout'
        elif copy.exists() or copy.is_symlink():
            said[part] = 'already there, left as it is'
        elif clone is None:
            said[part] = 'not cloned: files cannot be cloned here'
        elif part == 'packages' and (origin / 'mathlib').is_dir() and not (origin / MATHLIB_BUILT).is_file():
            said[part] = f"not cloned: the main checkout's Mathlib has no {MATHLIB_BUILT.split('/', 1)[1]} (not built, or being repaired)"
        else:
            mine.mkdir(exist_ok=True)
            try:
                said[part] = f'cloned ({clone_tree(origin, copy, clone)} files)'
                if not origin.stat().st_mode & 0o200:  # the main checkout's packages are kept read-only (packages.py);
                    subprocess.run(['chmod', '-R', 'u+w', str(copy)], check=False)  # a worktree's own clone is its to rebuild
                    said[part] += ', made writable'
            except OSError as exc:
                shutil.rmtree(copy, ignore_errors=True)  # a real folder this call made; rmtree follows no link
                said[part] = f'not cloned: {exc}'
    return said


def sync_lake(target: Path | None = None, here: Path | None = None) -> dict:
    """Clone missing or newer `.lake/build` files from the main checkout into `target` (never overwriting newer worktree files)."""
    target = (target or Path.cwd()).expanduser().resolve()
    source = main_checkout(here or target)
    if target == source:
        raise ValueError('target is already the main checkout')
    began = time.monotonic()
    origin = source / LEAN / '.lake' / 'build'
    dest = target / LEAN / '.lake' / 'build'
    out = {'worktree': str(target), 'source': str(source), 'synced': 0, 'skipped_current': 0}
    if not origin.is_dir():
        out.update(reason='no .lake/build in the main checkout', seconds=0.0)
        return out
    clone = cloner()
    for folder, names, files in os.walk(origin):
        rel_dir = os.path.relpath(folder, origin)
        target_dir = dest if rel_dir == '.' else dest / rel_dir
        for name in list(names):
            inner = os.path.join(folder, name)
            if os.path.islink(inner):
                names.remove(name)
                dst_link = target_dir / name
                if not os.path.lexists(dst_link):
                    target_dir.mkdir(parents=True, exist_ok=True)
                    os.symlink(os.readlink(inner), dst_link)
                    out['synced'] += 1
        for name in files:
            src_file = Path(folder) / name
            dst_file = target_dir / name
            try:
                src_st = src_file.lstat()
            except OSError:
                continue
            try:
                dst_st = dst_file.lstat()
            except OSError:
                dst_st = None
            if dst_st is not None and dst_st.st_mtime >= src_st.st_mtime:
                out['skipped_current'] += 1
                continue
            target_dir.mkdir(parents=True, exist_ok=True)
            if dst_st is not None:
                dst_file.unlink()
            if clone is not None and clone(os.fsencode(src_file), os.fsencode(dst_file), CLONE_NOFOLLOW) == 0:
                pass
            else:
                shutil.copy2(src_file, dst_file)
            out['synced'] += 1
    out['seconds'] = round(time.monotonic() - began, 2)
    return out


def _lib_is_fresh(lean_dir: Path, build_lib: Path, lib: dict) -> bool:
    src_dir = (lean_dir / lib.get('srcDir', '.')).resolve()
    roots = lib.get('roots', [lib['name']])
    for root in roots:
        parts = root.split('.')
        root_olean = build_lib / Path(*parts).with_suffix('.olean')
        if not root_olean.is_file():
            return False
        root_olean_mtime = root_olean.stat().st_mtime
        root_lean = src_dir / Path(*parts).with_suffix('.lean')
        if root_lean.is_file() and root_lean.stat().st_mtime > root_olean_mtime:
            return False
        sub_dir = src_dir / Path(*parts)
        if sub_dir.is_dir():
            for sub_lean in sub_dir.rglob('*.lean'):
                sub_olean = build_lib / sub_lean.relative_to(src_dir).with_suffix('.olean')
                if not sub_olean.is_file() or sub_lean.stat().st_mtime > sub_olean.stat().st_mtime:
                    return False
    return True


def warm_lake(here: Path | None = None, *, dry_run: bool = False, threads: int = 2, libs: list[str] | None = None) -> dict:
    """Ensure every `[[lean_lib]]` in `lakefile.toml` is built in `main/.lake/build` (beyond `defaultTargets`)."""
    source = main_checkout(here or Path.cwd())
    lean_dir = source / LEAN
    lakefile = lean_dir / 'lakefile.toml'
    if not lakefile.is_file():
        raise ValueError(f'missing lakefile.toml at {lakefile}')
    cfg = tomllib.loads(lakefile.read_text(encoding='utf-8'))
    all_libs = cfg.get('lean_lib', [])
    by_name = {lib['name']: lib for lib in all_libs if 'name' in lib}
    if libs:
        unknown = [name for name in libs if name not in by_name]
        if unknown:
            raise ValueError(f'unknown lakefile library: {unknown}')
        selected = [by_name[name] for name in libs]
    else:
        selected = [lib for lib in all_libs if 'name' in lib]
    build_lib = lean_dir / '.lake' / 'build' / 'lib' / 'lean'
    already_fresh, to_build = [], []
    for lib in selected:
        (_fresh := already_fresh if _lib_is_fresh(lean_dir, build_lib, lib) else to_build).append(lib['name'])
    out: dict = {
        'main': str(source),
        'total_libs': len(selected),
        'already_fresh': already_fresh,
        'to_build': to_build,
        'dry_run': dry_run,
        'threads': max(1, threads),
    }
    if not dry_run and to_build:
        tc_file = lean_dir / 'lean-toolchain'
        tc = tc_file.read_text(encoding='utf-8').strip() if tc_file.is_file() else ''
        cmd = ['lake', *(('+' + tc,) if tc else ()), 'build', *to_build]
        env = dict(os.environ, LEAN_NUM_THREADS=str(max(1, threads)))
        began = time.monotonic()
        proc = subprocess.run(cmd, cwd=lean_dir, env=env, text=True)
        out['seconds'] = round(time.monotonic() - began, 2)
        out['returncode'] = proc.returncode
        if proc.returncode != 0:
            raise ValueError(f'lake build failed with code {proc.returncode}')
    return out


def _target_is_fresh(lean_dir: Path, build_lib: Path, target: str, by_name: dict[str, dict]) -> bool:
    """Return True when ``target`` (a lakefile library or dotted Lean module) has up-to-date .olean output."""
    if target in by_name:
        return _lib_is_fresh(lean_dir, build_lib, by_name[target])
    parts = target.split('.')
    if not parts:
        return False
    # Resolve dotted module relative to known srcDirs or default lean_dir.
    olean = build_lib / Path(*parts).with_suffix('.olean')
    if not olean.is_file():
        return False
    olean_mtime = olean.stat().st_mtime
    candidates = [lean_dir / Path(*parts).with_suffix('.lean')]
    for lib in by_name.values():
        candidates.append((lean_dir / lib.get('srcDir', '.')).resolve() / Path(*parts).with_suffix('.lean'))
    for src in candidates:
        if src.is_file():
            return src.stat().st_mtime <= olean_mtime
    return False


def build_target(
    targets: list[str],
    *,
    here: Path | None = None,
    sync: bool = True,
    threads: int = 2,
    max_slots: int = 3,
    dry_run: bool = False,
) -> dict:
    """Incrementally sync .lake/build from main and build only stale Lean modules or libraries under a slot cap."""
    if not targets:
        raise ValueError('at least one Lean target module or library is required')
    work = (here or Path.cwd()).expanduser().resolve()
    source = main_checkout(work)
    lean_dir = work / LEAN
    lakefile = lean_dir / 'lakefile.toml'
    by_name: dict[str, dict] = {}
    if lakefile.is_file():
        cfg = tomllib.loads(lakefile.read_text(encoding='utf-8'))
        by_name = {lib['name']: lib for lib in cfg.get('lean_lib', []) if 'name' in lib}

    sync_info: dict | None = None
    if sync and work != source and (source / LEAN / '.lake' / 'build').is_dir() and not dry_run:
        sync_info = sync_lake(work, here=source)

    build_lib = lean_dir / '.lake' / 'build' / 'lib' / 'lean'
    already_fresh, to_build = [], []
    for t in targets:
        (_fresh := already_fresh if _target_is_fresh(lean_dir, build_lib, t, by_name) else to_build).append(t)

    out: dict = {
        'worktree': str(work),
        'targets': list(targets),
        'already_fresh': already_fresh,
        'to_build': to_build,
        'threads': max(1, threads),
        'max_slots': max(1, max_slots),
        'dry_run': dry_run,
    }
    if sync_info is not None:
        out['sync'] = {'synced': sync_info.get('synced', 0), 'skipped_current': sync_info.get('skipped_current', 0)}

    if not dry_run and to_build:
        tc_file = lean_dir / 'lean-toolchain'
        tc = tc_file.read_text(encoding='utf-8').strip() if tc_file.is_file() else ''
        lake_cmd = ['lake', *(('+' + tc,) if tc else ()), 'build', *to_build]
        gate_py = work / 'tools/research/gate.py'
        if gate_py.is_file():
            cmd = [sys.executable, '-B', str(gate_py), 'hold', '--', *lake_cmd]
        else:
            cmd = lake_cmd
        env = dict(
            os.environ,
            LEAN_NUM_THREADS=str(max(1, threads)),
            BECOMING_LEAN_SLOTS=str(max(1, max_slots)),
        )
        began = time.monotonic()
        proc = subprocess.run(cmd, cwd=lean_dir, env=env, text=True)
        out['seconds'] = round(time.monotonic() - began, 2)
        out['returncode'] = proc.returncode
        if proc.returncode != 0:
            raise ValueError(f'lake build failed with code {proc.returncode}')
    return out


DEFAULT_PROTECTED_WORKTREES = ('hc-train-*', 'train-*')


def _parse_worktrees(repo: Path) -> list[dict]:
    raw = git('worktree', 'list', '--porcelain', cwd=repo)
    blocks = [b.strip().splitlines() for b in raw.strip().split('\n\n') if b.strip()]
    entries: list[dict] = []
    for lines in blocks:
        info: dict = {'locked': False, 'prunable': False}
        for line in lines:
            if ' ' in line:
                key, val = line.split(' ', 1)
                info[key] = val
            else:
                info[line] = True
        if 'worktree' in info:
            entries.append(info)
    return entries


def _is_protected(name: str, patterns: tuple[str, ...]) -> bool:
    return any(fnmatch.fnmatchcase(name, pat) for pat in patterns)


def prune_merged(
    *,
    here: Path | None = None,
    target_ref: str = 'main',
    min_age_minutes: int = 30,
    protect: list[str] | None = None,
    only: list[str] | None = None,
    apply: bool = False,
) -> dict:
    """Safely inspect or remove linked worktrees already cleanly merged into ``target_ref``.

    Never calls ``git prune``, ``git gc --prune``, or ``git clean``. Requires an empty
    ``git status --porcelain --untracked-files=all``, ancestry under ``target_ref``, and writes
    ``refs/salvage/worktree-prune/<name>-<sha>`` before removing each eligible worktree.
    """
    cwd_resolved = Path.cwd().resolve()
    source = main_checkout(here or cwd_resolved).resolve()
    target_sha = git('rev-parse', '--verify', target_ref + '^{commit}', cwd=source).strip()
    patterns = DEFAULT_PROTECTED_WORKTREES + tuple(protect or ())
    only_set = set(only or ())
    now_epoch = time.time()

    entries = _parse_worktrees(source)
    eligible: list[dict] = []
    removed: list[dict] = []
    salvaged_refs: list[str] = []
    skipped: list[dict] = []

    for idx, entry in enumerate(entries):
        wt_path = Path(entry['worktree']).resolve()
        head_sha = str(entry.get('HEAD', ''))
        branch_raw = str(entry.get('branch', ''))
        branch = branch_raw[len('refs/heads/'):] if branch_raw.startswith('refs/heads/') else (branch_raw or 'DETACHED')
        base_rec = {'worktree': str(wt_path), 'name': wt_path.name, 'branch': branch, 'head': head_sha[:12]}

        if idx == 0 or wt_path == source:
            skipped.append({**base_rec, 'reason': 'main_checkout'})
            continue
        if only_set and wt_path.name not in only_set:
            skipped.append({**base_rec, 'reason': 'excluded_by_only'})
            continue
        if not wt_path.exists():
            skipped.append({**base_rec, 'reason': 'missing_path'})
            continue
        if entry.get('locked'):
            skipped.append({**base_rec, 'reason': 'locked'})
            continue
        if _is_protected(wt_path.name, patterns):
            skipped.append({**base_rec, 'reason': 'protected'})
            continue
        if wt_path == cwd_resolved or str(cwd_resolved).startswith(str(wt_path) + os.sep):
            skipped.append({**base_rec, 'reason': 'current_cwd'})
            continue

        status_out = git('status', '--porcelain', '--untracked-files=all', cwd=wt_path).strip()
        if status_out:
            skipped.append({**base_rec, 'reason': 'dirty_or_untracked'})
            continue

        anc_proc = subprocess.run(
            ['git', 'merge-base', '--is-ancestor', head_sha, target_sha],
            cwd=source,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if anc_proc.returncode != 0:
            skipped.append({**base_rec, 'reason': 'not_merged'})
            continue

        if min_age_minutes > 0:
            ct_str = git('show', '-s', '--format=%ct', head_sha, cwd=source).strip()
            commit_epoch = int(ct_str)
            age_minutes = (now_epoch - commit_epoch) / 60.0
            if age_minutes < min_age_minutes:
                skipped.append({**base_rec, 'reason': 'too_recent', 'age_minutes': round(age_minutes, 1)})
                continue

        eligible.append(base_rec)

    if apply:
        for rec in eligible:
            wt_path = Path(rec['worktree'])
            full_head = git('rev-parse', 'HEAD', cwd=wt_path).strip()
            safe_name = re.sub(r'[^A-Za-z0-9._-]+', '-', rec['name']).strip('-') or 'worktree'
            salvage_ref = f"refs/salvage/worktree-prune/{safe_name}-{full_head[:10]}"
            git('update-ref', salvage_ref, full_head, cwd=source)
            salvaged_refs.append(salvage_ref)
            git('worktree', 'remove', str(wt_path), cwd=source)
            removed.append({**rec, 'salvage_ref': salvage_ref})

    return {
        'main': str(source),
        'target_ref': target_ref,
        'target_commit': target_sha[:12],
        'min_age_minutes': min_age_minutes,
        'dry_run': not apply,
        'eligible': eligible,
        'removed': removed,
        'salvaged_refs': salvaged_refs,
        'skipped': skipped,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('new', help='a new worktree cloned from the main checkout')
    p.add_argument('path')
    naming = p.add_mutually_exclusive_group(required=True)
    naming.add_argument('--branch', help='the new branch to make and check out')
    naming.add_argument('--detach', action='store_true', help='no branch: a detached HEAD')
    p.add_argument('--start', help="the commit to start from (default: the main checkout's HEAD)")
    p.add_argument('--lake', action='store_true', help="clone the Lean packages and the Lean build from the main checkout (never a link)")
    s = sub.add_parser('sync-lake', help='clone missing or newer .lake/build files from the main checkout into a worktree')
    s.add_argument('path', nargs='?', default='.', help='worktree path (default: current directory)')
    w = sub.add_parser('warm-lake', help='build any missing or stale lakefile.toml libraries in the main checkout')
    w.add_argument('--dry-run', action='store_true')
    w.add_argument('--threads', type=int, default=2)
    w.add_argument('--lib', action='append', default=[], help='specific library name(s) to check/build')
    bt = sub.add_parser('build-target', help='sync .lake/build from main and incrementally build only stale target modules/libs')
    bt.add_argument('targets', nargs='+', help='Lean module or lakefile library target(s), e.g. Becoming.Kernel.Modal')
    bt.add_argument('--path', default='.', help='worktree path (default: current directory)')
    bt.add_argument('--no-sync', action='store_true', help='skip sync-lake before checking target freshness')
    bt.add_argument('--threads', type=int, default=2)
    bt.add_argument('--max-slots', type=int, default=3)
    bt.add_argument('--dry-run', action='store_true')
    pm = sub.add_parser('prune-merged', help='safely remove clean linked worktrees already merged into main')
    pm.add_argument('--path', default='.', help='repository path (default: current directory)')
    pm.add_argument('--target-ref', default='main', help='branch/commit that eligible worktrees must be ancestors of')
    pm.add_argument('--min-age-minutes', type=int, default=30, help='minimum commit age before eligible (default: 30)')
    pm.add_argument('--protect', action='append', default=[], help='extra glob pattern(s) for protected worktree basenames')
    pm.add_argument('--only', action='append', default=[], help='limit check/removal to named worktree basename(s)')
    pm.add_argument('--apply', action='store_true', help='actually salvage and remove eligible worktrees (default: dry-run)')
    args = parser.parse_args(argv)
    try:
        if args.command == 'sync-lake':
            result = sync_lake(Path(args.path))
        elif args.command == 'warm-lake':
            result = warm_lake(dry_run=args.dry_run, threads=args.threads, libs=args.lib or None)
        elif args.command == 'build-target':
            result = build_target(
                list(args.targets),
                here=Path(args.path),
                sync=not args.no_sync,
                threads=args.threads,
                max_slots=args.max_slots,
                dry_run=args.dry_run,
            )
        elif args.command == 'prune-merged':
            result = prune_merged(
                here=Path(args.path),
                target_ref=args.target_ref,
                min_age_minutes=args.min_age_minutes,
                protect=args.protect or None,
                only=args.only or None,
                apply=args.apply,
            )
        else:
            result = new(Path(args.path), args.branch, args.start, args.lake)
    except ValueError as exc:
        print(json.dumps({'errors': [str(exc)]}, ensure_ascii=False, indent=1))
        return 1
    print(json.dumps(result, ensure_ascii=False, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
