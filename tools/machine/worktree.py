#!/usr/bin/env python3
"""A new worktree as a copy-on-write clone of the main checkout: seconds, and almost no disk.

`git worktree add` writes every tracked file again: 3.7 GiB and some minutes for this repository, and thirty
worktrees stood at 98 GiB on 30 November 2026. On a file system that clones files (APFS), a file cloned from
the main checkout shares its blocks until one of the two is written. So this tool adds the worktree without
checking it out, clones the main checkout's tracked files into it, and lets git set right the few files that
differ. Measured that day at load 35: 41,637 files in 36 seconds, 0.05 GiB.

  python3 -B tools/machine/worktree.py new PATH --branch NAME [--start REV] [--lake]
  python3 -B tools/machine/worktree.py new PATH --detach [--start REV] [--lake]

The result is an ordinary worktree, clean at REV (the main checkout's HEAD by default), whatever the main
checkout held uncommitted: an edit another session left there is cloned and then put back to the commit, in
the new worktree only, and an untracked file is never cloned. With --lake the Lean folder's `.lake/packages`
is linked to the main checkout's and its `.lake/build` cloned, so `lake +<toolchain> -d <Lean folder> build`
only brings it up to date. Where files cannot be cloned (another file system), it is `git worktree add` as before.
"""
from __future__ import annotations

import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys
import time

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


def clone_tracked(source: Path, target: Path, clone) -> dict:
    """Clone every file the source's index tracks into the target. A path the source lacks, or one that will not
    clone, is left for git to write."""
    made, cloned, left = set(), 0, 0
    for name in git('ls-files', '-z', cwd=source).split('\0'):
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
        probe = clone_tracked(source, path, clone)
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


def lake_ready(source: Path, path: Path) -> dict:
    """Link the Lean folder's packages to the main checkout's and clone its build, where the main checkout has
    them. The build is then as old as the main checkout's: `lake build` brings it to this worktree's sources."""
    theirs, mine = source / LEAN / '.lake', path / LEAN / '.lake'
    said = {'packages': 'none in the main checkout', 'build': 'none in the main checkout'}
    if not (path / LEAN).is_dir():
        return {'packages': 'no Lean folder at this commit', 'build': 'no Lean folder at this commit'}
    mine.mkdir(exist_ok=True)
    if (theirs / 'packages').is_dir() and not (mine / 'packages').exists():
        (mine / 'packages').symlink_to((theirs / 'packages').resolve())
        said['packages'] = 'linked'
    if (theirs / 'build').is_dir() and not (mine / 'build').exists():
        done = subprocess.run(['cp', '-c', '-R', str(theirs / 'build'), str(mine / 'build')], stderr=subprocess.PIPE, text=True)
        said['build'] = 'cloned' if done.returncode == 0 else f'not cloned: {done.stderr.strip()[:200]}'
    return said


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('new', help='a new worktree cloned from the main checkout')
    p.add_argument('path')
    naming = p.add_mutually_exclusive_group(required=True)
    naming.add_argument('--branch', help='the new branch to make and check out')
    naming.add_argument('--detach', action='store_true', help='no branch: a detached HEAD')
    p.add_argument('--start', help="the commit to start from (default: the main checkout's HEAD)")
    p.add_argument('--lake', action='store_true', help="link the Lean packages and clone the Lean build from the main checkout")
    args = parser.parse_args(argv)
    try:
        result = new(Path(args.path), args.branch, args.start, args.lake)
    except ValueError as exc:
        print(json.dumps({'errors': [str(exc)]}, ensure_ascii=False, indent=1))
        return 1
    print(json.dumps(result, ensure_ascii=False, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
