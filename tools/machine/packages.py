#!/usr/bin/env python3
"""The main checkout's Lean packages, read-only between repairs.

The main checkout's `.lake/packages` holds Mathlib and eight other packages with their compiled files: every
worktree's packages are a clone of it, and some checks read it in place. On 30 November 2026 a leftover process
removed Mathlib from it by path. Nothing that works in this repository needs to write there: in the 110 minutes
after that repair, with a train and its gate running, no file in it was written. So it is kept without write
permission, and whatever tries to remove, replace or rebuild a package there fails at once with "permission
denied" instead of taking the compiled files with it.

  python3 -B tools/machine/packages.py status     whole? locked? hash files Lake would rewrite; worktrees that link here
  python3 -B tools/machine/packages.py lock       settle the hash files, remove write permission, refresh git's index
  python3 -B tools/machine/packages.py unlock     give the owner write permission back, for a repair

One thing Lake does write there, and `lock` does it first. A restore from Mathlib's prebuilt files
(`lake exe cache get`) leaves a few `.hash` files one or two characters short: a hash whose sixteen hexadecimal
characters are all digits loses its leading zeros (seven of 48,115 that day). Lake does not accept the short
form, works the hash out again and writes it back, sixteen characters, on the first build that reads the module.
What it wrote for all seven was the same value with its zeros back, so `lock` writes exactly that, and a build
over the locked packages then has nothing to write.

A repair is: `unlock`, the repair (`lake +<toolchain> exe cache get` in the package), `lock`. A worktree's own
clone is made writable by `worktree.py`; this tool is for the main checkout's, and takes another folder only
with --packages.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import worktree  # noqa: E402  the Lean folder, the mark of a whole Mathlib, the main checkout

SHORT_HASH = re.compile(r'[0-9a-f]{1,15}')
WRITE = 0o222


def shared(here: Path | None = None) -> Path:
    return worktree.main_checkout(here or Path.cwd()) / worktree.LEAN / '.lake' / 'packages'


def short_hashes(folder: Path):
    """Each `.hash` file under the folder that holds fewer than sixteen hexadecimal characters and nothing else:
    its path and what it holds."""
    for inside, _, files in os.walk(folder):
        for name in files:
            if not name.endswith('.hash'):
                continue
            path = Path(inside) / name
            try:
                if path.is_symlink() or path.lstat().st_size >= 16:
                    continue
                text = path.read_text()
            except (OSError, UnicodeDecodeError):
                continue
            if SHORT_HASH.fullmatch(text):
                yield path, text


def is_locked(folder: Path) -> bool:
    """No write permission on the folder or on any package's folder."""
    try:
        return not any(p.lstat().st_mode & WRITE for p in (folder, *(c for c in folder.iterdir() if c.is_dir() and not c.is_symlink())))
    except OSError:
        return False


def linked_here(folder: Path, here: Path | None = None) -> list[str]:
    """The worktrees whose packages are a link to this folder: a removal by path in one of them lands here."""
    out = []
    listed = worktree.git('worktree', 'list', '--porcelain', cwd=here or Path.cwd(), check=False)
    for line in listed.splitlines():
        if line.startswith('worktree '):
            theirs = Path(line[len('worktree '):]) / worktree.LEAN / '.lake' / 'packages'
            if theirs.is_symlink() and theirs.resolve() == folder.resolve():
                out.append(line[len('worktree '):])
    return out


def checked(folder: Path) -> Path:
    if folder.is_symlink():
        raise ValueError(f'{folder} is a link: name the folder itself')
    if not folder.is_dir():
        raise ValueError(f'{folder} is not a folder')
    return folder


def status(folder: Path, here: Path | None = None) -> dict:
    return {'packages': str(folder), 'there': folder.is_dir(), 'a_link': folder.is_symlink(),
            'mathlib_whole': (folder / worktree.MATHLIB_BUILT).is_file(), 'locked': is_locked(folder),
            'hash_files_lake_would_rewrite': sum(1 for _ in short_hashes(folder)) if folder.is_dir() else 0,
            'worktrees_linked_here': linked_here(folder, here) if folder.is_dir() else []}


def chmod(folder: Path, how: str) -> None:
    done = subprocess.run(['chmod', '-R', how, str(folder)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if done.returncode != 0:
        raise ValueError(f'chmod {how}: {done.stderr.strip()[:400]}')


def lock(folder: Path) -> dict:
    folder = checked(folder)
    if (folder / 'mathlib').is_dir() and not (folder / worktree.MATHLIB_BUILT).is_file():
        raise ValueError(f"Mathlib has no {worktree.MATHLIB_BUILT.split('/', 1)[1]}: repair it before locking")
    chmod(folder, 'u+w')  # a second lock after a partial one still settles
    settled = []
    for path, text in short_hashes(folder):
        path.write_text(text.rjust(16, '0'))
        settled.append(str(path.relative_to(folder)))
    chmod(folder, 'a-w')
    # The permission change moved every file's change time, and git cannot write its index here any more: without
    # this, each `git status` Lake runs in a package would read every source file again, for good.
    refreshed = 0
    for package in sorted(p for p in folder.iterdir() if (p / '.git' / 'index').is_file()):
        store, index = package / '.git', package / '.git' / 'index'
        os.chmod(store, store.stat().st_mode | 0o200)
        os.chmod(index, index.stat().st_mode | 0o200)
        try:
            subprocess.run(['git', 'update-index', '-q', '--refresh'], cwd=package, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            refreshed += 1
        finally:
            os.chmod(package / '.git' / 'index', (package / '.git' / 'index').stat().st_mode & ~WRITE)
            os.chmod(store, store.stat().st_mode & ~WRITE)
    return {'packages': str(folder), 'locked': is_locked(folder), 'hash_files_settled': settled, 'git_indexes_refreshed': refreshed}


def unlock(folder: Path) -> dict:
    folder = checked(folder)
    chmod(folder, 'u+w')
    return {'packages': str(folder), 'locked': is_locked(folder), 'next': 'the repair, then `packages.py lock`'}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('command', choices=('status', 'lock', 'unlock'))
    parser.add_argument('--packages', help="another packages folder than the main checkout's")
    args = parser.parse_args(argv)
    try:
        folder = Path(args.packages).expanduser().absolute() if args.packages else shared()
        result = {'status': status, 'lock': lock, 'unlock': unlock}[args.command](folder)
    except ValueError as exc:
        print(json.dumps({'errors': [str(exc)]}, ensure_ascii=False, indent=1))
        return 1
    print(json.dumps(result, ensure_ascii=False, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
