#!/usr/bin/env python3
"""What this repository's work takes on the disk, and the part of it that can be made again.

Two things grow while sessions work, and neither was ever pruned: the Lean step cache (`BECOMING_LEAN_CACHE`,
by default ~/.cache/becoming-lean), where every passed step and every scratch build's products stay; and the
linked worktrees, each a full checkout. On 30 November 2026 the cache stood at 118 GiB and thirty worktrees at
98 GiB, on a volume that had run out of room that morning.

  python3 -B tools/machine/disk.py report            what is there: free disk, the cache by last use, the worktrees
  python3 -B tools/machine/disk.py prune             what a prune would remove (nothing is removed)
  python3 -B tools/machine/disk.py prune --apply     remove it

A prune removes only what a run makes again from sources:
- a scratch build's folder not written for `--scratch-hours` (12): copies of step products the cache also holds;
- a step entry neither read nor written for `--steps-days` (3): a checker that finds no entry for a step runs
  the step, so a removed entry costs the time of one Lean step and nothing else.
It touches nothing outside the cache, never a receipt, a run folder, a salvage or a worktree. The worktrees are
listed with whether each is clean and already on main; removing one is its owner's to do.

Before a worktree is removed: `git worktree remove` refuses only where an untracked or changed file stands. A
file git ignores, such as the worktree's own `tmp/` with its receipts, scripts and sketches, it deletes without
a word (found on 30 November 2026, after owners had been told otherwise). So the report lists, for each
worktree, the ignored paths that a run does not make again (`ignored_to_look_at`): copy out what exists only
there, then remove the worktree, without --force.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
KEY = re.compile(r'[0-9a-f]{64}')
GIB = 2 ** 30


def cache_root() -> Path:
    return Path(os.environ.get('BECOMING_LEAN_CACHE') or Path.home() / '.cache' / 'becoming-lean')


def blocks(path: Path) -> int:
    """Bytes a file or a folder's files take on disk; what cannot be read counts for nothing."""
    try:
        st = path.lstat()
    except OSError:
        return 0
    if not path.is_dir() or path.is_symlink():
        return st.st_blocks * 512
    total = 0
    for folder, _, files in os.walk(path):
        for name in files:
            try:
                total += os.lstat(os.path.join(folder, name)).st_blocks * 512
            except OSError:
                pass
    return total


def step_entries(cache: Path):
    """Each step entry of the cache: its key, the bytes it takes and when it was last read or written. An entry
    is `<key>.json` and, where the step has products, the folder `<key>/`."""
    try:
        names = set(os.listdir(cache))
    except OSError:
        return
    keys = {n[:64] for n in names if KEY.fullmatch(n[:64]) and n[64:] in ('', '.json')}
    for key in sorted(keys):
        size, last = 0, 0.0
        folder, note = cache / key, cache / (key + '.json')
        if key in names:
            try:
                for item in os.scandir(folder):
                    st = item.stat(follow_symlinks=False)
                    size += st.st_blocks * 512
                    last = max(last, st.st_atime, st.st_mtime)
                last = max(last, folder.lstat().st_mtime)
            except OSError:
                continue
        if key + '.json' in names:
            try:
                st = note.lstat()
                size += st.st_blocks * 512
                last = max(last, st.st_atime, st.st_mtime)
            except OSError:
                continue
        yield key, size, last


def scratch_folders(cache: Path):
    """Each scratch build's folder: its path, the bytes it takes and when it was last written."""
    try:
        items = sorted(os.scandir(cache / 'scratch'), key=lambda item: item.name)
    except OSError:
        return
    for item in items:
        if item.is_dir(follow_symlinks=False):
            path = Path(item.path)
            newest = max((entry.stat(follow_symlinks=False).st_mtime for entry in os.scandir(path)), default=0.0)
            yield path, blocks(path), max(newest, item.stat(follow_symlinks=False).st_mtime)


def plan(cache: Path, scratch_hours: float, steps_days: float, now: float | None = None) -> dict:
    """What a prune would remove, and what it would leave."""
    now = time.time() if now is None else now
    out = {'cache': str(cache), 'scratch_hours': scratch_hours, 'steps_days': steps_days,
           'scratch': {'remove': [], 'remove_bytes': 0, 'keep': 0, 'keep_bytes': 0},
           'steps': {'remove': [], 'remove_bytes': 0, 'keep': 0, 'keep_bytes': 0}}
    for path, size, last in scratch_folders(cache):
        part = out['scratch']
        if now - last >= scratch_hours * 3600:
            part['remove'].append(path.name)
            part['remove_bytes'] += size
        else:
            part['keep'] += 1
            part['keep_bytes'] += size
    for key, size, last in step_entries(cache):
        part = out['steps']
        if now - last >= steps_days * 86400:
            part['remove'].append(key)
            part['remove_bytes'] += size
        else:
            part['keep'] += 1
            part['keep_bytes'] += size
    return out


def apply(cache: Path, planned: dict) -> dict:
    """Remove what the plan names, each only where its name is a scratch folder's or a step's key. A step's
    note goes before its products, so a checker that looks meanwhile finds no entry and runs the step."""
    removed = {'scratch': 0, 'steps': 0, 'errors': []}
    for name in planned['scratch']['remove']:
        target = cache / 'scratch' / name
        if '/' in name or name in ('', '.', '..') or not target.is_dir() or target.is_symlink():
            removed['errors'].append(f'not a scratch folder: {name}')
            continue
        shutil.rmtree(target, ignore_errors=True)
        removed['scratch'] += 1
    for key in planned['steps']['remove']:
        if not KEY.fullmatch(key):
            removed['errors'].append(f'not a step key: {key}')
            continue
        try:
            (cache / (key + '.json')).unlink(missing_ok=True)
        except OSError as exc:
            removed['errors'].append(f'{key}: {exc}')
            continue
        folder = cache / key
        if folder.is_dir() and not folder.is_symlink():
            shutil.rmtree(folder, ignore_errors=True)
        removed['steps'] += 1
    return removed


def git(*args, root=None) -> str:
    return subprocess.run(['git', *args], cwd=root or ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout


# Ignored paths a run makes again: Lake's folders, Python's caches, the board's generated view.
MADE_AGAIN = re.compile(r'(^|/)(\.lake|__pycache__|\.pytest_cache)/$|(^|/)\.DS_Store$|^_process/BECOMING-WORKBOARD\.md$')


def split_status(status: str) -> tuple[bool, list[str]]:
    """From `git status --porcelain --ignored`: whether nothing is changed or untracked, and the ignored paths a
    run does not make again. `git worktree remove` deletes those with the worktree and says nothing."""
    lines = [line for line in status.splitlines() if line.strip()]
    ignored = [line[3:].strip('"') for line in lines if line.startswith('!! ')]
    return all(line.startswith('!! ') for line in lines), [path for path in ignored if not MADE_AGAIN.search(path)]


def worktrees() -> list[dict]:
    """The linked worktrees: when each was made, its branch, whether its files are exactly its commit, whether
    that commit is already on main, and the ignored paths to look at before it is removed. One that is clean and
    on main holds nothing main lacks except those."""
    out, entry = [], {}
    for line in git('worktree', 'list', '--porcelain').splitlines() + ['']:
        if line.startswith('worktree '):
            entry = {'path': line[len('worktree '):]}
        elif line.startswith('HEAD '):
            entry['head'] = line[len('HEAD '):]
        elif line.startswith('branch '):
            entry['branch'] = line[len('branch refs/heads/'):]
        elif not line and entry:
            out.append(entry)
            entry = {}
    main = out[0]['path'] if out else str(ROOT)
    rows = []
    for entry in out[1:]:
        path = Path(entry['path'])
        if not path.is_dir():
            continue
        clean, ignored = split_status(git('status', '--porcelain', '--untracked-files=normal', '--ignored', root=path))
        on_main = subprocess.run(['git', 'merge-base', '--is-ancestor', entry.get('head', ''), 'main'], cwd=main,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        rows.append({'path': entry['path'], 'branch': entry.get('branch'), 'made': time.strftime('%m-%d %H:%M', time.localtime(path.stat().st_birthtime)),
                     'clean': clean, 'on_main': on_main, 'ignored_to_look_at': ignored,
                     'merge_in_progress': (Path(git('rev-parse', '--git-dir', root=path).strip() or '.') / 'MERGE_HEAD').is_file()})
    return rows


def gib(size: int) -> float:
    return round(size / GIB, 1)


def report(cache: Path) -> dict:
    now = time.time()
    usage = shutil.disk_usage(ROOT)
    edges = ((1, 'under 1 day'), (3, '1 to 3 days'), (7, '3 to 7 days'), (float('inf'), 'over 7 days'))
    steps = {label: [0, 0] for _, label in edges}
    for _, size, last in step_entries(cache):
        label = next(label for limit, label in edges if (now - last) / 86400 < limit)
        steps[label][0] += 1
        steps[label][1] += size
    hours = ((12, 'under 12 hours'), (24, '12 to 24 hours'), (float('inf'), 'over 24 hours'))
    scratch = {label: [0, 0] for _, label in hours}
    for _, size, last in scratch_folders(cache):
        label = next(label for limit, label in hours if (now - last) / 3600 < limit)
        scratch[label][0] += 1
        scratch[label][1] += size
    trees = worktrees()
    return {'free_disk_gb': gib(usage.free), 'cache': str(cache),
            'before_removing_a_worktree': 'git worktree remove deletes ignored files without a word: copy out what ignored_to_look_at names and exists only there',
            'steps_by_last_read_or_write': {label: {'entries': n, 'gib': gib(size)} for label, (n, size) in steps.items()},
            'scratch_by_last_write': {label: {'folders': n, 'gib': gib(size)} for label, (n, size) in scratch.items()},
            'worktrees': {'count': len(trees), 'clean_and_on_main': [t['path'] for t in trees if t['clean'] and t['on_main']],
                          'all': trees}}


def gate_dir(root: Path = ROOT) -> Path:
    env_dir = os.environ.get('GATE_DIR')
    if env_dir:
        return Path(env_dir).expanduser().resolve()
    common = git('rev-parse', '--git-common-dir', root=root).strip()
    path = Path(common) if common else (root / '.git')
    return (path if path.is_absolute() else (root / path).resolve()) / 'gate'


def prune_gate(gdir: Path, days: float = 7.0, apply_prune: bool = False, now: float | None = None) -> dict:
    """List or remove old `.git/gate/logs/*` and stale `.git/gate/passes/*` directories; never touches `slots/` or `batches/`."""
    now = time.time() if now is None else now
    cutoff = days * 86400
    logs_remove, logs_keep = [], 0
    logs_dir = gdir / 'logs'
    if logs_dir.is_dir():
        for item in sorted(os.scandir(logs_dir), key=lambda e: e.name):
            if item.is_file(follow_symlinks=False):
                try:
                    mtime = item.stat(follow_symlinks=False).st_mtime
                except OSError:
                    continue
                if now - mtime >= cutoff:
                    logs_remove.append(item.name)
                else:
                    logs_keep += 1
    passes_remove, passes_keep = [], 0
    passes_dir = gdir / 'passes'
    if passes_dir.is_dir():
        for item in sorted(os.scandir(passes_dir), key=lambda e: e.name):
            if item.is_dir(follow_symlinks=False):
                try:
                    newest = max([item.stat(follow_symlinks=False).st_mtime,
                                  *(e.stat(follow_symlinks=False).st_mtime for e in os.scandir(item.path))])
                except OSError:
                    continue
                if now - newest >= cutoff:
                    passes_remove.append(item.name)
                else:
                    passes_keep += 1
    out = {'gate_dir': str(gdir), 'days': days, 'applied': False,
           'logs': {'remove': len(logs_remove), 'keep': logs_keep},
           'passes': {'remove': len(passes_remove), 'keep': passes_keep}}
    if apply_prune:
        errors = []
        for name in logs_remove:
            try:
                (logs_dir / name).unlink(missing_ok=True)
            except OSError as exc:
                errors.append(f'logs/{name}: {exc}')
        for name in passes_remove:
            target = passes_dir / name
            if target.is_dir() and not target.is_symlink():
                shutil.rmtree(target, ignore_errors=True)
        out['applied'] = True
        out['errors'] = errors
    return out


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('report')
    p = sub.add_parser('prune')
    p.add_argument('--scratch-hours', type=float, default=12.0)
    p.add_argument('--steps-days', type=float, default=3.0)
    p.add_argument('--apply', action='store_true', help='remove what the plan names; without it nothing is removed')
    pg = sub.add_parser('prune-gate', help='remove old .git/gate/logs and stale pass directories')
    pg.add_argument('--days', type=float, default=7.0)
    pg.add_argument('--apply', action='store_true', help='remove what the plan names; without it nothing is removed')
    args = parser.parse_args(argv)
    if args.command == 'prune-gate':
        out = prune_gate(gate_dir(), args.days, args.apply)
        print(json.dumps(out, ensure_ascii=False, indent=1))
        return 1 if out.get('errors') else 0
    cache = cache_root()
    if args.command == 'report':
        print(json.dumps(report(cache), ensure_ascii=False, indent=1))
        return 0
    planned = plan(cache, args.scratch_hours, args.steps_days)
    summary = {'cache': planned['cache'], 'applied': False,
               'scratch': {'remove': len(planned['scratch']['remove']), 'remove_gib': gib(planned['scratch']['remove_bytes']),
                           'keep': planned['scratch']['keep'], 'keep_gib': gib(planned['scratch']['keep_bytes']),
                           'not_written_for_hours': args.scratch_hours},
               'steps': {'remove': len(planned['steps']['remove']), 'remove_gib': gib(planned['steps']['remove_bytes']),
                         'keep': planned['steps']['keep'], 'keep_gib': gib(planned['steps']['keep_bytes']),
                         'not_read_or_written_for_days': args.steps_days}}
    if args.apply:
        volume = cache if cache.is_dir() else ROOT
        before = shutil.disk_usage(volume).free
        summary['removed'] = apply(cache, planned)
        summary['applied'] = True
        summary['freed_gib'] = gib(shutil.disk_usage(volume).free - before)  # other writers move it too: a rough figure
    print(json.dumps(summary, ensure_ascii=False, indent=1))
    return 1 if args.apply and summary['removed']['errors'] else 0


if __name__ == '__main__':
    sys.exit(main())
