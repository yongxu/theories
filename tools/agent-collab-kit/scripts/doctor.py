#!/usr/bin/env python3
"""Read-only bottleneck profiler & lossless Git hygiene fixer (`doctor.py`).

Inspects host headroom (CPU/load/disk/swap), Git object database fragmentation,
stale gc.log / missing commit-graph, worktree bloat, and likely orphan dev/test
processes referencing the repository. With `--fix-git`, applies only safe,
lossless Git optimizations (`repack -a -d -k`, `commit-graph`, performance config)
and never touches user files or runs `git prune` / `git clean`.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from common import git, git_common_dir, load_config, main_checkout, probe_headroom  # noqa: E402

DEV_PROC_HINTS = (
    'next-server',
    'next dev',
    'vite',
    'playwright',
    'pytest',
    'cargo test',
    'cargo build',
    'lake build',
    'uvicorn',
    'webpack',
    'vitest',
    'jest',
)


def _git_count_objects(cwd: Path) -> dict[str, int]:
    out = git('count-objects', '-v', cwd=cwd)
    parsed: dict[str, int] = {}
    for line in out.splitlines():
        if ':' not in line:
            continue
        k, v = line.split(':', 1)
        v_s = v.strip()
        if v_s.isdigit():
            parsed[k.strip()] = int(v_s)
    return parsed


def _git_config_map(cwd: Path) -> dict[str, str]:
    keys = ('feature.manyFiles', 'core.untrackedCache', 'core.fsmonitor', 'fetch.writeCommitGraph', 'gc.writeCommitGraph')
    res: dict[str, str] = {}
    for k in keys:
        proc = subprocess.run(
            ['git', 'config', '--get', k],
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        res[k] = proc.stdout.strip() if proc.returncode == 0 else ''
    return res


def _scan_worktrees(main_dir: Path, base_branch: str) -> list[dict]:
    lines = git('worktree', 'list', '--porcelain', cwd=main_dir).splitlines()
    entries: list[dict] = []
    cur: dict[str, str] = {}
    for line in lines + ['']:
        if not line.strip():
            if cur.get('worktree'):
                entries.append(cur)
            cur = {}
        elif line.startswith('worktree '):
            cur['worktree'] = line[len('worktree '):].strip()
        elif line.startswith('HEAD '):
            cur['head'] = line[len('HEAD '):].strip()
        elif line.startswith('branch '):
            cur['branch'] = line[len('branch '):].strip()
        elif line == 'detached':
            cur['branch'] = '(detached)'

    base_exists = subprocess.run(
        ['git', 'rev-parse', '--verify', '--quiet', base_branch],
        cwd=str(main_dir),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ).returncode == 0

    out: list[dict] = []
    for idx, item in enumerate(entries):
        wt_path = Path(item['worktree'])
        exists = wt_path.is_dir()
        dirty = False
        merged = False
        if exists:
            st = subprocess.run(
                ['git', 'status', '--porcelain', '--untracked-files=normal'],
                cwd=str(wt_path),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            dirty = bool(st.stdout.strip())
            if idx > 0 and base_exists and item.get('head'):
                anc = subprocess.run(
                    ['git', 'merge-base', '--is-ancestor', item['head'], base_branch],
                    cwd=str(main_dir),
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                merged = anc.returncode == 0
        out.append({
            'path': str(wt_path),
            'is_main': idx == 0,
            'exists': exists,
            'branch': item.get('branch', ''),
            'head': item.get('head', '')[:12],
            'dirty': dirty,
            'merged_into_base': merged,
        })
    return out


def _scan_orphan_processes(main_dir: Path) -> list[dict]:
    proc = subprocess.run(
        ['ps', '-eo', 'pid,ppid,etime,command'],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        return []
    repo_str = str(main_dir)
    my_pid = os.getpid()
    matches: list[dict] = []
    for raw in proc.stdout.splitlines()[1:]:
        parts = raw.strip().split(None, 3)
        if len(parts) < 4:
            continue
        pid_s, ppid_s, etime, cmd = parts
        try:
            pid = int(pid_s)
        except ValueError:
            continue
        if pid == my_pid:
            continue
        lower = cmd.lower()
        if repo_str in cmd and any(hint in lower for hint in DEV_PROC_HINTS):
            matches.append({
                'pid': pid,
                'ppid': int(ppid_s) if ppid_s.isdigit() else None,
                'etime': etime,
                'command': cmd[:240],
            })
    return matches


def inspect_repo(repo_path: Path | None = None) -> dict:
    here = (repo_path or Path.cwd()).resolve()
    main_dir = main_checkout(here)
    common_dir = git_common_dir(main_dir)
    cfg = load_config(main_dir)
    hr_cfg = cfg['headroom']
    headroom = probe_headroom(
        main_dir,
        min_free_disk_gb=float(hr_cfg.get('min_free_disk_gb', 10.0)),
        max_swap_gb=float(hr_cfg.get('max_swap_gb', 24.0)),
    )
    try:
        load1, load5, load15 = os.getloadavg()
        load = {'1m': round(load1, 2), '5m': round(load5, 2), '15m': round(load15, 2)}
    except OSError:
        load = None

    counts = _git_count_objects(main_dir)
    loose = counts.get('count', 0)
    packs = counts.get('packs', 0)
    size_pack_mb = round(counts.get('size-pack', 0) / 1024.0, 2)
    gc_log = common_dir / 'gc.log'
    commit_graph = (common_dir / 'objects/info/commit-graph').exists() or (common_dir / 'objects/info/commit-graphs/commit-graph-chain').exists()
    git_cfg = _git_config_map(main_dir)
    worktrees = _scan_worktrees(main_dir, cfg.get('main_branch', 'main'))
    merged_clean = [w for w in worktrees if not w['is_main'] and w['merged_into_base'] and not w['dirty']]
    orphans = _scan_orphan_processes(main_dir)

    recs: list[str] = []
    if not headroom['ok']:
        recs.append(f'Headroom tight ({"; ".join(headroom["short"])}); pause heavy builds and reclaim space/RAM.')
    if loose > 1000 or packs > 10:
        recs.append(f'Git object store fragmented (loose={loose}, packs={packs}); run `doctor.py --fix-git` for lossless `repack -a -d -k`.')
    if gc_log.exists():
        recs.append(f'Stale `{gc_log.name}` detected; run `doctor.py --fix-git` to clear it and restore auto maintenance.')
    if not commit_graph:
        recs.append('Missing commit-graph; run `doctor.py --fix-git` to speed up `git log` / `merge-base`.')
    if git_cfg.get('feature.manyFiles', '').lower() != 'true':
        recs.append('Set `feature.manyFiles=true` and `core.untrackedCache=true` (automated by `doctor.py --fix-git`).')
    if merged_clean:
        recs.append(f'{len(merged_clean)} merged clean worktree(s) can be safely salvaged & removed via `worktree.py prune-merged`.')
    if orphans:
        recs.append(f'{len(orphans)} dev/test process(es) still running referencing this repo; verify none are orphaned.')

    return {
        'repo': str(main_dir),
        'common_dir': str(common_dir),
        'config_path': cfg.get('_config_path'),
        'host': {
            'platform': platform.platform(),
            'cpu_count': os.cpu_count(),
            'loadavg': load,
            **headroom,
        },
        'git': {
            'loose_objects': loose,
            'loose_size_kb': counts.get('size', 0),
            'packs': packs,
            'in_pack': counts.get('in-pack', 0),
            'pack_size_mb': size_pack_mb,
            'gc_log_present': gc_log.exists(),
            'commit_graph_present': commit_graph,
            'config': git_cfg,
        },
        'worktrees': {
            'total': len(worktrees),
            'merged_clean_count': len(merged_clean),
            'items': worktrees,
        },
        'processes_matching_repo': orphans,
        'recommendations': recs,
    }


def fix_git(repo_path: Path | None = None, *, force_repack: bool = False, dry_run: bool = False) -> dict:
    report = inspect_repo(repo_path)
    main_dir = Path(report['repo'])
    common_dir = Path(report['common_dir'])
    actions: list[dict] = []

    cfg_pairs = [
        ('feature.manyFiles', 'true'),
        ('core.untrackedCache', 'true'),
        ('fetch.writeCommitGraph', 'true'),
    ]
    for key, val in cfg_pairs:
        if report['git']['config'].get(key, '').lower() != val:
            actions.append({'action': 'git_config', 'key': key, 'value': val, 'applied': not dry_run})
            if not dry_run:
                git('config', key, val, cwd=main_dir)

    gc_log = common_dir / 'gc.log'
    if gc_log.exists():
        actions.append({'action': 'remove_stale_gc_log', 'path': str(gc_log), 'applied': not dry_run})
        if not dry_run:
            gc_log.unlink()

    loose = report['git']['loose_objects']
    packs = report['git']['packs']
    if force_repack or loose > 1000 or packs > 10:
        actions.append({
            'action': 'lossless_repack',
            'cmd': 'git repack -a -d -k',
            'reason': f'force={force_repack}, loose={loose}, packs={packs}',
            'applied': not dry_run,
        })
        if not dry_run:
            git('repack', '-a', '-d', '-k', cwd=main_dir)

    if force_repack or not report['git']['commit_graph_present']:
        actions.append({
            'action': 'write_commit_graph',
            'cmd': 'git commit-graph write --reachable --changed-paths',
            'applied': not dry_run,
        })
        if not dry_run:
            git('commit-graph', 'write', '--reachable', '--changed-paths', cwd=main_dir)

    return {
        'repo': str(main_dir),
        'dry_run': dry_run,
        'actions': actions,
        'after': inspect_repo(main_dir) if not dry_run else report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Diagnose multi-agent host & Git bottlenecks cleanly.')
    parser.add_argument('--repo', type=Path, default=None, help='Path inside target git repo (default: cwd)')
    parser.add_argument('--json', action='store_true', help='Print machine-readable JSON only')
    parser.add_argument('--fix-git', action='store_true', help='Apply lossless Git optimizations (repack -a -d -k, commit-graph, config)')
    parser.add_argument('--force-repack', action='store_true', help='Force lossless repack & commit-graph rebuild under --fix-git')
    parser.add_argument('--dry-run', action='store_true', help='Show actions without mutating anything')
    args = parser.parse_args(argv)

    payload = fix_git(args.repo, force_repack=args.force_repack, dry_run=args.dry_run) if args.fix_git else inspect_repo(args.repo)
    print(json.dumps(payload, ensure_ascii=False, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
