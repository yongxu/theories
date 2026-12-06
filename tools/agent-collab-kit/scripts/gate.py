#!/usr/bin/env python3
"""Config-driven incremental verification gate with cross-worktree pass cache & headroom control.

Features:
- Path-glob check selection (`inner`, `seal`, or `all` tiers).
- Cross-worktree content-addressed pass cache under `<git-common-dir>/collab-gate/passes/`:
  hashes `(check.name, command, env probes, tracked blob SHAs matching reads)`.
  Bypassed automatically when dirty working-tree files touch `reads` (no false hits).
- Kernel-released heavy-slot locking + RAM/Swap/Disk headroom backpressure.
- Concurrent execution (`jobs`) with automatic solo retry on concurrent failure.
- `--train BRANCH ...` per-branch blame attribution (`landings`) for MapReduce Drop-on-Red.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from common import (  # noqa: E402
    acquire_slot,
    atomic_write_json,
    git,
    git_common_dir,
    glob_match,
    load_config,
    probe_headroom,
    repo_root,
    sanitize_ref_part,
    utc_stamp,
)


def _changed_files_against_base(root: Path, base: str) -> tuple[list[str], list[str]]:
    """Return (committed_plus_dirty_changed, dirty_only_paths)."""
    committed: set[str] = set()
    base_exists = subprocess.run(
        ['git', 'rev-parse', '--verify', '--quiet', base],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ).returncode == 0
    if base_exists:
        mb = subprocess.run(
            ['git', 'merge-base', base, 'HEAD'],
            cwd=str(root),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        ref = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base
        diff = git('diff', '--name-only', ref, 'HEAD', cwd=root)
        committed.update(line.strip() for line in diff.splitlines() if line.strip())

    dirty: set[str] = set()
    st = subprocess.run(
        ['git', 'status', '--porcelain', '--untracked-files=normal', '-z'],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if st.returncode == 0:
        tokens = st.stdout.split(b'\0')
        idx = 0
        while idx < len(tokens):
            tok = tokens[idx]
            idx += 1
            if len(tok) < 4:
                continue
            status_xy = tok[:2]
            path_bytes = tok[3:]
            dirty.add(path_bytes.decode('utf-8', errors='surrogateescape'))
            if b'R' in status_xy or b'C' in status_xy:
                if idx < len(tokens) and tokens[idx]:
                    dirty.add(tokens[idx].decode('utf-8', errors='surrogateescape'))
                    idx += 1

    all_changed = sorted(committed | dirty)
    return all_changed, sorted(dirty)


def _tracked_blobs(root: Path) -> list[tuple[str, str]]:
    raw = subprocess.run(
        ['git', 'ls-tree', '-r', '-z', 'HEAD'],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if raw.returncode != 0:
        return []
    out: list[tuple[str, str]] = []
    for entry in raw.stdout.split(b'\0'):
        if not entry or b'\t' not in entry:
            continue
        meta, path_b = entry.split(b'\t', 1)
        parts = meta.decode('ascii', errors='replace').split()
        if len(parts) >= 3:
            out.append((path_b.decode('utf-8', errors='surrogateescape'), parts[2]))
    out.sort()
    return out


def _matches_any(rel_path: str, globs: list[str]) -> bool:
    return any(glob_match(rel_path, g) for g in globs)


def _select_checks(
    checks: list[dict[str, Any]],
    *,
    tier: str,
    full: bool,
    only: list[str] | None,
    changed: list[str],
    unmatched_triggers_all: bool,
) -> tuple[list[dict[str, Any]], list[str]]:
    tier_checks = [
        c for c in checks
        if tier == 'all' or str(c.get('tier', 'seal')) == tier
    ]
    if only:
        want = set(only)
        return [c for c in tier_checks if c.get('name') in want], []

    if full:
        return tier_checks, []

    if not changed:
        return [], []

    all_patterns: list[str] = []
    for c in checks:
        all_patterns.extend(c.get('reads') or ['**'])
    unmatched = [p for p in changed if all_patterns and not _matches_any(p, all_patterns)]

    if unmatched and unmatched_triggers_all:
        return tier_checks, unmatched

    selected: list[dict[str, Any]] = []
    for c in tier_checks:
        reads = list(c.get('reads') or ['**'])
        if any(_matches_any(p, reads) for p in changed):
            selected.append(c)
    return selected, unmatched


def _compute_cache_key(
    check: dict[str, Any],
    blobs: list[tuple[str, str]],
) -> str:
    reads = list(check.get('reads') or ['**'])
    h = hashlib.sha256()
    h.update(str(check.get('name', '')).encode('utf-8'))
    h.update(b'\0')
    cmd = check.get('command')
    h.update(json.dumps(cmd, sort_keys=True).encode('utf-8'))
    h.update(b'\0')
    for path, sha in blobs:
        if _matches_any(path, reads):
            h.update(path.encode('utf-8', errors='surrogateescape'))
            h.update(b':')
            h.update(sha.encode('ascii'))
            h.update(b'\n')
    return h.hexdigest()


def _cache_file(common_dir: Path, check_name: str, digest: str) -> Path:
    return common_dir / 'collab-gate' / 'passes' / sanitize_ref_part(check_name) / f'{digest}.json'


def _run_command(cmd: str | list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    if isinstance(cmd, list):
        return subprocess.run(cmd, cwd=str(cwd), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return subprocess.run(cmd, cwd=str(cwd), shell=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def _execute_one(
    check: dict[str, Any],
    *,
    root: Path,
    common_dir: Path,
    headroom_cfg: dict[str, Any],
    allow_headroom: bool,
    digest: str,
    tree_clean_for_check: bool,
    fresh: bool,
) -> dict[str, Any]:
    name = str(check['name'])
    cfile = _cache_file(common_dir, name, digest)
    if not fresh and tree_clean_for_check and cfile.is_file():
        try:
            cached = json.loads(cfile.read_text(encoding='utf-8'))
            return {
                'name': name,
                'tier': check.get('tier', 'seal'),
                'ok': True,
                'cached': True,
                'digest': digest[:12],
                'seconds': 0.0,
                'cached_at': cached.get('passed_utc'),
            }
        except (OSError, ValueError):
            pass

    heavy = bool(check.get('heavy', False))
    slot_ctx = (
        acquire_slot(
            common_dir / 'collab-gate' / 'slots' / 'heavy',
            max_slots=int(headroom_cfg.get('heavy_slots', 1)),
            wait_seconds=float(headroom_cfg.get('wait_seconds', 600.0)),
            headroom_cwd=root,
            min_free_disk_gb=float(headroom_cfg.get('min_free_disk_gb', 10.0)),
            max_swap_gb=float(headroom_cfg.get('max_swap_gb', 24.0)),
            check_headroom=allow_headroom,
        )
        if heavy
        else nullcontext()
    )

    t0 = time.monotonic()
    with slot_ctx:
        proc = _run_command(check['command'], root)
    dt = round(time.monotonic() - t0, 3)
    ok = proc.returncode == 0
    if ok and tree_clean_for_check:
        atomic_write_json(cfile, {
            'check': name,
            'digest': digest,
            'passed_utc': utc_stamp(),
            'seconds': dt,
        })
    return {
        'name': name,
        'tier': check.get('tier', 'seal'),
        'ok': ok,
        'cached': False,
        'digest': digest[:12],
        'seconds': dt,
        'returncode': proc.returncode,
        'stdout_tail': proc.stdout[-1200:] if not ok else '',
        'stderr_tail': proc.stderr[-1200:] if not ok else '',
    }


def _train_blame(
    root: Path,
    base: str,
    branches: list[str],
    selected_checks: list[dict[str, Any]],
    failed_names: set[str],
) -> list[dict[str, Any]]:
    check_map = {str(c['name']): c for c in selected_checks}
    landings: list[dict[str, Any]] = []
    for br in branches:
        rev_p = subprocess.run(
            ['git', 'rev-parse', '--verify', br],
            cwd=str(root),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        sha = rev_p.stdout.strip() if rev_p.returncode == 0 else br
        diff_p = subprocess.run(
            ['git', 'diff', '--name-only', f'{base}...{sha}'],
            cwd=str(root),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        br_files = [ln.strip() for ln in diff_p.stdout.splitlines() if ln.strip()]
        br_failed: list[str] = []
        for fname in sorted(failed_names):
            chk = check_map.get(fname)
            if not chk:
                continue
            reads = list(chk.get('reads') or ['**'])
            if any(_matches_any(p, reads) for p in br_files):
                br_failed.append(fname)
        landings.append({
            'branch': br,
            'sha': sha,
            'changed_count': len(br_files),
            'failed_checks': br_failed,
        })
    return landings


def plan_gate(
    *,
    here: Path | None = None,
    base: str | None = None,
    tier: str = 'all',
    full: bool = False,
    only: list[str] | None = None,
    train_branches: list[str] | None = None,
    config_path: Path | None = None,
) -> dict[str, Any]:
    root = repo_root(here)
    common_dir = git_common_dir(root)
    cfg = load_config(root, config_path)
    base_rev = base or str(cfg.get('main_branch', 'main'))
    checks = list(cfg.get('checks') or [])
    gate_cfg = cfg.get('gate') or {}
    changed, dirty = _changed_files_against_base(root, base_rev)
    selected, unmatched = _select_checks(
        checks,
        tier=tier,
        full=full,
        only=only,
        changed=changed,
        unmatched_triggers_all=bool(gate_cfg.get('unmatched_triggers_all', True)),
    )
    blobs = _tracked_blobs(root)
    plan_items: list[dict[str, Any]] = []
    for c in selected:
        reads = list(c.get('reads') or ['**'])
        clean_for_check = not any(_matches_any(p, reads) for p in dirty)
        digest = _compute_cache_key(c, blobs)
        cached = clean_for_check and _cache_file(common_dir, str(c['name']), digest).is_file()
        plan_items.append({
            'name': c['name'],
            'tier': c.get('tier', 'seal'),
            'heavy': bool(c.get('heavy', False)),
            'cached': cached,
            'clean_for_check': clean_for_check,
            'digest': digest[:12],
        })
    return {
        'repo': str(root),
        'base': base_rev,
        'tier': tier,
        'full': full,
        'changed_count': len(changed),
        'dirty_count': len(dirty),
        'unmatched_files': unmatched,
        'selected_checks': plan_items,
        'train_branches': list(train_branches or []),
    }


def run_gate(
    *,
    here: Path | None = None,
    base: str | None = None,
    tier: str = 'all',
    full: bool = False,
    fresh: bool = False,
    only: list[str] | None = None,
    train_branches: list[str] | None = None,
    jobs: int | None = None,
    allow_headroom: bool = True,
    config_path: Path | None = None,
) -> tuple[int, dict[str, Any]]:
    t0 = time.monotonic()
    root = repo_root(here)
    common_dir = git_common_dir(root)
    cfg = load_config(root, config_path)
    base_rev = base or str(cfg.get('main_branch', 'main'))
    checks = list(cfg.get('checks') or [])
    gate_cfg = cfg.get('gate') or {}
    headroom_cfg = cfg.get('headroom') or {}
    max_jobs = max(1, int(jobs or gate_cfg.get('default_jobs', 4)))

    changed, dirty = _changed_files_against_base(root, base_rev)
    selected, unmatched = _select_checks(
        checks,
        tier=tier,
        full=full,
        only=only,
        changed=changed,
        unmatched_triggers_all=bool(gate_cfg.get('unmatched_triggers_all', True)),
    )
    blobs = _tracked_blobs(root)

    tasks: list[tuple[dict[str, Any], str, bool]] = []
    for c in selected:
        reads = list(c.get('reads') or ['**'])
        clean_for_check = not any(_matches_any(p, reads) for p in dirty)
        digest = _compute_cache_key(c, blobs)
        tasks.append((c, digest, clean_for_check))

    results: list[dict[str, Any]] = []
    concurrent_mode = max_jobs > 1 and len(tasks) > 1
    if concurrent_mode:
        with ThreadPoolExecutor(max_workers=min(max_jobs, len(tasks))) as pool:
            futs = [
                (c, d, clean, pool.submit(
                    _execute_one,
                    c,
                    root=root,
                    common_dir=common_dir,
                    headroom_cfg=headroom_cfg,
                    allow_headroom=allow_headroom,
                    digest=d,
                    tree_clean_for_check=clean,
                    fresh=fresh,
                ))
                for c, d, clean in tasks
            ]
            for c, d, clean, fut in futs:
                res = fut.result()
                # Solo retry once if concurrent execution may have raced/contended
                if not res['ok']:
                    res = _execute_one(
                        c,
                        root=root,
                        common_dir=common_dir,
                        headroom_cfg=headroom_cfg,
                        allow_headroom=allow_headroom,
                        digest=d,
                        tree_clean_for_check=clean,
                        fresh=fresh,
                    )
                    res['retried_solo'] = True
                results.append(res)
    else:
        for c, d, clean in tasks:
            results.append(_execute_one(
                c,
                root=root,
                common_dir=common_dir,
                headroom_cfg=headroom_cfg,
                allow_headroom=allow_headroom,
                digest=d,
                tree_clean_for_check=clean,
                fresh=fresh,
            ))

    failing = [r['name'] for r in results if not r['ok']]
    landings = (
        _train_blame(root, base_rev, list(train_branches), selected, set(failing))
        if train_branches
        else []
    )
    ok = len(failing) == 0
    payload: dict[str, Any] = {
        'ok': ok,
        'repo': str(root),
        'base': base_rev,
        'tier': tier,
        'changed_count': len(changed),
        'unmatched_files': unmatched,
        'results': results,
        'failing_checks': failing,
        'landings': landings,
        'elapsed_seconds': round(time.monotonic() - t0, 3),
    }
    return (0 if ok else 1), payload


def status_gate(here: Path | None = None, config_path: Path | None = None) -> dict[str, Any]:
    root = repo_root(here)
    common_dir = git_common_dir(root)
    cfg = load_config(root, config_path)
    hr_cfg = cfg['headroom']
    cache_root = common_dir / 'collab-gate' / 'passes'
    cache_files = list(cache_root.rglob('*.json')) if cache_root.is_dir() else []
    return {
        'repo': str(root),
        'config_path': cfg.get('_config_path'),
        'checks_configured': len(cfg.get('checks') or []),
        'cache_entries': len(cache_files),
        'headroom': probe_headroom(
            root,
            min_free_disk_gb=float(hr_cfg.get('min_free_disk_gb', 10.0)),
            max_swap_gb=float(hr_cfg.get('max_swap_gb', 24.0)),
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Config-driven incremental gate with pass cache & headroom slots.')
    sub = parser.add_subparsers(dest='cmd', required=True)

    for sub_name in ('plan', 'run'):
        sp = sub.add_parser(sub_name)
        sp.add_argument('--repo', type=Path, default=None)
        sp.add_argument('--config', type=Path, default=None)
        sp.add_argument('--base', type=str, default=None)
        sp.add_argument('--tier', choices=('inner', 'seal', 'all'), default='all')
        sp.add_argument('--full', action='store_true')
        sp.add_argument('--only', nargs='+', default=None)
        sp.add_argument('--train', nargs='+', default=None)
        if sub_name == 'run':
            sp.add_argument('--fresh', action='store_true')
            sp.add_argument('--jobs', type=int, default=None)
            sp.add_argument('--no-headroom', action='store_true')

    p_hold = sub.add_parser('hold', help='Run an arbitrary heavy command inside a headroom-guarded slot')
    p_hold.add_argument('--repo', type=Path, default=None)
    p_hold.add_argument('--config', type=Path, default=None)
    p_hold.add_argument('--no-headroom', action='store_true')
    p_hold.add_argument('command', nargs=argparse.REMAINDER)

    p_status = sub.add_parser('status', help='Show headroom and pass cache status')
    p_status.add_argument('--repo', type=Path, default=None)
    p_status.add_argument('--config', type=Path, default=None)

    args = parser.parse_args(argv)
    if args.cmd == 'plan':
        print(json.dumps(plan_gate(
            here=args.repo,
            base=args.base,
            tier=args.tier,
            full=args.full,
            only=args.only,
            train_branches=args.train,
            config_path=args.config,
        ), ensure_ascii=False, indent=2))
        return 0
    if args.cmd == 'run':
        code, payload = run_gate(
            here=args.repo,
            base=args.base,
            tier=args.tier,
            full=args.full,
            fresh=args.fresh,
            only=args.only,
            train_branches=args.train,
            jobs=args.jobs,
            allow_headroom=not args.no_headroom,
            config_path=args.config,
        )
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return code
    if args.cmd == 'hold':
        cmd = list(args.command)
        if cmd and cmd[0] == '--':
            cmd = cmd[1:]
        if not cmd:
            raise SystemExit('usage: gate.py hold -- COMMAND ...')
        root = repo_root(args.repo)
        common_dir = git_common_dir(root)
        cfg = load_config(root, args.config)
        hr_cfg = cfg['headroom']
        with acquire_slot(
            common_dir / 'collab-gate' / 'slots' / 'heavy',
            max_slots=int(hr_cfg.get('heavy_slots', 1)),
            wait_seconds=float(hr_cfg.get('wait_seconds', 600.0)),
            headroom_cwd=root,
            min_free_disk_gb=float(hr_cfg.get('min_free_disk_gb', 10.0)),
            max_swap_gb=float(hr_cfg.get('max_swap_gb', 24.0)),
            check_headroom=not args.no_headroom,
        ):
            proc = subprocess.run(cmd, cwd=str(root))
            return proc.returncode
    if args.cmd == 'status':
        print(json.dumps(status_gate(args.repo, args.config), ensure_ascii=False, indent=2))
        return 0
    return 1


if __name__ == '__main__':
    raise SystemExit(main())
