#!/usr/bin/env python3
"""APFS CoW worktree lifecycle, port/schema isolation, and lossless salvage pruning.

- Uses macOS `clonefile` (APFS copy-on-write) when available to clone tracked
  files and optional build caches cleanly in seconds without symlinks; falls
  back automatically to standard `git worktree add` on other filesystems.
- Deterministically allocates per-worktree ports and schema names into an
  excluded `.env.worktree` file so parallel web/API/DB agents never collide.
- Never runs `git prune` or `git clean`. Always writes `refs/salvage/...`
  before removing any merged clean worktree.
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
from typing import Any

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from common import (  # noqa: E402
    atomic_write_json,
    atomic_write_text,
    git,
    git_common_dir,
    load_config,
    main_checkout,
    sanitize_ref_part,
    write_salvage_ref,
)

CLONE_NOFOLLOW = 1


def _cloner():
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        call = libc.clonefile
    except (OSError, AttributeError):
        return None
    call.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32]
    call.restype = ctypes.c_int
    return call


def _clone_tracked(source: Path, target: Path, clone_fn, rev: str) -> dict[str, int]:
    made: set[Path] = set()
    cloned = left = 0
    raw = subprocess.run(
        ['git', 'ls-tree', '-r', '-z', '--name-only', rev],
        cwd=str(source),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if raw.returncode != 0:
        raise RuntimeError(f'git ls-tree failed: {raw.stderr.decode("utf-8", errors="replace")}')
    for entry in raw.stdout.split(b'\0'):
        if not entry:
            continue
        name = entry.decode('utf-8', errors='surrogateescape')
        origin, copy = source / name, target / name
        parent = copy.parent
        if parent not in made:
            parent.mkdir(parents=True, exist_ok=True)
            made.add(parent)
        if os.path.lexists(origin) and clone_fn(os.fsencode(origin), os.fsencode(copy), CLONE_NOFOLLOW) == 0:
            cloned += 1
        else:
            left += 1
    return {'cloned': cloned, 'left_to_git': left}


def _clone_tree(origin: Path, copy: Path, clone_fn) -> int:
    cloned = 0
    for folder, names, files in os.walk(origin):
        rel = os.path.relpath(folder, origin)
        target = copy if rel == '.' else (copy / rel)
        target.mkdir(parents=True, exist_ok=True)
        for name in list(names):
            inner = os.path.join(folder, name)
            if os.path.islink(inner):
                os.symlink(os.readlink(inner), target / name)
                names.remove(name)
        for name in files:
            inner = os.path.join(folder, name)
            dst = target / name
            if clone_fn(os.fsencode(inner), os.fsencode(dst), CLONE_NOFOLLOW) != 0:
                raise OSError(ctypes.get_errno(), f'clonefile failed: {inner}')
            # Ensure cloned cache files are writable by the new worktree
            if not os.path.islink(dst):
                try:
                    mode = os.stat(dst).st_mode
                    if not (mode & 0o200):
                        os.chmod(dst, mode | 0o200)
                except OSError:
                    pass
            cloned += 1
    return cloned


def _clone_caches(source: Path, target: Path, cache_dirs: list[str], clone_fn) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    if not cache_dirs:
        return results
    for rel in cache_dirs:
        rel_clean = rel.strip().strip('/')
        if not rel_clean:
            continue
        src_dir = source / rel_clean
        dst_dir = target / rel_clean
        if not src_dir.is_dir():
            results.append({'path': rel_clean, 'status': 'missing_in_main'})
            continue
        if dst_dir.exists():
            results.append({'path': rel_clean, 'status': 'already_present'})
            continue
        if clone_fn is None:
            results.append({'path': rel_clean, 'status': 'skipped_no_clonefile'})
            continue
        try:
            n = _clone_tree(src_dir, dst_dir, clone_fn)
            results.append({'path': rel_clean, 'status': 'cloned', 'files': n})
        except OSError as exc:
            if dst_dir.exists():
                import shutil
                shutil.rmtree(dst_dir, ignore_errors=True)
            results.append({'path': rel_clean, 'status': 'failed', 'error': str(exc)})
    return results


def _ensure_local_exclude(common_dir: Path, wt_path: Path, rel_path: str) -> None:
    ignored = subprocess.run(
        ['git', 'check-ignore', '-q', rel_path],
        cwd=str(wt_path),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ).returncode == 0
    if ignored:
        return
    exclude_file = common_dir / 'info' / 'exclude'
    exclude_file.parent.mkdir(parents=True, exist_ok=True)
    existing = exclude_file.read_text(encoding='utf-8', errors='replace') if exclude_file.is_file() else ''
    lines = [ln.strip() for ln in existing.splitlines()]
    if rel_path not in lines:
        sep = '' if (not existing or existing.endswith('\n')) else '\n'
        with exclude_file.open('a', encoding='utf-8') as fh:
            fh.write(f'{sep}{rel_path}\n')


def compute_worktree_env(wt_path: Path, cfg: dict[str, Any]) -> dict[str, str]:
    env_cfg = cfg.get('worktree_env') or {}
    name = wt_path.name
    slot = int(hashlib.sha256(name.encode('utf-8')).hexdigest()[:8], 16) % 200
    base_port = int(env_cfg.get('base_port', 3100))
    stride = int(env_cfg.get('port_stride', 10))
    port_vars = list(env_cfg.get('port_vars') or ['PORT'])
    schema_var = str(env_cfg.get('schema_var') or 'WORKTREE_SCHEMA')
    safe_schema = 'wt_' + re.sub(r'[^a-z0-9_]+', '_', name.lower()).strip('_')[:40]
    mapping: dict[str, str] = {}
    for idx, var in enumerate(port_vars):
        mapping[str(var)] = str(base_port + slot * stride + idx)
    mapping[schema_var] = safe_schema or f'wt_{slot}'
    mapping['COLLAB_WORKTREE_NAME'] = name
    mapping['COLLAB_WORKTREE_SLOT'] = str(slot)
    return mapping


def write_worktree_env(wt_path: Path, common_dir: Path, cfg: dict[str, Any]) -> dict[str, Any]:
    env_cfg = cfg.get('worktree_env') or {}
    rel_file = str(env_cfg.get('env_file') or '.env.worktree')
    mapping = compute_worktree_env(wt_path, cfg)
    _ensure_local_exclude(common_dir, wt_path, rel_file)
    lines = ['# Auto-generated by agent-collab-kit/worktree.py (deterministic per worktree)']
    for k, v in mapping.items():
        lines.append(f'{k}={v}')
    env_target = wt_path / rel_file
    atomic_write_text(env_target, '\n'.join(lines) + '\n')

    meta_dir = common_dir / 'collab-worktrees'
    meta_dir.mkdir(parents=True, exist_ok=True)
    safe_name = sanitize_ref_part(wt_path.name)
    meta_path = meta_dir / f'{safe_name}.json'
    atomic_write_json(meta_path, {
        'worktree': str(wt_path),
        'env_file': rel_file,
        'env': mapping,
        'pid_file': str(meta_dir / f'{safe_name}.pids'),
    })
    return {'env_file': str(env_target), 'env': mapping}


def new_worktree(
    path: Path,
    *,
    branch: str | None = None,
    detach: bool = False,
    start: str | None = None,
    with_caches: bool = False,
    with_env: bool | None = None,
    here: Path | None = None,
    config_path: Path | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    cfg = load_config(source, config_path)
    target = path.expanduser()
    if not target.is_absolute():
        target = (source / target).resolve()
    else:
        target = target.resolve()
    if target.exists():
        raise ValueError(f'worktree target already exists: {target}')
    if not branch and not detach:
        raise ValueError('specify --branch NAME or --detach')

    source_head = git('rev-parse', 'HEAD', cwd=source).strip()
    start_rev = git('rev-parse', '--verify', f'{start or source_head}^{{commit}}', cwd=source).strip()
    naming = ['-b', branch] if branch else ['--detach']
    clone_fn = _cloner()

    out: dict[str, Any] = {
        'worktree': str(target),
        'branch': branch,
        'detached': detach and not branch,
        'at': start_rev[:12],
        'from': str(source),
    }
    if clone_fn is None:
        git('worktree', 'add', *naming, str(target), start_rev, cwd=source)
        out.update(cloned=0, how='git worktree add (no clonefile)')
    else:
        git('worktree', 'add', '--no-checkout', *naming, str(target), start_rev, cwd=source)
        probe = _clone_tracked(source, target, clone_fn, source_head)
        if probe['cloned'] == 0:
            git('reset', '--hard', '-q', start_rev, cwd=target)
            out.update(cloned=0, how='git reset fallback (cross-fs or empty tree)')
        else:
            git('read-tree', source_head, cwd=target)
            git('update-index', '-q', '--refresh', cwd=target, check=False)
            git('reset', '--hard', '-q', start_rev, cwd=target)
            out.update(probe, how='apfs clonefile')

    unclean = git('status', '--porcelain', '--untracked-files=normal', cwd=target).strip()
    if unclean:
        raise RuntimeError(f'new worktree not clean at {start_rev[:12]}:\n{unclean[:400]}')

    if with_caches:
        out['caches'] = _clone_caches(source, target, list(cfg.get('clone_cache_dirs') or []), clone_fn)

    env_enabled = with_env if with_env is not None else bool((cfg.get('worktree_env') or {}).get('enabled', False))
    if env_enabled:
        out['env_info'] = write_worktree_env(target, common_dir, cfg)

    out['seconds'] = round(time.monotonic() - t0, 2)
    return out


def list_worktrees(here: Path | None = None, base: str | None = None, config_path: Path | None = None) -> dict[str, Any]:
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    cfg = load_config(source, config_path)
    base_rev = base or str(cfg.get('main_branch', 'main'))
    lines = git('worktree', 'list', '--porcelain', cwd=source).splitlines()

    items: list[dict[str, str]] = []
    cur: dict[str, str] = {}
    for line in lines + ['']:
        if not line.strip():
            if cur.get('worktree'):
                items.append(cur)
            cur = {}
        elif line.startswith('worktree '):
            cur['worktree'] = line[len('worktree '):].strip()
        elif line.startswith('HEAD '):
            cur['head'] = line[len('HEAD '):].strip()
        elif line.startswith('branch '):
            cur['branch'] = line[len('branch '):].strip()
        elif line == 'detached':
            cur['branch'] = '(detached)'

    meta_dir = common_dir / 'collab-worktrees'
    out: list[dict[str, Any]] = []
    for idx, entry in enumerate(items):
        wt = Path(entry['worktree'])
        exists = wt.is_dir()
        dirty = False
        merged = False
        if exists:
            st = subprocess.run(
                ['git', 'status', '--porcelain', '--untracked-files=normal'],
                cwd=str(wt),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            dirty = bool(st.stdout.strip())
            if idx > 0 and entry.get('head'):
                anc = subprocess.run(
                    ['git', 'merge-base', '--is-ancestor', entry['head'], base_rev],
                    cwd=str(source),
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                merged = anc.returncode == 0
        meta_file = meta_dir / f'{sanitize_ref_part(wt.name)}.json'
        env_data = None
        if meta_file.is_file():
            try:
                env_data = json.loads(meta_file.read_text(encoding='utf-8')).get('env')
            except (OSError, ValueError):
                env_data = None
        out.append({
            'path': str(wt),
            'is_main': idx == 0,
            'exists': exists,
            'branch': entry.get('branch', ''),
            'head': entry.get('head', '')[:12],
            'dirty': dirty,
            'merged_into_base': merged,
            'env': env_data,
        })
    return {'main': str(source), 'base': base_rev, 'worktrees': out}


def _stop_registered_pids(common_dir: Path, wt_name: str, dry_run: bool) -> list[int]:
    pid_file = common_dir / 'collab-worktrees' / f'{sanitize_ref_part(wt_name)}.pids'
    if not pid_file.is_file():
        return []
    stopped: list[int] = []
    for raw in pid_file.read_text(encoding='utf-8', errors='replace').splitlines():
        raw = raw.strip()
        if not raw.isdigit():
            continue
        pid = int(raw)
        if not dry_run:
            try:
                os.kill(pid, signal.SIGTERM)
                stopped.append(pid)
            except ProcessLookupError:
                pass
            except OSError:
                pass
        else:
            stopped.append(pid)
    if not dry_run:
        try:
            pid_file.unlink()
        except OSError:
            pass
    return stopped


def prune_merged(
    *,
    here: Path | None = None,
    base: str | None = None,
    dry_run: bool = False,
    config_path: Path | None = None,
) -> dict[str, Any]:
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    cfg = load_config(source, config_path)
    base_rev = base or str(cfg.get('main_branch', 'main'))
    train_wt = (source / str(cfg.get('train_worktree', '.claude/worktrees/collab-train-auto'))).resolve()

    listing = list_worktrees(source, base=base_rev, config_path=config_path)
    removed: list[dict[str, Any]] = []
    skipped: list[dict[str, Any]] = []

    for item in listing['worktrees']:
        wt = Path(item['path']).resolve()
        if item['is_main']:
            continue
        if wt == train_wt:
            skipped.append({'path': str(wt), 'reason': 'persistent_train_worktree'})
            continue
        if not item['exists']:
            skipped.append({'path': str(wt), 'reason': 'missing_on_disk'})
            continue
        if item['dirty']:
            skipped.append({'path': str(wt), 'reason': 'dirty_worktree'})
            continue
        if not item['merged_into_base']:
            skipped.append({'path': str(wt), 'reason': 'not_merged_into_base'})
            continue

        pids = _stop_registered_pids(common_dir, wt.name, dry_run=dry_run)
        salvage_ref = None
        if not dry_run:
            salvage_ref = write_salvage_ref(source, f'wt-{wt.name}', item['head'])
            git('worktree', 'remove', str(wt), cwd=source)
        removed.append({
            'path': str(wt),
            'branch': item['branch'],
            'head': item['head'],
            'salvage_ref': salvage_ref,
            'stopped_pids': pids,
            'dry_run': dry_run,
        })

    return {
        'base': base_rev,
        'dry_run': dry_run,
        'removed_count': len(removed),
        'removed': removed,
        'skipped': skipped,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='APFS CoW worktrees with env isolation & lossless salvage.')
    sub = parser.add_subparsers(dest='cmd', required=True)

    p_new = sub.add_parser('new', help='Create a clean CoW worktree')
    p_new.add_argument('path', type=Path)
    grp = p_new.add_mutually_exclusive_group(required=True)
    grp.add_argument('--branch', type=str)
    grp.add_argument('--detach', action='store_true')
    p_new.add_argument('--start', type=str, default=None)
    p_new.add_argument('--with-caches', action='store_true')
    p_new.add_argument('--env', action='store_true', default=None)
    p_new.add_argument('--repo', type=Path, default=None)
    p_new.add_argument('--config', type=Path, default=None)

    p_env = sub.add_parser('env', help='Print deterministic worktree env/port allocation')
    p_env.add_argument('--path', type=Path, default=None)
    p_env.add_argument('--export', action='store_true')
    p_env.add_argument('--config', type=Path, default=None)

    p_list = sub.add_parser('list', help='List worktrees with merge & env status')
    p_list.add_argument('--repo', type=Path, default=None)
    p_list.add_argument('--base', type=str, default=None)
    p_list.add_argument('--config', type=Path, default=None)

    p_prune = sub.add_parser('prune-merged', help='Salvage & remove clean merged worktrees (never dirty/unmerged)')
    p_prune.add_argument('--repo', type=Path, default=None)
    p_prune.add_argument('--base', type=str, default=None)
    p_prune.add_argument('--dry-run', action='store_true')
    p_prune.add_argument('--config', type=Path, default=None)

    args = parser.parse_args(argv)
    if args.cmd == 'new':
        res = new_worktree(
            args.path,
            branch=args.branch,
            detach=args.detach,
            start=args.start,
            with_caches=args.with_caches,
            with_env=args.env,
            here=args.repo,
            config_path=args.config,
        )
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0
    if args.cmd == 'env':
        wt = (args.path or Path.cwd()).resolve()
        source = main_checkout(wt)
        cfg = load_config(source, args.config)
        mapping = compute_worktree_env(wt, cfg)
        if args.export:
            for k, v in mapping.items():
                print(f'export {k}={v}')
        else:
            print(json.dumps(mapping, ensure_ascii=False, indent=2))
        return 0
    if args.cmd == 'list':
        print(json.dumps(list_worktrees(args.repo, base=args.base, config_path=args.config), ensure_ascii=False, indent=2))
        return 0
    if args.cmd == 'prune-merged':
        print(json.dumps(prune_merged(here=args.repo, base=args.base, dry_run=args.dry_run, config_path=args.config), ensure_ascii=False, indent=2))
        return 0
    return 1


if __name__ == '__main__':
    raise SystemExit(main())
