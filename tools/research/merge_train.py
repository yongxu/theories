#!/usr/bin/env python3
"""Deterministic automated merge-train runner and dropbox queue (`-B -O`-safe, stdlib-only).

Eliminates `main`-head livelock and LLM turn latency for clean local integrations:
1. Worker sessions enqueue ready branches via `enqueue` into `<git-common-dir>/train-queue/pending/`
   without committing anything to `main`.
2. `run` acquires `<git-common-dir>/merge-train.lock`, reuses a persistent hot CoW worktree
   (`.claude/worktrees/hc-train-auto` by default), merges clean branches (`--no-ff`), isolates any
   conflicting branch into `deferred/`, runs `verify_cmds`, `render_catalog.py`/`research.py render`
   when needed, executes `gate.py run --base main`, and atomically fast-forwards local `main`
   with automatic retry if `main` moved during validation.
3. Never pushes, never invokes `git prune`, `git gc --prune`, or `git clean`.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import datetime as _dt
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
DEFAULT_HOT_WORKTREE_REL = '.claude/worktrees/hc-train-auto'
PY = (sys.executable, '-B', '-O')
HOTSPOT_GENERATED = frozenset({
    'sources/README.md',
    '_process/DIRECTIVE-INDEX.md',
    '_process/architecture/generated-manifest.json',
    'papers/CATALOG.json',
    'papers/README.md',
    'theories/becoming/chapters/README.md',
    '_process/research/README.md',
})


def _git(*args: str, cwd: Path, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        ['git', *args],
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if check and proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip() or f'exit {proc.returncode}'
        raise RuntimeError(f'git {" ".join(args)}: {detail}')
    return proc


def git_common_dir(here: Path = ROOT) -> Path:
    out = _git('rev-parse', '--git-common-dir', cwd=here).stdout.strip()
    p = Path(out)
    return p if p.is_absolute() else (here / p).resolve()


def main_checkout(here: Path = ROOT) -> Path:
    lines = _git('worktree', 'list', '--porcelain', cwd=here).stdout.splitlines()
    for line in lines:
        if line.startswith('worktree '):
            return Path(line[len('worktree '):]).resolve()
    raise RuntimeError('no git worktree listed')


def queue_dirs(common: Path) -> dict[str, Path]:
    base = common / 'train-queue'
    dirs = {
        'base': base,
        'pending': base / 'pending',
        'landed': base / 'landed',
        'deferred': base / 'deferred',
    }
    for d in dirs.values():
        d.mkdir(parents=True, exist_ok=True)
    return dirs


def _atomic_write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix='.tmp-', suffix='.json', dir=str(path.parent))
    try:
        with os.fdopen(fd, 'w', encoding='utf-8') as fh:
            json.dump(payload, fh, ensure_ascii=False, indent=2)
            fh.write('\n')
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def _read_tickets(folder: Path) -> list[tuple[Path, dict]]:
    out: list[tuple[Path, dict]] = []
    if not folder.is_dir():
        return out
    for p in sorted(folder.glob('*.json')):
        if p.name.startswith('.tmp-'):
            continue
        try:
            data = json.loads(p.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        if isinstance(data, dict):
            out.append((p, data))
    return out


def _utc_stamp() -> str:
    return _dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')


def _slug(text: str) -> str:
    cleaned = re.sub(r'[^A-Za-z0-9._-]+', '-', text).strip('-')
    return cleaned[:64] or 'branch'


@contextmanager
def train_lock(common: Path):
    lock_path = common / 'merge-train.lock'
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open('a+', encoding='utf-8') as fh:
        try:
            fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise RuntimeError('Another merge_train run is already active (merge-train.lock held).') from None
        fh.seek(0)
        fh.truncate()
        fh.write(f'{os.getpid()} {_utc_stamp()}\n')
        fh.flush()
        try:
            yield
        finally:
            try:
                fh.seek(0)
                fh.truncate()
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)


def _board_head_info(main_root: Path) -> dict:
    try:
        from tools.research import board
        files = board.Files(main_root, 'main')
        if not files.exists():
            return {'present': False, 'heads': [], 'waiting_count': 0, 'waiting': []}
        heads = []
        waiting = []
        for meta, body, rel in board.clauses(files):
            entry = {'file': rel, 'item': meta.get('item'), 'summary': body.strip()[:160]}
            if meta.get('state') == 'head':
                heads.append(entry)
            elif meta.get('state') == 'waiting':
                waiting.append(entry)
        return {'present': True, 'open': not heads, 'heads': heads, 'waiting_count': len(waiting), 'waiting': waiting}
    except Exception as exc:
        return {'present': False, 'error': str(exc)}


def _headroom_info() -> dict:
    try:
        from tools.research import gate
        room = gate.headroom()
        return {**room, 'short': gate.short_of(room)}
    except Exception as exc:
        return {'short': [], 'error': str(exc)}


def _recommended_lean_slots(room: dict) -> int:
    """Advise 2 concurrent `-j 1` leaf Lean slots only under healthy swap/disk headroom."""
    if room.get('short'):
        return 0
    swap = room.get('swap_used_gb')
    disk = room.get('free_disk_gb')
    if swap is not None and swap < 14.0 and disk is not None and disk >= 30.0:
        return 2
    return 1


def status(here: Path = ROOT, worktree_rel: str = DEFAULT_HOT_WORKTREE_REL) -> dict:
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    main_sha = _git('rev-parse', 'main', cwd=source).stdout.strip()
    hot_path = Path(worktree_rel)
    if not hot_path.is_absolute():
        hot_path = (source / hot_path).resolve()
    pending = [{'file': p.name, **t} for p, t in _read_tickets(qdirs['pending'])]
    deferred = [{'file': p.name, **t} for p, t in _read_tickets(qdirs['deferred'])]
    landed = [{'file': p.name, **t} for p, t in _read_tickets(qdirs['landed'])]
    room = _headroom_info()
    return {
        'main': str(source),
        'main_sha': main_sha[:12],
        'main_full_sha': main_sha,
        'hot_worktree': str(hot_path),
        'hot_worktree_exists': hot_path.is_dir(),
        'board_queue': _board_head_info(source),
        'headroom': room,
        'lean_slots_recommended': _recommended_lean_slots(room),
        'lean_slots_policy': 'dual_leaf_below_14gb_swap_30gb_disk_else_solo_j1',
        'pending_count': len(pending),
        'pending': pending,
        'deferred_count': len(deferred),
        'deferred': deferred,
        'landed_recent': landed[-10:],
    }


def enqueue(
    branch: str,
    *,
    here: Path = ROOT,
    row: str | None = None,
    close_row: bool = False,
    title: str | None = None,
    verify_cmds: list[str] | None = None,
    allow_lean: bool = False,
) -> dict:
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    sha = _git('rev-parse', '--verify', f'{branch}^{{commit}}', cwd=source).stdout.strip()
    stamp = _utc_stamp()
    ticket_id = f'{stamp}-{_slug(row or branch)}'
    ticket = {
        'id': ticket_id,
        'created_utc': stamp,
        'branch': branch,
        'sha': sha,
        'row': row,
        'close_row': bool(close_row),
        'title': title or branch,
        'verify_cmds': list(verify_cmds or ()),
        'allow_lean': bool(allow_lean),
    }
    target = qdirs['pending'] / f'{ticket_id}.json'
    _atomic_write_json(target, ticket)
    return {'enqueued': True, 'ticket_file': str(target), 'ticket': ticket}


def _ensure_hot_worktree(source: Path, hot_path: Path, main_sha: str) -> str:
    if hot_path.is_dir():
        dirty = _git('status', '--porcelain', '--untracked-files=normal', cwd=hot_path).stdout.strip()
        if dirty:
            raise RuntimeError(f'hot worktree {hot_path} has uncommitted changes:\n{dirty[:400]}')
        _git('switch', '--detach', main_sha, cwd=hot_path)
        _git('reset', '--hard', '-q', main_sha, cwd=hot_path)
        return 'reused'
    hot_path.parent.mkdir(parents=True, exist_ok=True)
    wt_tool = source / 'tools/machine/worktree.py'
    if wt_tool.is_file():
        proc = subprocess.run(
            [*PY, str(wt_tool), 'new', str(hot_path), '--detach', '--start', main_sha],
            cwd=str(source),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f'worktree.py new failed: {proc.stderr.strip() or proc.stdout.strip()}')
        return 'created_cow'
    _git('worktree', 'add', '--detach', str(hot_path), main_sha, cwd=source)
    return 'created_git'


def _changed_files(worktree: Path, base_sha: str) -> list[str]:
    out = _git('diff', '--name-only', '-z', base_sha, 'HEAD', cwd=worktree).stdout
    return [p for p in out.split('\0') if p]


def _run_cmd(cmd: list[str] | str, cwd: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    full_env = os.environ.copy()
    if env:
        full_env.update(env)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=full_env,
        shell=isinstance(cmd, str),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def _commit_if_dirty(worktree: Path, message: str) -> str | None:
    st = _git('status', '--porcelain', '--untracked-files=normal', cwd=worktree).stdout.strip()
    if not st:
        return None
    _git('add', '-A', cwd=worktree)
    _git('commit', '-q', '-m', message, cwd=worktree)
    return _git('rev-parse', 'HEAD', cwd=worktree).stdout.strip()


def _gate_plan(worktree: Path, base: str, train_branches: list[str]) -> dict:
    gate_tool = worktree / 'tools/research/gate.py'
    if not gate_tool.is_file():
        return {'available': False, 'selected': {}, 'before_the_gate': []}
    cmd = [*PY, str(gate_tool), 'plan', '--base', base]
    if train_branches:
        cmd += ['--train', *train_branches]
    proc = _run_cmd(cmd, worktree)
    if proc.returncode != 0:
        raise RuntimeError(f'gate.py plan failed: {proc.stderr.strip() or proc.stdout.strip()}')
    data = json.loads(proc.stdout)
    data['available'] = True
    return data


def _gate_run(worktree: Path, base: str, train_branches: list[str], allow_headroom_override: bool) -> tuple[int, dict]:
    gate_tool = worktree / 'tools/research/gate.py'
    if not gate_tool.is_file():
        return 0, {'available': False, 'results': {}, 'failed': []}
    cmd = [*PY, str(gate_tool), 'run', '--base', base]
    if train_branches:
        cmd += ['--train', *train_branches]
    env = {'GATE_HEADROOM': 'off'} if allow_headroom_override else None
    proc = _run_cmd(cmd, worktree, env=env)
    try:
        data = json.loads(proc.stdout) if proc.stdout.strip() else {}
    except ValueError:
        data = {'raw_stdout': proc.stdout[-2000:], 'raw_stderr': proc.stderr[-2000:]}
    data['available'] = True
    return proc.returncode, data


def _move_ticket(src: Path, dst_dir: Path, updates: dict) -> Path:
    data = json.loads(src.read_text(encoding='utf-8'))
    data.update(updates)
    dst = dst_dir / src.name
    _atomic_write_json(dst, data)
    if src.exists():
        src.unlink()
    return dst


def run_train(
    branches: list[str] | None = None,
    *,
    here: Path = ROOT,
    from_queue: bool = False,
    train_id: str | None = None,
    worktree_path: str = DEFAULT_HOT_WORKTREE_REL,
    close_rows: list[str] | None = None,
    auto_render: bool = False,
    allow_lean: bool = False,
    allow_headroom_override: bool = False,
    max_retries: int = 3,
    dry_run: bool = False,
) -> tuple[int, dict]:
    t0 = time.monotonic()
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    stamp = _utc_stamp()
    tid = train_id or f'AUTO-TRAIN-{stamp}'

    candidates: list[dict] = []
    if from_queue:
        for p, t in _read_tickets(qdirs['pending']):
            candidates.append({
                'ticket_path': p,
                'branch': t.get('branch') or t.get('sha'),
                'sha': t.get('sha'),
                'row': t.get('row'),
                'close_row': bool(t.get('close_row')),
                'verify_cmds': list(t.get('verify_cmds') or ()),
                'allow_lean': bool(t.get('allow_lean')),
                'title': t.get('title') or t.get('branch'),
            })
    for b in branches or ():
        candidates.append({
            'ticket_path': None,
            'branch': b,
            'sha': None,
            'row': None,
            'close_row': False,
            'verify_cmds': [],
            'allow_lean': allow_lean,
            'title': b,
        })

    # Deduplicate by resolved commit SHA
    resolved: list[dict] = []
    seen_shas: set[str] = set()
    for c in candidates:
        ref = c['sha'] or c['branch']
        sha = _git('rev-parse', '--verify', f'{ref}^{{commit}}', cwd=source).stdout.strip()
        if sha in seen_shas:
            continue
        seen_shas.add(sha)
        resolved.append({**c, 'sha': sha})

    if not resolved:
        return 0, {'train_id': tid, 'status': 'empty_queue', 'elapsed_seconds': round(time.monotonic() - t0, 2)}

    if dry_run:
        return 0, {
            'train_id': tid,
            'status': 'dry_run',
            'main_sha': _git('rev-parse', 'main', cwd=source).stdout.strip()[:12],
            'candidates': [{'branch': c['branch'], 'sha': c['sha'][:12], 'row': c['row']} for c in resolved],
            'elapsed_seconds': round(time.monotonic() - t0, 2),
        }

    with train_lock(common):
        if not allow_headroom_override:
            room = _headroom_info()
            if room.get('short'):
                return 1, {
                    'train_id': tid,
                    'status': 'headroom_short',
                    'headroom': room,
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }

        main_sha = _git('rev-parse', 'main', cwd=source).stdout.strip()
        hot = Path(worktree_path)
        if not hot.is_absolute():
            hot = (source / hot).resolve()
        wt_mode = _ensure_hot_worktree(source, hot, main_sha)

        merged: list[dict] = []
        already_landed: list[dict] = []
        deferred_conflicts: list[dict] = []
        hotspot_conflicts_resolved: list[str] = []
        needs_index_refresh = False
        needs_full_render = False

        for c in resolved:
            anc = subprocess.run(
                ['git', 'merge-base', '--is-ancestor', c['sha'], 'HEAD'],
                cwd=str(hot),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            if anc.returncode == 0:
                already_landed.append(c)
                if c['ticket_path'] is not None:
                    _move_ticket(c['ticket_path'], qdirs['landed'], {
                        'train_id': tid,
                        'landed_utc': _utc_stamp(),
                        'note': 'already_ancestor_of_main',
                    })
                continue

            mproc = _git('merge', '--no-ff', '--no-edit', c['sha'], cwd=hot, check=False)
            if mproc.returncode != 0:
                conflicts = [p for p in _git('diff', '--name-only', '--diff-filter=U', cwd=hot, check=False).stdout.splitlines() if p]
                if conflicts and set(conflicts).issubset(HOTSPOT_GENERATED):
                    _git('checkout', '--ours', '--', *conflicts, cwd=hot)
                    _git('add', '--', *conflicts, cwd=hot)
                    _git('commit', '--no-edit', cwd=hot)
                    hotspot_conflicts_resolved.extend(conflicts)
                    needs_index_refresh = True
                    if '_process/architecture/generated-manifest.json' in conflicts:
                        needs_full_render = True
                    merged.append(c)
                    continue
                _git('merge', '--abort', cwd=hot, check=False)
                info = {
                    'branch': c['branch'],
                    'sha': c['sha'][:12],
                    'row': c['row'],
                    'conflict_files': conflicts[:30],
                    'stderr': mproc.stderr.strip()[:300],
                }
                deferred_conflicts.append(info)
                if c['ticket_path'] is not None:
                    _move_ticket(c['ticket_path'], qdirs['deferred'], {
                        'deferred_by': tid,
                        'deferred_utc': _utc_stamp(),
                        'conflict_files': conflicts[:30],
                    })
                continue
            merged.append(c)

        if not merged:
            return (1 if deferred_conflicts else 0), {
                'train_id': tid,
                'status': 'no_clean_merges',
                'worktree': str(hot),
                'worktree_mode': wt_mode,
                'already_landed': [c['branch'] for c in already_landed],
                'deferred_conflicts': deferred_conflicts,
                'elapsed_seconds': round(time.monotonic() - t0, 2),
            }

        # Run any per-ticket verification commands inside the combined hot worktree
        verify_logs: list[dict] = []
        for c in merged:
            for cmd in c['verify_cmds']:
                vproc = _run_cmd(cmd, hot)
                verify_logs.append({'branch': c['branch'], 'cmd': cmd, 'exit': vproc.returncode})
                if vproc.returncode != 0:
                    train_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
                    salvage = f'refs/salvage/merge-train/failed-{tid}'
                    _git('update-ref', salvage, train_head, cwd=source)
                    return 1, {
                        'train_id': tid,
                        'status': 'ticket_verify_failed',
                        'salvage_ref': salvage,
                        'failed_cmd': cmd,
                        'branch': c['branch'],
                        'stdout_tail': vproc.stdout[-1500:],
                        'stderr_tail': vproc.stderr[-1500:],
                        'elapsed_seconds': round(time.monotonic() - t0, 2),
                    }

        # Close board rows when requested by ticket or --close-row
        rows_to_close: list[tuple[str, str]] = []
        seen_close: set[str] = set()
        for c in merged:
            row_id = c['row']
            if c['close_row'] and row_id and row_id not in seen_close:
                seen_close.add(row_id)
                rows_to_close.append((row_id, c['sha'][:10]))
        for row_id in close_rows or ():
            if row_id and row_id not in seen_close:
                seen_close.add(row_id)
                rows_to_close.append((row_id, tid))
        for row_id, tag in rows_to_close:
            row_rel = f'_process/board/rows/{row_id}.md'
            closed_rel = f'_process/board/closed/{row_id}.md'
            if (hot / row_rel).is_file() and not (hot / closed_rel).exists():
                (hot / closed_rel).parent.mkdir(parents=True, exist_ok=True)
                _git('mv', row_rel, closed_rel, cwd=hot)
                _git('commit', '-q', '-m', f'Row {row_id}: close upon {tid} landing ({tag})', cwd=hot)

        train_branches = [str(c['branch']) for c in merged]
        plan = _gate_plan(hot, main_sha, train_branches)
        step_names = [s.get('step') for s in plan.get('before_the_gate', [])]
        effective_allow_lean = allow_lean or all(c['allow_lean'] for c in merged)
        if 'core run' in step_names and not effective_allow_lean:
            return 2, {
                'train_id': tid,
                'status': 'requires_lean',
                'worktree': str(hot),
                'before_the_gate': step_names,
                'merged': [c['branch'] for c in merged],
                'deferred_conflicts': deferred_conflicts,
                'elapsed_seconds': round(time.monotonic() - t0, 2),
            }

        changed = _changed_files(hot, main_sha)
        if any(p.startswith('papers/') and p.endswith('/paper.json') for p in changed):
            cat_tool = hot / 'papers/render_catalog.py'
            if cat_tool.is_file():
                cproc = _run_cmd([*PY, str(cat_tool), '--write'], hot)
                if cproc.returncode != 0:
                    return 1, {
                        'train_id': tid,
                        'status': 'render_catalog_failed',
                        'stderr': cproc.stderr[-1500:],
                        'elapsed_seconds': round(time.monotonic() - t0, 2),
                    }
                _commit_if_dirty(hot, f'{tid}: update papers/CATALOG.json and papers/README.md')

        if needs_index_refresh or any(
            p.startswith(('sources/', '_process/research/', 'theories/becoming/chapters/'))
            for p in changed
        ):
            res_tool = hot / 'tools/research/research.py'
            if res_tool.is_file():
                iproc = _run_cmd([*PY, str(res_tool), 'render', '--indexes'], hot)
                if iproc.returncode != 0:
                    return 1, {
                        'train_id': tid,
                        'status': 'render_indexes_failed',
                        'stderr': iproc.stderr[-1500:],
                        'stdout': iproc.stdout[-1500:],
                        'elapsed_seconds': round(time.monotonic() - t0, 2),
                    }
                _commit_if_dirty(hot, f'{tid}: refresh directory indexes')

        if auto_render and ('render' in step_names or needs_full_render):
            res_tool = hot / 'tools/research/research.py'
            if res_tool.is_file():
                rproc = _run_cmd([*PY, str(res_tool), 'render'], hot)
                if rproc.returncode != 0:
                    return 1, {
                        'train_id': tid,
                        'status': 'render_failed',
                        'stderr': rproc.stderr[-1500:],
                        'stdout': rproc.stdout[-1500:],
                        'elapsed_seconds': round(time.monotonic() - t0, 2),
                    }
                _commit_if_dirty(hot, f'{tid}: render generated views')

        gate_code, gate_res = _gate_run(hot, main_sha, train_branches, allow_headroom_override)
        if gate_code != 0:
            train_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
            salvage = f'refs/salvage/merge-train/failed-{tid}'
            _git('update-ref', salvage, train_head, cwd=source)
            return 1, {
                'train_id': tid,
                'status': 'gate_failed',
                'salvage_ref': salvage,
                'failed': gate_res.get('failed'),
                'gate': gate_res,
                'deferred_conflicts': deferred_conflicts,
                'elapsed_seconds': round(time.monotonic() - t0, 2),
            }

        # Atomic fast-forward onto local main with auto-retry if main moved during validation
        expected_main = main_sha
        retries_used = 0
        for attempt in range(max_retries + 1):
            current_main = _git('rev-parse', 'main', cwd=source).stdout.strip()
            if current_main == expected_main:
                train_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
                ff = _git('merge', '--ff-only', train_head, cwd=source, check=False)
                if ff.returncode == 0:
                    salvage = f'refs/salvage/merge-train/{tid}'
                    _git('update-ref', salvage, train_head, cwd=source)
                    landed_utc = _utc_stamp()
                    for c in merged:
                        if c['ticket_path'] is not None:
                            _move_ticket(c['ticket_path'], qdirs['landed'], {
                                'train_id': tid,
                                'landed_commit': train_head,
                                'landed_utc': landed_utc,
                            })
                    return 0, {
                        'train_id': tid,
                        'status': 'landed',
                        'main_before': main_sha[:12],
                        'main_after': train_head[:12],
                        'worktree_mode': wt_mode,
                        'retries_used': retries_used,
                        'merged': [{'branch': c['branch'], 'sha': c['sha'][:12], 'row': c['row']} for c in merged],
                        'already_landed': [c['branch'] for c in already_landed],
                        'deferred_conflicts': deferred_conflicts,
                        'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
                        'verify_logs': verify_logs,
                        'salvage_ref': salvage,
                        'gate_summary': {
                            'failed': gate_res.get('failed', []),
                            'checks': {k: v.get('status') for k, v in (gate_res.get('results') or {}).items() if isinstance(v, dict)},
                        },
                        'elapsed_seconds': round(time.monotonic() - t0, 2),
                    }
                # Check if main moved right before merge --ff-only
                recheck_main = _git('rev-parse', 'main', cwd=source).stdout.strip()
                if recheck_main == expected_main:
                    raise RuntimeError(f'git merge --ff-only on main failed: {ff.stderr.strip() or ff.stdout.strip()}')
                current_main = recheck_main

            if attempt >= max_retries:
                train_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
                salvage = f'refs/salvage/merge-train/max-retries-{tid}'
                _git('update-ref', salvage, train_head, cwd=source)
                return 1, {
                    'train_id': tid,
                    'status': 'max_retries_exceeded',
                    'salvage_ref': salvage,
                    'retries_used': retries_used,
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }

            retries_used += 1
            sync_m = _git('merge', '--no-ff', '--no-edit', current_main, cwd=hot, check=False)
            if sync_m.returncode != 0:
                _git('merge', '--abort', cwd=hot, check=False)
                train_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
                salvage = f'refs/salvage/merge-train/sync-conflict-{tid}'
                _git('update-ref', salvage, train_head, cwd=source)
                return 1, {
                    'train_id': tid,
                    'status': 'main_sync_conflict',
                    'salvage_ref': salvage,
                    'main_head': current_main[:12],
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            expected_main = current_main
            res_tool = hot / 'tools/research/research.py'
            if res_tool.is_file():
                idx_chk = _run_cmd([*PY, str(res_tool), 'check', '--indexes'], hot)
                if idx_chk.returncode != 0:
                    _run_cmd([*PY, str(res_tool), 'render', '--indexes'], hot)
                    _commit_if_dirty(hot, f'{tid}: refresh directory indexes after main sync ({current_main[:10]})')
            gate_code, gate_res = _gate_run(hot, expected_main, train_branches, allow_headroom_override)
            if gate_code != 0:
                train_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
                salvage = f'refs/salvage/merge-train/failed-{tid}'
                _git('update-ref', salvage, train_head, cwd=source)
                return 1, {
                    'train_id': tid,
                    'status': 'gate_failed_after_sync',
                    'salvage_ref': salvage,
                    'failed': gate_res.get('failed'),
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }

    return 1, {'train_id': tid, 'status': 'unexpected_exit', 'elapsed_seconds': round(time.monotonic() - t0, 2)}


def watch(
    *,
    here: Path = ROOT,
    interval: int = 30,
    max_trains: int = 0,
    auto_render: bool = True,
    allow_headroom_override: bool = False,
) -> int:
    trains_done = 0
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    while True:
        if _read_tickets(qdirs['pending']):
            code, res = run_train(
                here=source,
                from_queue=True,
                auto_render=auto_render,
                allow_headroom_override=allow_headroom_override,
            )
            print(json.dumps(res, ensure_ascii=False), flush=True)
            if code == 0 and res.get('status') == 'landed':
                trains_done += 1
                if max_trains > 0 and trains_done >= max_trains:
                    return 0
        if max_trains > 0 and trains_done >= max_trains:
            return 0
        time.sleep(max(1, interval))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='command', required=True)

    st = sub.add_parser('status', help='show main SHA, dropbox queue, headroom, and hot worktree')
    st.add_argument('--worktree', default=DEFAULT_HOT_WORKTREE_REL)

    eq = sub.add_parser('enqueue', help='queue a ready branch into <git-common-dir>/train-queue/pending/ (no main commit)')
    eq.add_argument('--branch', required=True, help='branch, tag, or commit SHA to enqueue')
    eq.add_argument('--row', help='optional board row ID (e.g. BO4)')
    eq.add_argument('--close-row', action='store_true', help='git mv rows/<ID>.md -> closed/<ID>.md during train')
    eq.add_argument('--title', help='short human description')
    eq.add_argument('--verify-cmd', action='append', default=[], help='optional command to run inside combined hot worktree')
    eq.add_argument('--allow-lean', action='store_true', help='permit Lean core-run trains')

    rn = sub.add_parser('run', help='merge, verify, and atomically fast-forward main')
    rn.add_argument('--branch', action='append', default=[], help='explicit branch/SHA to merge (repeatable)')
    rn.add_argument('--from-queue', action='store_true', help='drain pending tickets from train-queue/pending/')
    rn.add_argument('--train-id', help='optional train identifier')
    rn.add_argument('--worktree', default=DEFAULT_HOT_WORKTREE_REL, help='hot worktree path')
    rn.add_argument('--close-row', action='append', default=[], help='board row ID to git mv into closed/ (repeatable)')
    rn.add_argument('--auto-render', action='store_true', help='run research.py render when gate plan requires it')
    rn.add_argument('--allow-lean', action='store_true', help='allow trains whose gate plan includes core run')
    rn.add_argument('--allow-headroom-override', action='store_true', help='pass GATE_HEADROOM=off to gate.py run')
    rn.add_argument('--max-retries', type=int, default=3, help='max auto-retries if main moves during validation')
    rn.add_argument('--dry-run', action='store_true', help='inspect planned batch without mutating repo')

    wt = sub.add_parser('watch', help='poll train-queue/pending/ and auto-land ready batches')
    wt.add_argument('--interval', type=int, default=30)
    wt.add_argument('--max-trains', type=int, default=0)
    wt.add_argument('--no-auto-render', action='store_true')
    wt.add_argument('--allow-headroom-override', action='store_true')

    args = ap.parse_args(argv)
    try:
        if args.command == 'status':
            print(json.dumps(status(worktree_rel=args.worktree), ensure_ascii=False, indent=2))
            return 0
        if args.command == 'enqueue':
            res = enqueue(
                args.branch,
                row=args.row,
                close_row=args.close_row,
                title=args.title,
                verify_cmds=args.verify_cmd,
                allow_lean=args.allow_lean,
            )
            print(json.dumps(res, ensure_ascii=False, indent=2))
            return 0
        if args.command == 'run':
            code, res = run_train(
                args.branch,
                from_queue=args.from_queue,
                train_id=args.train_id,
                worktree_path=args.worktree,
                close_rows=args.close_row,
                auto_render=args.auto_render,
                allow_lean=args.allow_lean,
                allow_headroom_override=args.allow_headroom_override,
                max_retries=args.max_retries,
                dry_run=args.dry_run,
            )
            print(json.dumps(res, ensure_ascii=False, indent=2))
            return code
        return watch(
            interval=args.interval,
            max_trains=args.max_trains,
            auto_render=not args.no_auto_render,
            allow_headroom_override=args.allow_headroom_override,
        )
    except Exception as exc:
        print(json.dumps({'status': 'error', 'error': str(exc)}, ensure_ascii=False, indent=2))
        return 1


if __name__ == '__main__':
    sys.exit(main())
