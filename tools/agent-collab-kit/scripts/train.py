#!/usr/bin/env python3
"""Config-driven MapReduce merge-train & lock-free dropbox queue (`train.py`).

Eliminates serial `main`-head contention and merge bottlenecks:
1. Enqueue: saves `refs/salvage/...` and drops atomic JSON ticket into
   `<git-common-dir>/collab-train/pending/`.
2. Map/Reduce: maintains one persistent CoW hot worktree, merges ready branches
   (`--no-ff`), auto-resolves configured hotspot files (`--ours` + single-pass
   regeneration at Root Reduce), verifies with `gate.py --train`, and isolates
   red branches cleanly via Drop-on-Red fast-evict + Binary Bisect fallback.
3. Supports `--reduce-only --output-branch NAME`, `watch` micro-batching, and
   atomic `--ff-only` landing onto `main` with automatic concurrent-advance retry.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Iterator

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
    main_checkout,
    sanitize_ref_part,
    utc_stamp,
    write_salvage_ref,
)
from gate import run_gate  # noqa: E402
from worktree import new_worktree  # noqa: E402


def queue_dirs(common_dir: Path) -> dict[str, Path]:
    base = common_dir / 'collab-train'
    dirs = {
        'base': base,
        'pending': base / 'pending',
        'landed': base / 'landed',
        'deferred': base / 'deferred',
    }
    for d in dirs.values():
        d.mkdir(parents=True, exist_ok=True)
    return dirs


def _read_tickets(folder: Path) -> list[tuple[Path, dict[str, Any]]]:
    out: list[tuple[Path, dict[str, Any]]] = []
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


def _move_ticket(src: Path, dest_dir: Path, extra: dict[str, Any]) -> Path:
    data = json.loads(src.read_text(encoding='utf-8'))
    data.update(extra)
    dest = dest_dir / src.name
    atomic_write_json(dest, data)
    if src.exists() and src != dest:
        src.unlink()
    return dest


@contextmanager
def _train_lock(common_dir: Path, wait_seconds: float = 120.0) -> Iterator[None]:
    with acquire_slot(
        common_dir / 'collab-train' / 'locks',
        max_slots=1,
        wait_seconds=wait_seconds,
        check_headroom=False,
        poll_seconds=0.25,
    ):
        yield


def _hotspot_rules(cfg: dict[str, Any]) -> list[tuple[int, list[str], str | list[str], list[str]]]:
    """Return ordered list of (phase_order, paths_globs, command, trigger_globs)."""
    hs = cfg.get('hotspots') or {}
    rules: list[tuple[int, list[str], str | list[str], list[str]]] = []
    for phase, key in ((0, 'lockfile_refresh'), (1, 'regenerate')):
        for entry in hs.get(key) or []:
            if not isinstance(entry, dict):
                continue
            globs: list[str] = []
            if isinstance(entry.get('paths'), list):
                globs.extend(str(p) for p in entry['paths'])
            if isinstance(entry.get('path'), str):
                globs.append(entry['path'])
            cmd = entry.get('command')
            triggers = [str(t) for t in (entry.get('triggers') or [])]
            if globs and cmd:
                rules.append((phase, globs, cmd, triggers))
    return rules


def _ensure_hot_worktree(source: Path, hot_rel: str, main_branch: str, config_path: Path | None) -> Path:
    hot = Path(hot_rel)
    if not hot.is_absolute():
        hot = (source / hot).resolve()
    else:
        hot = hot.resolve()
    if not hot.exists():
        hot.parent.mkdir(parents=True, exist_ok=True)
        new_worktree(
            hot,
            detach=True,
            start=main_branch,
            with_caches=False,
            with_env=False,
            here=source,
            config_path=config_path,
        )
    return hot


def _reset_hot_worktree(hot: Path, target_sha: str) -> None:
    subprocess.run(['git', 'merge', '--abort'], cwd=str(hot), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    git('checkout', '--detach', '-q', target_sha, cwd=hot)
    git('reset', '--hard', '-q', target_sha, cwd=hot)


def _run_shell_or_argv(cmd: str | list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    if isinstance(cmd, list):
        return subprocess.run(cmd, cwd=str(cwd), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return subprocess.run(cmd, cwd=str(cwd), shell=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def _match_hotspots(paths: list[str], rules: list[tuple[int, list[str], Any, list[str]]]) -> tuple[bool, list[tuple[int, Any]]]:
    """Check if every path matches a hotspot rule; return (all_matched, [(phase, cmd), ...])."""
    triggered: list[tuple[int, Any]] = []
    if not paths:
        return False, []
    for p in paths:
        matched_this = False
        for phase, globs, cmd, _ in rules:
            if any(glob_match(p, g) for g in globs):
                matched_this = True
                item = (phase, cmd)
                if item not in triggered:
                    triggered.append(item)
        if not matched_this:
            return False, []
    return True, triggered


def _merge_one_with_hotspots(
    hot: Path,
    rev: str,
    rules: list[tuple[int, list[str], Any, list[str]]],
) -> dict[str, Any]:
    proc = subprocess.run(
        ['git', 'merge', '--no-ff', '--no-edit', rev],
        cwd=str(hot),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode == 0:
        return {'ok': True, 'conflict_resolved': False, 'triggered': []}

    unmerged_raw = git('diff', '--name-only', '--diff-filter=U', cwd=hot).strip()
    unmerged = [line.strip() for line in unmerged_raw.splitlines() if line.strip()]
    all_hot, triggered = _match_hotspots(unmerged, rules)
    if unmerged and all_hot:
        git('checkout', '--ours', '--', *unmerged, cwd=hot)
        git('add', '--', *unmerged, cwd=hot)
        git('commit', '--no-edit', cwd=hot)
        return {'ok': True, 'conflict_resolved': True, 'conflicted_paths': unmerged, 'triggered': triggered}

    subprocess.run(['git', 'merge', '--abort'], cwd=str(hot), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    detail = proc.stderr.strip() or proc.stdout.strip() or 'merge conflict'
    return {'ok': False, 'conflict_files': unmerged, 'detail': detail}


def _collect_trigger_rules(
    hot: Path,
    base_sha: str,
    branch_sha: str,
    rules: list[tuple[int, list[str], Any, list[str]]],
) -> list[tuple[int, Any]]:
    diff_out = git('diff', '--name-only', f'{base_sha}...{branch_sha}', cwd=hot)
    changed = [ln.strip() for ln in diff_out.splitlines() if ln.strip()]
    triggered: list[tuple[int, Any]] = []
    for p in changed:
        for phase, _, cmd, triggers in rules:
            if triggers and any(glob_match(p, tg) for tg in triggers):
                item = (phase, cmd)
                if item not in triggered:
                    triggered.append(item)
    return triggered


def _build_and_verify_batch(
    candidates: list[dict[str, Any]],
    *,
    hot: Path,
    source: Path,
    main_sha: str,
    main_branch: str,
    cfg: dict[str, Any],
    tier: str,
    full: bool,
    allow_headroom: bool,
    config_path: Path | None,
) -> dict[str, Any]:
    _reset_hot_worktree(hot, main_sha)
    rules = _hotspot_rules(cfg)
    merged: list[dict[str, Any]] = []
    already_landed: list[dict[str, Any]] = []
    conflicts: list[dict[str, Any]] = []
    triggered_hotspots: list[tuple[int, Any]] = []

    for cand in candidates:
        sha = cand['sha']
        is_anc = subprocess.run(
            ['git', 'merge-base', '--is-ancestor', sha, main_sha],
            cwd=str(hot),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        ).returncode == 0
        if is_anc:
            already_landed.append(cand)
            continue

        mres = _merge_one_with_hotspots(hot, sha, rules)
        if not mres['ok']:
            conflicts.append({'candidate': cand, 'conflict_files': mres.get('conflict_files', []), 'detail': mres.get('detail', '')})
            continue
        merged.append(cand)
        for item in mres.get('triggered', []):
            if item not in triggered_hotspots:
                triggered_hotspots.append(item)
        for item in _collect_trigger_rules(hot, main_sha, sha, rules):
            if item not in triggered_hotspots:
                triggered_hotspots.append(item)

    if not merged:
        return {
            'status': 'no_clean_merges',
            'merged': [],
            'already_landed': already_landed,
            'conflicts': conflicts,
            'regen_runs': 0,
        }

    # Root Reduce single-pass hotspot regeneration (lockfile refresh before artifact regeneration)
    ordered_cmds: list[Any] = []
    for _, cmd in sorted(triggered_hotspots, key=lambda pair: pair[0]):
        if cmd not in ordered_cmds:
            ordered_cmds.append(cmd)

    regen_runs = 0
    for cmd in ordered_cmds:
        proc = _run_shell_or_argv(cmd, hot)
        regen_runs += 1
        if proc.returncode != 0:
            return {
                'status': 'hotspot_regen_failed',
                'merged': merged,
                'already_landed': already_landed,
                'conflicts': conflicts,
                'regen_runs': regen_runs,
                'failed_cmd': cmd,
                'detail': (proc.stderr or proc.stdout)[-800:],
            }

    if ordered_cmds:
        dirty = git('status', '--porcelain', '--untracked-files=normal', cwd=hot).strip()
        if dirty:
            git('add', '-A', cwd=hot)
            git('commit', '-m', 'chore(train): regenerate hotspot artifacts', cwd=hot)

    # Per-ticket verify commands
    for cand in merged:
        for vcmd in cand.get('verify_cmds') or ():
            proc = _run_shell_or_argv(vcmd, hot)
            if proc.returncode != 0:
                return {
                    'status': 'ticket_verify_failed',
                    'merged': merged,
                    'already_landed': already_landed,
                    'conflicts': conflicts,
                    'regen_runs': regen_runs,
                    'culprit': cand,
                    'failed_cmd': vcmd,
                    'detail': (proc.stderr or proc.stdout)[-800:],
                }

    train_shas = [c['sha'] for c in merged]
    gate_code, gate_payload = run_gate(
        here=hot,
        base=main_sha,
        tier=tier,
        full=full,
        train_branches=train_shas,
        allow_headroom=allow_headroom,
        config_path=config_path,
    )
    if gate_code != 0:
        return {
            'status': 'gate_failed',
            'merged': merged,
            'already_landed': already_landed,
            'conflicts': conflicts,
            'regen_runs': regen_runs,
            'failed': list(gate_payload.get('failing_checks') or ()),
            'gate': gate_payload,
            'tip_sha': git('rev-parse', 'HEAD', cwd=hot).strip(),
        }

    return {
        'status': 'ok',
        'merged': merged,
        'already_landed': already_landed,
        'conflicts': conflicts,
        'regen_runs': regen_runs,
        'gate': gate_payload,
        'tip_sha': git('rev-parse', 'HEAD', cwd=hot).strip(),
    }


def _collect_blamed(gate_payload: dict[str, Any], merged: list[dict[str, Any]]) -> tuple[list[dict[str, Any]], bool]:
    landings = gate_payload.get('landings') or []
    by_sha = {str(item.get('sha')): list(item.get('failed_checks') or ()) for item in landings if item.get('sha')}
    failed_all = set(gate_payload.get('failing_checks') or ())
    blamed: list[dict[str, Any]] = []
    covered: set[str] = set()
    for c in merged:
        fc = by_sha.get(c['sha']) or []
        if fc:
            blamed.append(c)
            covered.update(fc)
    exact_cover = bool(failed_all) and failed_all.issubset(covered)
    return blamed, exact_cover


def _reduce_clean_batch(
    initial_batch: list[dict[str, Any]],
    *,
    hot: Path,
    source: Path,
    main_sha: str,
    main_branch: str,
    cfg: dict[str, Any],
    qdirs: dict[str, Path],
    tid: str,
    tier: str,
    full: bool,
    allow_headroom: bool,
    drop_on_red: bool,
    reduce_only: bool,
    config_path: Path | None,
) -> tuple[dict[str, Any] | None, list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    all_already: dict[str, dict[str, Any]] = {}
    all_conflicts: dict[str, dict[str, Any]] = {}
    deferred_failures: list[dict[str, Any]] = []
    deferred_shas: set[str] = set()
    round_num = [0]

    def record_side(res: dict[str, Any]) -> None:
        for c in res.get('already_landed') or ():
            all_already[c['sha']] = c
        for cf in res.get('conflicts') or ():
            c = cf['candidate']
            all_conflicts[c['sha']] = cf

    def defer_cand(cand: dict[str, Any], reason: str, failed_checks: list[str], salvage_ref: str) -> None:
        if cand['sha'] in deferred_shas:
            return
        deferred_shas.add(cand['sha'])
        deferred_failures.append({
            'branch': cand['branch'],
            'sha': cand['sha'],
            'reason': reason,
            'failed_checks': failed_checks,
            'salvage_ref': salvage_ref,
        })
        if not reduce_only and cand.get('ticket_path') is not None and cand['ticket_path'].exists():
            _move_ticket(cand['ticket_path'], qdirs['deferred'], {
                'deferred_by': tid,
                'deferred_utc': utc_stamp(),
                'reason': reason,
                'failed_checks': failed_checks,
                'salvage_ref': salvage_ref,
            })

    def reduce_slice(slice_cands: list[dict[str, Any]]) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
        if not slice_cands:
            return None, None
        res = _build_and_verify_batch(
            slice_cands,
            hot=hot,
            source=source,
            main_sha=main_sha,
            main_branch=main_branch,
            cfg=cfg,
            tier=tier,
            full=full,
            allow_headroom=allow_headroom,
            config_path=config_path,
        )
        record_side(res)
        st = res['status']
        if st == 'ok':
            return res, None
        if st == 'no_clean_merges':
            return None, res

        salv = write_salvage_ref(source, f'train-{tid}-r{round_num[0]}', git('rev-parse', 'HEAD', cwd=hot).strip())
        round_num[0] += 1
        merged_here = res['merged']

        if st == 'ticket_verify_failed':
            culprit = res['culprit']
            if not drop_on_red:
                return None, {**res, 'salvage_ref': salv}
            defer_cand(culprit, 'ticket_verify_failed', [str(res.get('failed_cmd', ''))], salv)
            rem = [c for c in merged_here if c['sha'] != culprit['sha']]
            return reduce_slice(rem) if rem else (None, {**res, 'salvage_ref': salv})

        if st not in ('gate_failed', 'hotspot_regen_failed'):
            return None, {**res, 'salvage_ref': salv}

        failed_checks = list(res.get('failed') or ([str(res.get('failed_cmd', st))] if res.get('failed_cmd') else [st]))
        if not drop_on_red:
            return None, {**res, 'salvage_ref': salv}

        if len(merged_here) == 1:
            defer_cand(merged_here[0], st, failed_checks, salv)
            return None, {**res, 'salvage_ref': salv}

        # Fast-evict using gate --train per-branch blame when a strict non-empty subset explains every failure
        if st == 'gate_failed':
            blamed, exact_cover = _collect_blamed(res['gate'], merged_here)
            if 0 < len(blamed) < len(merged_here) and exact_cover:
                blamed_shas = {b['sha'] for b in blamed}
                for b in blamed:
                    defer_cand(b, 'gate_blame', failed_checks, salv)
                rem = [c for c in merged_here if c['sha'] not in blamed_shas]
                return reduce_slice(rem)

        # Binary bisect fallback
        mid = len(merged_here) // 2
        left_res, left_err = reduce_slice(merged_here[:mid])
        right_res, right_err = reduce_slice(merged_here[mid:])

        if left_res and right_res:
            combined = left_res['merged'] + right_res['merged']
            comb = _build_and_verify_batch(
                combined,
                hot=hot,
                source=source,
                main_sha=main_sha,
                main_branch=main_branch,
                cfg=cfg,
                tier=tier,
                full=full,
                allow_headroom=allow_headroom,
                config_path=config_path,
            )
            record_side(comb)
            if comb['status'] == 'ok':
                return comb, None
            salv_comb = write_salvage_ref(source, f'train-{tid}-r{round_num[0]}', git('rev-parse', 'HEAD', cwd=hot).strip())
            round_num[0] += 1
            keep_left = len(left_res['merged']) >= len(right_res['merged'])
            winner_cands = left_res['merged'] if keep_left else right_res['merged']
            loser_cands = right_res['merged'] if keep_left else left_res['merged']
            for lc in loser_cands:
                defer_cand(lc, 'batch_interaction_failure', list(comb.get('failed') or ()), salv_comb)
            rebuilt = _build_and_verify_batch(
                winner_cands,
                hot=hot,
                source=source,
                main_sha=main_sha,
                main_branch=main_branch,
                cfg=cfg,
                tier=tier,
                full=full,
                allow_headroom=allow_headroom,
                config_path=config_path,
            )
            return (rebuilt, None) if rebuilt['status'] == 'ok' else (None, rebuilt)

        winner = left_res or right_res
        if winner is not None:
            cur_head = git('rev-parse', 'HEAD', cwd=hot).strip()
            if cur_head != winner.get('tip_sha'):
                rebuilt = _build_and_verify_batch(
                    winner['merged'],
                    hot=hot,
                    source=source,
                    main_sha=main_sha,
                    main_branch=main_branch,
                    cfg=cfg,
                    tier=tier,
                    full=full,
                    allow_headroom=allow_headroom,
                    config_path=config_path,
                )
                return (rebuilt, None) if rebuilt['status'] == 'ok' else (None, rebuilt)
            return winner, None

        return None, (right_err or left_err)

    winner, last_err = reduce_slice(initial_batch)
    already_list = list(all_already.values())
    conflict_list = list(all_conflicts.values())

    if not reduce_only:
        for c in already_list:
            tp = c.get('ticket_path')
            if tp is not None and tp.exists():
                _move_ticket(tp, qdirs['landed'], {
                    'train_id': tid,
                    'landed_utc': utc_stamp(),
                    'note': 'already_ancestor_of_main',
                })
        for cf in conflict_list:
            c = cf['candidate']
            tp = c.get('ticket_path')
            if tp is not None and tp.exists():
                _move_ticket(tp, qdirs['deferred'], {
                    'deferred_by': tid,
                    'deferred_utc': utc_stamp(),
                    'reason': 'merge_conflict',
                    'conflict_files': cf.get('conflict_files', [])[:30],
                })

    return winner, already_list, conflict_list, deferred_failures, ([last_err] if last_err else [])


def enqueue(
    *,
    branch: str,
    ticket_id: str | None = None,
    title: str | None = None,
    verify_cmds: list[str] | None = None,
    here: Path | None = None,
    config_path: Path | None = None,
) -> dict[str, Any]:
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    qdirs = queue_dirs(common_dir)
    sha = git('rev-parse', '--verify', f'{branch}^{{commit}}', cwd=source).strip()
    salvage_ref = write_salvage_ref(source, f'queue-{branch}', sha)
    stamp = utc_stamp()
    safe_id = sanitize_ref_part(ticket_id or branch, max_len=48)
    fname = f'{stamp}-{safe_id}.json'
    ticket_path = qdirs['pending'] / fname
    payload = {
        'id': f'{stamp}-{safe_id}',
        'created_utc': stamp,
        'enqueued_epoch': time.time(),
        'branch': branch,
        'sha': sha,
        'salvage_ref': salvage_ref,
        'title': title or branch,
        'verify_cmds': list(verify_cmds or ()),
    }
    atomic_write_json(ticket_path, payload)
    return {'status': 'enqueued', 'ticket': str(ticket_path), **payload}


def status_train(*, here: Path | None = None, config_path: Path | None = None) -> dict[str, Any]:
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    cfg = load_config(source, config_path)
    qdirs = queue_dirs(common_dir)
    main_branch = str(cfg.get('main_branch', 'main'))
    main_sha = git('rev-parse', '--verify', main_branch, cwd=source).strip()
    pending = [{'file': p.name, **t} for p, t in _read_tickets(qdirs['pending'])]
    deferred = [{'file': p.name, **t} for p, t in _read_tickets(qdirs['deferred'])]
    landed = [{'file': p.name, **t} for p, t in _read_tickets(qdirs['landed'])]
    return {
        'main': str(source),
        'main_branch': main_branch,
        'main_sha': main_sha[:12],
        'pending_count': len(pending),
        'pending': pending,
        'deferred_count': len(deferred),
        'deferred': deferred,
        'landed_recent': landed[-10:],
    }


def _fast_forward_main(source: Path, main_branch: str, tip_sha: str) -> tuple[bool, str]:
    cur_branch = git('rev-parse', '--abbrev-ref', 'HEAD', cwd=source).strip()
    if cur_branch == main_branch:
        proc = subprocess.run(
            ['git', 'merge', '--ff-only', tip_sha],
            cwd=str(source),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        return proc.returncode == 0, (proc.stderr or proc.stdout).strip()
    # main_branch isn't checked out in `source`; safely fast-forward if tip is descendant of main_branch
    is_anc = subprocess.run(
        ['git', 'merge-base', '--is-ancestor', main_branch, tip_sha],
        cwd=str(source),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ).returncode == 0
    if not is_anc:
        return False, f'{tip_sha[:12]} is not a fast-forward descendant of {main_branch}'
    git('update-ref', f'refs/heads/{main_branch}', tip_sha, cwd=source)
    return True, 'updated ref'


def land_train(
    *,
    branches: list[str] | None = None,
    from_queue: bool = False,
    tier: str = 'all',
    full: bool = False,
    reduce_only: bool = False,
    output_branch: str | None = None,
    isolate: bool = True,
    allow_headroom: bool = True,
    max_retries: int = 3,
    dry_run: bool = False,
    here: Path | None = None,
    config_path: Path | None = None,
) -> tuple[int, dict[str, Any]]:
    t0 = time.monotonic()
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    cfg = load_config(source, config_path)
    qdirs = queue_dirs(common_dir)
    main_branch = str(cfg.get('main_branch', 'main'))
    tid = f'TRAIN-{utc_stamp()}'

    if reduce_only and not output_branch:
        raise ValueError('--reduce-only requires --output-branch NAME')

    raw_candidates: list[dict[str, Any]] = []
    if from_queue:
        for p, t in _read_tickets(qdirs['pending']):
            raw_candidates.append({
                'ticket_path': p,
                'branch': t.get('branch') or t.get('sha'),
                'sha': t.get('sha'),
                'verify_cmds': list(t.get('verify_cmds') or ()),
                'title': t.get('title') or t.get('branch'),
            })
    for b in branches or ():
        raw_candidates.append({
            'ticket_path': None,
            'branch': b,
            'sha': None,
            'verify_cmds': [],
            'title': b,
        })

    if not raw_candidates:
        return 0, {'train_id': tid, 'status': 'empty_queue', 'elapsed_seconds': round(time.monotonic() - t0, 3)}

    resolved: list[dict[str, Any]] = []
    unresolved: list[dict[str, Any]] = []
    for cand in raw_candidates:
        ref = cand['sha'] or cand['branch']
        proc = subprocess.run(
            ['git', 'rev-parse', '--verify', f'{ref}^{{commit}}'],
            cwd=str(source),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode != 0:
            unresolved.append({'branch': cand['branch'], 'error': proc.stderr.strip()})
            if not dry_run and not reduce_only and cand.get('ticket_path') and cand['ticket_path'].exists():
                _move_ticket(cand['ticket_path'], qdirs['deferred'], {
                    'deferred_by': tid,
                    'deferred_utc': utc_stamp(),
                    'reason': 'unresolved_ref',
                })
            continue
        resolved.append({**cand, 'sha': proc.stdout.strip()})

    if dry_run:
        return 0, {
            'train_id': tid,
            'status': 'dry_run',
            'main_branch': main_branch,
            'resolved': [{'branch': c['branch'], 'sha': c['sha'][:12]} for c in resolved],
            'unresolved': unresolved,
        }

    if not resolved:
        return 1, {'train_id': tid, 'status': 'nothing_resolved', 'unresolved': unresolved}

    with _train_lock(common_dir):
        hot = _ensure_hot_worktree(source, str(cfg.get('train_worktree', '.claude/worktrees/collab-train-auto')), main_branch, config_path)
        active = list(resolved)
        all_already: list[dict[str, Any]] = []
        all_conflicts: list[dict[str, Any]] = []
        all_deferred: list[dict[str, Any]] = []

        for attempt in range(max(1, max_retries)):
            main_sha = git('rev-parse', '--verify', main_branch, cwd=source).strip()
            winner, already, conflicts, deferred, errors = _reduce_clean_batch(
                active,
                hot=hot,
                source=source,
                main_sha=main_sha,
                main_branch=main_branch,
                cfg=cfg,
                qdirs=qdirs,
                tid=tid,
                tier=tier,
                full=full,
                allow_headroom=allow_headroom,
                drop_on_red=isolate,
                reduce_only=reduce_only,
                config_path=config_path,
            )
            all_already.extend(already)
            all_conflicts.extend(conflicts)
            all_deferred.extend(deferred)

            if winner is None:
                if all_already and not all_conflicts and not all_deferred and not errors:
                    return 0, {
                        'train_id': tid,
                        'status': 'already_landed',
                        'already_landed': [c['branch'] for c in all_already],
                        'elapsed_seconds': round(time.monotonic() - t0, 3),
                    }
                return 1, {
                    'train_id': tid,
                    'status': 'no_green_batch',
                    'already_landed': [c['branch'] for c in all_already],
                    'conflicts': [{'branch': cf['candidate']['branch'], 'files': cf.get('conflict_files', [])} for cf in all_conflicts],
                    'deferred': all_deferred,
                    'errors': errors,
                    'elapsed_seconds': round(time.monotonic() - t0, 3),
                }

            tip_sha = winner['tip_sha']
            if reduce_only:
                assert_branch = str(output_branch)
                git('branch', '-f', assert_branch, tip_sha, cwd=source)
                return 0, {
                    'train_id': tid,
                    'status': 'reduced_only',
                    'output_branch': assert_branch,
                    'tip_sha': tip_sha,
                    'merged': [c['branch'] for c in winner['merged']],
                    'regen_runs': winner['regen_runs'],
                    'deferred': all_deferred,
                    'conflicts': [{'branch': cf['candidate']['branch'], 'files': cf.get('conflict_files', [])} for cf in all_conflicts],
                    'elapsed_seconds': round(time.monotonic() - t0, 3),
                }

            new_main_sha = git('rev-parse', '--verify', main_branch, cwd=source).strip()
            if new_main_sha != main_sha and attempt + 1 < max_retries:
                active = list(winner['merged'])
                continue

            ok_ff, ff_msg = _fast_forward_main(source, main_branch, tip_sha)
            if not ok_ff:
                if attempt + 1 < max_retries:
                    active = list(winner['merged'])
                    continue
                return 1, {
                    'train_id': tid,
                    'status': 'ff_only_failed',
                    'detail': ff_msg,
                    'elapsed_seconds': round(time.monotonic() - t0, 3),
                }

            landed_main = git('rev-parse', '--verify', main_branch, cwd=source).strip()
            for c in winner['merged']:
                tp = c.get('ticket_path')
                if tp is not None and tp.exists():
                    _move_ticket(tp, qdirs['landed'], {
                        'landed_by': tid,
                        'landed_utc': utc_stamp(),
                        'landed_main_sha': landed_main,
                    })

            return 0, {
                'train_id': tid,
                'status': 'landed',
                'main_branch': main_branch,
                'main_sha': landed_main,
                'merged': [c['branch'] for c in winner['merged']],
                'regen_runs': winner['regen_runs'],
                'already_landed': [c['branch'] for c in all_already],
                'conflicts': [{'branch': cf['candidate']['branch'], 'files': cf.get('conflict_files', [])} for cf in all_conflicts],
                'deferred': all_deferred,
                'elapsed_seconds': round(time.monotonic() - t0, 3),
            }

    return 1, {'train_id': tid, 'status': 'exhausted_retries'}


def _should_dispatch_batch(
    tickets: list[tuple[Path, dict[str, Any]]],
    *,
    now: float,
    batch_size: int,
    batch_wait: float,
) -> tuple[bool, str]:
    if not tickets:
        return False, 'empty'
    if len(tickets) >= max(1, batch_size):
        return True, f'batch_size>={batch_size}'
    oldest_epoch = min(float(t.get('enqueued_epoch', now)) for _, t in tickets)
    age = max(0.0, now - oldest_epoch)
    if age >= max(0.0, batch_wait):
        return True, f'oldest_age={round(age, 1)}s>={batch_wait}s'
    return False, f'waiting(count={len(tickets)}/{batch_size}, age={round(age, 1)}s/{batch_wait}s)'


def watch_train(
    *,
    batch_size: int = 4,
    batch_wait: float = 15.0,
    poll: float = 5.0,
    max_cycles: int = 0,
    once: bool = False,
    tier: str = 'all',
    allow_headroom: bool = True,
    here: Path | None = None,
    config_path: Path | None = None,
) -> dict[str, Any]:
    source = main_checkout(here)
    common_dir = git_common_dir(source)
    qdirs = queue_dirs(common_dir)
    runs: list[dict[str, Any]] = []
    cycles = 0
    while True:
        cycles += 1
        tickets = _read_tickets(qdirs['pending'])
        dispatch, reason = _should_dispatch_batch(
            tickets,
            now=time.time(),
            batch_size=batch_size,
            batch_wait=batch_wait,
        )
        if dispatch:
            code, payload = land_train(
                from_queue=True,
                tier=tier,
                allow_headroom=allow_headroom,
                here=source,
                config_path=config_path,
            )
            runs.append({'cycle': cycles, 'reason': reason, 'code': code, 'payload': payload})
        else:
            runs.append({'cycle': cycles, 'reason': reason, 'dispatched': False})
        if once or (max_cycles > 0 and cycles >= max_cycles):
            break
        time.sleep(max(0.2, poll))
    return {'cycles': cycles, 'runs': runs}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='MapReduce merge-train & lock-free dropbox queue.')
    sub = parser.add_subparsers(dest='cmd', required=True)

    p_status = sub.add_parser('status', help='Show queue and main status')
    p_status.add_argument('--repo', type=Path, default=None)
    p_status.add_argument('--config', type=Path, default=None)

    p_enq = sub.add_parser('enqueue', help='Salvage & enqueue a ready branch')
    p_enq.add_argument('--branch', required=True, type=str)
    p_enq.add_argument('--id', default=None, type=str)
    p_enq.add_argument('--title', default=None, type=str)
    p_enq.add_argument('--verify-cmd', action='append', default=[])
    p_enq.add_argument('--repo', type=Path, default=None)
    p_enq.add_argument('--config', type=Path, default=None)

    p_land = sub.add_parser('land', help='Merge, resolve hotspots, verify, bisect red branches, and land')
    p_land.add_argument('--from-queue', action='store_true')
    p_land.add_argument('--branch', action='append', default=[])
    p_land.add_argument('--tier', choices=('inner', 'seal', 'all'), default='all')
    p_land.add_argument('--full', action='store_true')
    p_land.add_argument('--reduce-only', action='store_true')
    p_land.add_argument('--output-branch', type=str, default=None)
    p_land.add_argument('--no-isolate', action='store_true')
    p_land.add_argument('--no-headroom', action='store_true')
    p_land.add_argument('--dry-run', action='store_true')
    p_land.add_argument('--repo', type=Path, default=None)
    p_land.add_argument('--config', type=Path, default=None)

    p_watch = sub.add_parser('watch', help='Micro-batch pending queue tickets automatically')
    p_watch.add_argument('--batch-size', type=int, default=4)
    p_watch.add_argument('--batch-wait', type=float, default=15.0)
    p_watch.add_argument('--poll', type=float, default=5.0)
    p_watch.add_argument('--max-cycles', type=int, default=0)
    p_watch.add_argument('--once', action='store_true')
    p_watch.add_argument('--tier', choices=('inner', 'seal', 'all'), default='all')
    p_watch.add_argument('--no-headroom', action='store_true')
    p_watch.add_argument('--repo', type=Path, default=None)
    p_watch.add_argument('--config', type=Path, default=None)

    args = parser.parse_args(argv)
    if args.cmd == 'status':
        print(json.dumps(status_train(here=args.repo, config_path=args.config), ensure_ascii=False, indent=2))
        return 0
    if args.cmd == 'enqueue':
        print(json.dumps(enqueue(
            branch=args.branch,
            ticket_id=args.id,
            title=args.title,
            verify_cmds=args.verify_cmd,
            here=args.repo,
            config_path=args.config,
        ), ensure_ascii=False, indent=2))
        return 0
    if args.cmd == 'land':
        code, payload = land_train(
            branches=args.branch,
            from_queue=args.from_queue,
            tier=args.tier,
            full=args.full,
            reduce_only=args.reduce_only,
            output_branch=args.output_branch,
            isolate=not args.no_isolate,
            allow_headroom=not args.no_headroom,
            dry_run=args.dry_run,
            here=args.repo,
            config_path=args.config,
        )
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return code
    if args.cmd == 'watch':
        print(json.dumps(watch_train(
            batch_size=args.batch_size,
            batch_wait=args.batch_wait,
            poll=args.poll,
            max_cycles=args.max_cycles,
            once=args.once,
            tier=args.tier,
            allow_headroom=not args.no_headroom,
            here=args.repo,
            config_path=args.config,
        ), ensure_ascii=False, indent=2))
        return 0
    return 1


if __name__ == '__main__':
    raise SystemExit(main())
