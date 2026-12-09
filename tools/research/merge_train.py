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
from typing import Callable
import urllib.request

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
DEFAULT_HOT_WORKTREE_REL = '.claude/worktrees/hc-train-auto'
PY = (sys.executable, '-B', '-O')
_LEAN_ROOT_REL = 'experiments/integrated-correction/general-framework/generative-basis/lean'
_CONVERSATION_OWNER_CACHE: dict[tuple[str, str], dict] = {}
HOTSPOT_GENERATED = frozenset({
    'sources/README.md',
    '_process/DIRECTIVE-INDEX.md',
    '_process/architecture/generated-manifest.json',
    'papers/CATALOG.json',
    'papers/README.md',
    'theories/becoming/chapters/README.md',
    '_process/research/README.md',
})
TRAIN_OWNED_DERIVED = HOTSPOT_GENERATED | frozenset({
    'theories/becoming/results/LEAN-INDEX.md',
    'theories/becoming/results/data/lean-index.json',
    'theories/becoming/results/data/source-index.json',
    'theories/becoming/results/data/living-lenses.json',
    'theories/becoming/results/data/shared-laws.json',
    'theories/becoming/results/data/core-layers.json',
    'theories/becoming/results/data/theory-graph.json',
    '_process/navigation/zh-editions.json',
    'experiments/m5-shell-retirement-kit/results/m5_retirement_manifest.json',
})
_WAITING_AT_RE = re.compile(r'`([A-Za-z0-9._/-]+)`\s*@\s*`([0-9a-f]{7,40})`')
_WAITING_BRANCH_RE = re.compile(r'\bon\s+branch\s+`([A-Za-z0-9._/-]+)`')
_WAITING_COMMIT_RE = re.compile(r'(?:`commit:\s*([0-9a-f]{7,40})`|\bcommit[:\s]+`?([0-9a-f]{7,40})`?)')
_WAITING_SALVAGE_RE = re.compile(r'(?:`salvage:\s*(refs/salvage/[^`\s,)]+)`|\bsalvage\s+`(refs/salvage/[^`\s,)]+)`)')
_PAPER_JSON_RE = re.compile(r'^papers/([^/]+)/paper\.json$')
_PAPER_LABEL_RE = re.compile(r'\bPaper\s+#?\d+\b', re.IGNORECASE)
_BOARD_ROW_RE = re.compile(r'^_process/board/(?:rows|closed)/[^/]+\.md$')
_ORDER_LINE_RE = re.compile(r'^order:\s*(\d+)\b', re.MULTILINE)
_ITEM_LINE_RE = re.compile(r'^item:\s*(\S+)', re.MULTILINE)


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


def _parse_waiting_card(main_root: Path, body: str) -> dict:
    """Extract and verify git commit/branch/salvage metadata from a board waiting clause."""
    branch_hint: str | None = None
    commit_hint: str | None = None
    salvage_ref: str | None = None

    m_at = _WAITING_AT_RE.search(body)
    if m_at:
        branch_hint, commit_hint = m_at.group(1), m_at.group(2)
    else:
        m_br = _WAITING_BRANCH_RE.search(body)
        if m_br:
            branch_hint = m_br.group(1)
        m_cm = _WAITING_COMMIT_RE.search(body)
        if m_cm:
            commit_hint = m_cm.group(1) or m_cm.group(2)

    m_sal = _WAITING_SALVAGE_RE.search(body)
    if m_sal:
        salvage_ref = m_sal.group(1) or m_sal.group(2)

    resolved_sha: str | None = None
    resolved_branch = branch_hint
    for candidate_ref in (commit_hint, salvage_ref, branch_hint):
        if not candidate_ref:
            continue
        proc = _git('rev-parse', '--verify', f'{candidate_ref}^{{commit}}', cwd=main_root, check=False)
        if proc.returncode == 0:
            resolved_sha = proc.stdout.strip()
            break

    branch_head_differs = False
    if resolved_sha and branch_hint:
        bproc = _git('rev-parse', '--verify', f'{branch_hint}^{{commit}}', cwd=main_root, check=False)
        if bproc.returncode == 0 and bproc.stdout.strip() != resolved_sha:
            branch_head_differs = True

    return {
        'parseable': bool(resolved_sha),
        'resolved_branch': resolved_branch,
        'resolved_sha': resolved_sha,
        'salvage_ref': salvage_ref,
        'branch_head_differs': branch_head_differs,
    }


def _mark_waiting_card_landed(worktree: Path, rel: str) -> bool:
    """Flip `state: waiting` -> `state: landed` in a board queue card's YAML frontmatter."""
    rel_clean = rel if rel.startswith('_process/board/') else f'_process/board/{rel}'
    path = worktree / rel_clean
    if not path.is_file():
        return False
    text = path.read_text(encoding='utf-8')
    parts = text.split('---', 2)
    if len(parts) < 3 or parts[0] != '':
        return False
    fm = parts[1]
    updated_fm, count = re.subn(r'^state:\s*waiting\b', 'state: landed', fm, count=1, flags=re.MULTILINE)
    if count == 0:
        return False
    path.write_text('---' + updated_fm + '---' + parts[2], encoding='utf-8')
    return True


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
                waiting.append({**entry, **_parse_waiting_card(main_root, body)})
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
    """Advise 2 concurrent `-j 1` leaf Mathlib Lean slots only under healthy swap/disk headroom."""
    if room.get('short'):
        return 0
    swap = room.get('swap_used_gb')
    disk = room.get('free_disk_gb')
    if swap is not None and swap < 14.0 and disk is not None and disk >= 30.0:
        return 2
    return 1


def _recommended_lean_light_slots(room: dict) -> int:
    """Advise lightweight `Init`-only (`mathlib: false`) Lean fast-lane slots independent of Mathlib RAM pressure."""
    if room.get('short'):
        return 0
    swap = room.get('swap_used_gb')
    disk = room.get('free_disk_gb')
    if swap is not None and swap < 14.0 and disk is not None and disk >= 30.0:
        return 4
    return 2


def _recommended_lean_threads(heavy_slots: int, cpus: int | None = None) -> int:
    """Advise intra-process `-j` Lean worker threads (up to 4 under Solo heavy slot to use idle cores safely)."""
    if heavy_slots <= 0:
        return 0
    c = cpus or os.cpu_count() or 2
    if heavy_slots == 1:
        return max(2, min(4, c // 3))
    return 2


def _load_generated_manifest_paths(source: Path, base_sha: str) -> frozenset[str]:
    """Load generated file paths from `_process/architecture/generated-manifest.json` (read-only)."""
    raw: str | None = None
    proc = _git('show', f'{base_sha}:_process/architecture/generated-manifest.json', cwd=source, check=False)
    if proc.returncode == 0 and proc.stdout.strip():
        raw = proc.stdout
    else:
        manifest_path = source / '_process/architecture/generated-manifest.json'
        if manifest_path.is_file():
            try:
                raw = manifest_path.read_text(encoding='utf-8')
            except OSError:
                raw = None
    if not raw:
        return frozenset()
    try:
        data = json.loads(raw)
    except ValueError:
        return frozenset()
    files = data.get('files') if isinstance(data, dict) else None
    if not isinstance(files, dict):
        return frozenset()
    return frozenset(str(k) for k in files.keys())


def _load_catalog_allocated_slugs(source: Path, base_sha: str) -> set[str]:
    """Return paper slugs that already hold an allocated `series_number` in `papers/CATALOG.json`."""
    proc = _git('show', f'{base_sha}:papers/CATALOG.json', cwd=source, check=False)
    if proc.returncode != 0 or not proc.stdout.strip():
        return set()
    try:
        data = json.loads(proc.stdout)
    except ValueError:
        return set()
    slugs: set[str] = set()
    for entry in data.get('papers') or ():
        if not isinstance(entry, dict) or entry.get('series_number') is None:
            continue
        directory = str(entry.get('directory') or '').strip('/')
        if directory.startswith('papers/'):
            parts = directory.split('/', 2)
            if len(parts) >= 2 and parts[1]:
                slugs.add(parts[1])
    return slugs


def _branch_changed_files(source: Path, base_sha: str, target_sha: str) -> tuple[str, list[str]]:
    """Return `(merge_base_sha, changed_paths)` between `base_sha` and `target_sha`."""
    mb_proc = _git('merge-base', base_sha, target_sha, cwd=source, check=False)
    mb = mb_proc.stdout.strip() if mb_proc.returncode == 0 and mb_proc.stdout.strip() else base_sha
    out = _git('diff', '--name-only', '-z', mb, target_sha, cwd=source, check=False).stdout
    return mb, [p for p in out.split('\0') if p]


def _worktree_entries(source: Path) -> list[dict[str, str]]:
    """Parse `git worktree list --porcelain` into entry dicts."""
    out = _git('worktree', 'list', '--porcelain', cwd=source, check=False).stdout
    entries: list[dict[str, str]] = []
    cur: dict[str, str] = {}
    for line in out.splitlines():
        if line.startswith('worktree '):
            if cur:
                entries.append(cur)
            cur = {'path': line[len('worktree '):]}
        elif line.startswith('HEAD '):
            cur['head'] = line[len('HEAD '):]
        elif line.startswith('branch '):
            cur['branch'] = line[len('branch '):]
    if cur:
        entries.append(cur)
    return entries


def _active_hc1_trains(
    source: Path,
    main_sha: str,
    *,
    exclude_worktree: Path | None = None,
) -> list[dict]:
    """Detect active HC1 train worktrees (e.g. `hc-train-1`) with unlanded commits or edits."""
    source_res = source.resolve()
    excl_res = exclude_worktree.resolve() if exclude_worktree is not None else None
    active: list[dict] = []
    for entry in _worktree_entries(source):
        wt_raw = entry.get('path')
        if not wt_raw:
            continue
        wt_path = Path(wt_raw).resolve()
        if wt_path == source_res or (excl_res is not None and wt_path == excl_res):
            continue
        if wt_path.name == 'hc-train-auto' or not wt_path.is_dir():
            continue
        branch_full = entry.get('branch', '')
        branch_short = branch_full.removeprefix('refs/heads/')
        if not (wt_path.name.startswith('hc-train-') or branch_short.startswith('antigravity/hc-train-')):
            continue
        wt_head = entry.get('head', '')
        ahead = 0
        if wt_head:
            cnt = _git('rev-list', '--count', f'{main_sha}..{wt_head}', cwd=source, check=False)
            if cnt.returncode == 0 and cnt.stdout.strip().isdigit():
                ahead = int(cnt.stdout.strip())
        dirty = bool(
            _git('status', '--porcelain', '--untracked-files=no', cwd=wt_path, check=False).stdout.strip()
        )
        if ahead > 0 or dirty:
            active.append({
                'worktree': str(wt_path),
                'branch': branch_short or '(detached)',
                'head': wt_head[:12],
                'ahead_of_main': ahead,
                'dirty': dirty,
            })
    return active


def _fetch_conversation_ls(addr: str, csrf: str, cid: str, timeout: float = 2.0) -> dict | None:
    """Query the local Antigravity language server for conversation metadata."""
    try:
        req = urllib.request.Request(
            f'http://{addr}/product.v1.ConversationService/GetConversation',
            data=json.dumps({'conversationId': cid}).encode('utf-8'),
            headers={
                'Content-Type': 'application/json',
                'Connect-Protocol-Version': '1',
                'x-antigravity-csrf-token': csrf,
            },
            method='POST',
        )
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = json.loads(resp.read().decode('utf-8'))
        return data if isinstance(data, dict) else None
    except Exception:
        return None


def resolve_conversation_owner(
    conversation_id: str | None = None,
    *,
    env: dict[str, str] | None = None,
    timeout: float = 2.0,
    fetcher: Callable[[str], dict | None] | None = None,
) -> dict:
    """Resolve a conversation ID (or `$ANTIGRAVITY_CONVERSATION_ID`) to its top-level root owner."""
    env_map = os.environ if env is None else env
    cid = (conversation_id or env_map.get('ANTIGRAVITY_CONVERSATION_ID') or '').strip()
    if not cid:
        return {}

    addr = (env_map.get('ANTIGRAVITY_LS_ADDRESS') or '').strip()
    csrf = (env_map.get('ANTIGRAVITY_CSRF_TOKEN') or '').strip()
    if fetcher is None and (addr, cid) in _CONVERSATION_OWNER_CACHE:
        return dict(_CONVERSATION_OWNER_CACHE[(addr, cid)])

    def _safe_fetch(target_id: str) -> dict | None:
        if fetcher is not None:
            try:
                res = fetcher(target_id)
                return res if isinstance(res, dict) else None
            except Exception:
                return None
        if addr and csrf:
            return _fetch_conversation_ls(addr, csrf, target_id, timeout=timeout)
        return None

    conv = _safe_fetch(cid)
    meta = (conv or {}).get('metadata') or {}
    parent_id = str(meta.get('parentConversationId') or '').strip()
    root_id = str(meta.get('rootConversationId') or '').strip() or cid
    root_conv = _safe_fetch(root_id) if root_id != cid else conv
    ann = (root_conv or {}).get('annotations') or {}
    st = (root_conv or {}).get('state') or {}
    raw_title = str(ann.get('title') or st.get('summary') or '').strip().replace('\n', ' ')

    result: dict[str, object] = {
        'conversation_id': cid,
        'root_conversation_id': root_id,
        'is_child_session': bool(parent_id) or (root_id != cid),
    }
    if parent_id:
        result['parent_conversation_id'] = parent_id
    if raw_title:
        result['root_title'] = raw_title[:160]
    result['root_link'] = f'[{raw_title[:80]}](conversation://{root_id})' if raw_title else f'conversation://{root_id}'

    if fetcher is None:
        _CONVERSATION_OWNER_CACHE[(addr, cid)] = dict(result)
    return result


def _preflight_anti_drift(source: Path, sha: str, changed: list[str]) -> list[dict]:
    """Run read-only anti-drift checks (Gates 2, 3a, 3b, 3c) on changed active `.lean` files."""
    prefix = f'{_LEAN_ROOT_REL}/'
    lean_paths = [
        p for p in changed
        if p.startswith(prefix) and p.endswith('.lean') and '/.lake/' not in p
    ]
    if not lean_paths:
        return []

    from tools.research.tests import test_anti_drift_gates as adg

    lake_proc = _git('show', f'{sha}:{_LEAN_ROOT_REL}/lakefile.toml', cwd=source, check=False)
    active_src_dirs: set[str] | None = None
    if lake_proc.returncode == 0 and lake_proc.stdout.strip():
        active_src_dirs = set()
        for block in lake_proc.stdout.split('[[lean_lib]]')[1:]:
            m = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', block)
            if m:
                sd = m.group(1)
                if not sd.startswith('..') and sd not in adg.LEGACY_SRC_DIRS:
                    active_src_dirs.add(sd)

    pairs: list[tuple[str, str]] = []
    for p in lean_paths:
        rel = p[len(prefix):]
        if active_src_dirs is not None:
            if rel != 'GenerativeCore.lean' and not any(rel.startswith(f'{sd}/') for sd in active_src_dirs):
                continue
        show_proc = _git('show', f'{sha}:{p}', cwd=source, check=False)
        if show_proc.returncode == 0:
            pairs.append((rel, show_proc.stdout))
    if not pairs:
        return []

    theorems = adg.scan_theorems(pairs)
    decls = adg.scan_declarations(pairs)
    violations: list[dict] = []
    for rel, name in sorted(adg.find_underscore_premises(theorems) - adg.GRANDFATHERED_UNDERSCORE_PREMISES):
        violations.append({'gate': 'gate2_unused_premise', 'file': rel, 'theorem': name})
    for rel, line_no, name in adg.find_empty_firewall2(theorems):
        if (rel, name) not in adg.GRANDFATHERED_EMPTY_FIREWALL2:
            violations.append({'gate': 'gate3a_empty_firewall2', 'file': rel, 'line': line_no, 'theorem': name})
    for rel, name in sorted(adg.find_tuple_conjunctions(theorems) - adg.GRANDFATHERED_TUPLE_CONJUNCTIONS):
        violations.append({'gate': 'gate3b_tuple_conjunction', 'file': rel, 'theorem': name})
    for rel, name in sorted(adg.find_new_firewall_boilerplate(decls)):
        violations.append({'gate': 'gate3c_firewall_boilerplate', 'file': rel, 'declaration': name})
    return violations


def _preflight_resolved(
    source: Path,
    branch: str,
    sha: str,
    base: str,
    base_sha: str,
    *,
    generated_paths: frozenset[str] | None = None,
    allocated_slugs: set[str] | None = None,
) -> tuple[dict, list[str]]:
    """Compute read-only preflight diagnostics and changed file list for a resolved commit."""
    mb, changed = _branch_changed_files(source, base_sha, sha)
    gen_set = (generated_paths if generated_paths is not None else _load_generated_manifest_paths(source, base_sha))
    derived_union = gen_set | TRAIN_OWNED_DERIVED
    rendered_all = sorted(p for p in changed if p in derived_union)

    new_paper_slugs: list[str] = []
    for p in changed:
        m = _PAPER_JSON_RE.match(p)
        if not m:
            continue
        slug = m.group(1)
        in_base = _git('cat-file', '-e', f'{base_sha}:{p}', cwd=source, check=False)
        if in_base.returncode != 0:
            new_paper_slugs.append(slug)

    warnings: list[dict] = []
    if new_paper_slugs:
        known_slugs = allocated_slugs if allocated_slugs is not None else _load_catalog_allocated_slugs(source, base_sha)
        unallocated = [s for s in new_paper_slugs if s not in known_slugs]
        if unallocated and any(p.endswith('.md') for p in changed):
            diff_out = _git('diff', '-U0', mb, sha, '--', '*.md', cwd=source, check=False).stdout
            cur_file = ''
            for line in diff_out.splitlines():
                if line.startswith('+++ b/'):
                    cur_file = line[6:]
                    continue
                if not line.startswith('+') or line.startswith('+++'):
                    continue
                if not _PAPER_LABEL_RE.search(line):
                    continue
                for slug in unallocated:
                    if f'papers/{slug}/' in line:
                        warnings.append({
                            'file': cur_file,
                            'slug': slug,
                            'line': line[1:].strip()[:160],
                        })

    board_orders: list[dict] = []
    for p in changed:
        if not _BOARD_ROW_RE.match(p):
            continue
        show_proc = _git('show', f'{sha}:{p}', cwd=source, check=False)
        if show_proc.returncode != 0:
            continue
        text = show_proc.stdout
        parts = text.split('---', 2)
        if len(parts) < 3 or parts[0] != '':
            continue
        fm = parts[1]
        om = _ORDER_LINE_RE.search(fm)
        if not om:
            continue
        im = _ITEM_LINE_RE.search(fm)
        board_orders.append({
            'path': p,
            'item': im.group(1) if im else Path(p).stem,
            'order': int(om.group(1)),
        })

    anti_drift = _preflight_anti_drift(source, sha, changed)

    report = {
        'branch': branch,
        'sha': sha[:12],
        'full_sha': sha,
        'base': base,
        'base_sha': base_sha[:12],
        'changed_count': len(changed),
        'rendered_files_count': len(rendered_all),
        'rendered_files_touched': rendered_all[:50],
        'new_paper_label_warnings': warnings,
        'anti_drift_violations': anti_drift,
        'board_orders': board_orders,
        'clean': (len(rendered_all) == 0 and len(warnings) == 0 and len(anti_drift) == 0),
    }
    return report, changed


def preflight_branch(branch: str, *, here: Path = ROOT, base: str = 'main') -> dict:
    """Run read-only preflight checks on `branch` relative to `base`."""
    source = main_checkout(here)
    sha = _git('rev-parse', '--verify', f'{branch}^{{commit}}', cwd=source).stdout.strip()
    base_sha = _git('rev-parse', '--verify', f'{base}^{{commit}}', cwd=source).stdout.strip()
    report, _ = _preflight_resolved(source, branch, sha, base, base_sha)
    return report


def _pending_batch_analysis(source: Path, main_sha: str, pending_tickets: list[dict]) -> dict:
    """Summarize file overlaps, board order collisions, and preflight warnings across pending tickets."""
    if not pending_tickets:
        return {
            'file_overlaps_count': 0,
            'file_overlaps': [],
            'order_collisions': [],
            'rendered_dirty_tickets': [],
            'paper_label_warnings': [],
            'anti_drift_dirty_tickets': [],
        }
    gen_paths = _load_generated_manifest_paths(source, main_sha)
    allocated_slugs = _load_catalog_allocated_slugs(source, main_sha)
    path_to_tickets: dict[str, list[str]] = {}
    order_to_tickets: dict[int, list[str]] = {}
    rendered_dirty: list[dict] = []
    paper_warnings: list[dict] = []
    anti_drift_dirty: list[dict] = []

    for ticket in pending_tickets:
        tid = str(ticket.get('id') or ticket.get('file') or ticket.get('branch') or '')
        row = ticket.get('row')
        ref = ticket.get('sha') or ticket.get('branch')
        if not ref:
            continue
        sha_proc = _git('rev-parse', '--verify', f'{ref}^{{commit}}', cwd=source, check=False)
        if sha_proc.returncode != 0:
            continue
        sha = sha_proc.stdout.strip()
        pf, changed = _preflight_resolved(
            source,
            str(ticket.get('branch') or ref),
            sha,
            'main',
            main_sha,
            generated_paths=gen_paths,
            allocated_slugs=allocated_slugs,
        )
        for p in changed:
            path_to_tickets.setdefault(p, []).append(tid)
        for bo in pf['board_orders']:
            order_to_tickets.setdefault(int(bo['order']), []).append(tid)
        if pf['rendered_files_count'] > 0:
            rendered_dirty.append({
                'id': tid,
                'row': row,
                'rendered_files_count': pf['rendered_files_count'],
                'rendered_files_touched': pf['rendered_files_touched'][:20],
            })
        if pf['new_paper_label_warnings']:
            paper_warnings.append({
                'id': tid,
                'row': row,
                'warnings': pf['new_paper_label_warnings'],
            })
        if pf.get('anti_drift_violations'):
            anti_drift_dirty.append({
                'id': tid,
                'row': row,
                'violations': pf['anti_drift_violations'],
            })

    overlaps_all = [
        {
            'path': p,
            'tickets': tids,
            'in_hotspot_generated': p in HOTSPOT_GENERATED,
        }
        for p, tids in sorted(path_to_tickets.items())
        if len(tids) >= 2
    ]
    order_collisions = [
        {'order': order_num, 'tickets': tids}
        for order_num, tids in sorted(order_to_tickets.items())
        if len(tids) >= 2
    ]
    return {
        'file_overlaps_count': len(overlaps_all),
        'file_overlaps': overlaps_all[:100],
        'order_collisions': order_collisions,
        'rendered_dirty_tickets': rendered_dirty,
        'paper_label_warnings': paper_warnings,
        'anti_drift_dirty_tickets': anti_drift_dirty,
    }


def peers(
    *,
    here: Path = ROOT,
    base: str = 'main',
    limit: int = 50,
    include_trains: bool = False,
) -> dict:
    """List active local branches ahead of `base` with top changed path prefixes (read-only)."""
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    base_sha = _git('rev-parse', '--verify', f'{base}^{{commit}}', cwd=source).stdout.strip()

    wt_by_branch: dict[str, str] = {}
    for entry in _worktree_entries(source):
        b = entry.get('branch', '')
        if b.startswith('refs/heads/') and entry.get('path'):
            wt_by_branch[b.removeprefix('refs/heads/')] = entry['path']

    pending_branches: set[str] = set()
    pending_shas: set[str] = set()
    for _, t in _read_tickets(qdirs['pending']):
        if t.get('branch'):
            pending_branches.add(str(t['branch']))
        if t.get('sha'):
            pending_shas.add(str(t['sha']))

    fmt = '%(refname:short)\t%(objectname)\t%(committerdate:iso8601-strict)'
    refs_out = _git(
        'for-each-ref',
        f'--no-merged={base_sha}',
        '--sort=-committerdate',
        f'--format={fmt}',
        'refs/heads/',
        cwd=source,
    ).stdout
    candidates: list[tuple[str, str, str]] = []
    for line in refs_out.splitlines():
        parts = line.split('\t', 2)
        if len(parts) < 3:
            continue
        bname, bsha, cdate = parts
        if bname == base:
            continue
        if not include_trains and bname.startswith('antigravity/hc-train-'):
            continue
        candidates.append((bname, bsha, cdate))

    total_unmerged = len(candidates)
    peer_rows: list[dict] = []
    cap = max(1, limit)
    for bname, bsha, cdate in candidates[:cap]:
        cnt_proc = _git('rev-list', '--count', f'{base_sha}..{bsha}', cwd=source, check=False)
        ahead = int(cnt_proc.stdout.strip()) if cnt_proc.returncode == 0 and cnt_proc.stdout.strip().isdigit() else 0
        _, changed = _branch_changed_files(source, base_sha, bsha)
        prefix_counts: dict[str, int] = {}
        for p in changed:
            segs = p.split('/', 2)
            pref = '/'.join(segs[:2]) if len(segs) >= 2 else segs[0]
            prefix_counts[pref] = prefix_counts.get(pref, 0) + 1
        top_paths = [
            k for k, _ in sorted(prefix_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:8]
        ]
        peer_rows.append({
            'branch': bname,
            'sha': bsha[:12],
            'committer_date': cdate,
            'ahead_of_base': ahead,
            'changed_count': len(changed),
            'top_paths': top_paths,
            'worktree': wt_by_branch.get(bname),
            'in_pending_queue': (bname in pending_branches or bsha in pending_shas),
        })

    return {
        'base': base,
        'base_sha': base_sha[:12],
        'total_unmerged': total_unmerged,
        'peers': peer_rows,
    }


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
    heavy_slots = _recommended_lean_slots(room)
    return {
        'main': str(source),
        'main_sha': main_sha[:12],
        'main_full_sha': main_sha,
        'hot_worktree': str(hot_path),
        'hot_worktree_exists': hot_path.is_dir(),
        'board_queue': _board_head_info(source),
        'hc1_active_trains': _active_hc1_trains(source, main_sha, exclude_worktree=hot_path),
        'headroom': room,
        'lean_slots_recommended': heavy_slots,
        'lean_light_slots_recommended': _recommended_lean_light_slots(room),
        'lean_threads_recommended': _recommended_lean_threads(heavy_slots),
        'lean_slots_policy': 'two_lane_heavy_dual_below_14gb_swap_else_solo_j4_plus_light_fastlane',
        'pending_count': len(pending),
        'pending': pending,
        'batch_analysis': _pending_batch_analysis(source, main_sha, pending),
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
    strict_clean: bool = False,
    owner_conversation_id: str | None = None,
) -> dict:
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    sha = _git('rev-parse', '--verify', f'{branch}^{{commit}}', cwd=source).stdout.strip()
    main_sha = _git('rev-parse', '--verify', 'main^{commit}', cwd=source).stdout.strip()
    pf, _ = _preflight_resolved(source, branch, sha, 'main', main_sha)
    if strict_clean and not pf['clean']:
        return {
            'enqueued': False,
            'status': 'preflight_failed',
            'preflight': pf,
        }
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
        'preflight': pf,
    }
    owner_info = resolve_conversation_owner(owner_conversation_id)
    if owner_info:
        ticket['root_conversation_id'] = owner_info['root_conversation_id']
        ticket['owner_conversation'] = owner_info
    target = qdirs['pending'] / f'{ticket_id}.json'
    _atomic_write_json(target, ticket)
    return {'enqueued': True, 'ticket_file': str(target), 'ticket': ticket, 'preflight': pf}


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


def _should_dispatch_batch(
    ready_count: int,
    first_seen: float | None,
    now: float,
    batch_size: int = 3,
    batch_wait: int = 120,
) -> bool:
    """True when enough ready items have accumulated or the batch wait window expired."""
    if ready_count <= 0:
        return False
    if ready_count >= max(1, batch_size):
        return True
    if first_seen is not None and (now - first_seen) >= max(0, batch_wait):
        return True
    return False


def _merge_hotspot_or_abort(hot: Path, ref: str) -> tuple[bool, list[str], list[str], str]:
    """Merge `ref` into `hot`, auto-resolving conflicts restricted to HOTSPOT_GENERATED."""
    mproc = _git('merge', '--no-ff', '--no-edit', ref, cwd=hot, check=False)
    if mproc.returncode == 0:
        return True, [], [], ''
    conflicts = [p for p in _git('diff', '--name-only', '--diff-filter=U', cwd=hot, check=False).stdout.splitlines() if p]
    if conflicts and set(conflicts).issubset(HOTSPOT_GENERATED):
        _git('checkout', '--ours', '--', *conflicts, cwd=hot)
        _git('add', '--', *conflicts, cwd=hot)
        _git('commit', '--no-edit', cwd=hot)
        return True, conflicts, [], ''
    _git('merge', '--abort', cwd=hot, check=False)
    return False, [], conflicts, mproc.stderr.strip()[:300]


def _save_failed_salvage(hot: Path, source: Path, prefix: str) -> str:
    head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
    ref = f'refs/salvage/merge-train/{prefix}'
    _git('update-ref', ref, head, cwd=source)
    return ref


def _collect_blamed_candidates(gate_res: dict, merged: list[dict]) -> list[dict]:
    """Map gate.py `--train` landings attribution entries back to candidate dicts."""
    failed_checks = list(gate_res.get('failed') or ())
    results = gate_res.get('results') or {}
    blamed_tokens: set[str] = set()
    for chk in failed_checks:
        entry = results.get(chk)
        if isinstance(entry, dict):
            for tok in entry.get('landings') or ():
                blamed_tokens.add(str(tok))
    if not blamed_tokens:
        return []
    out: list[dict] = []
    for c in merged:
        if c['sha'] in blamed_tokens or str(c['branch']) in blamed_tokens or c['sha'][:12] in blamed_tokens:
            out.append(c)
    return out


def _refresh_hot_indexes_and_render(
    hot: Path,
    main_sha: str,
    tid: str,
    step_names: list[str],
    auto_render: bool,
    needs_index_refresh: bool,
    needs_full_render: bool,
) -> tuple[bool, dict | None]:
    changed = _changed_files(hot, main_sha)
    if any(p.startswith('papers/') and p.endswith('/paper.json') for p in changed):
        cat_tool = hot / 'papers/render_catalog.py'
        if cat_tool.is_file():
            cproc = _run_cmd([*PY, str(cat_tool), '--write'], hot)
            if cproc.returncode != 0:
                return False, {'status': 'render_catalog_failed', 'stderr': cproc.stderr[-1500:]}
            _commit_if_dirty(hot, f'{tid}: update papers/CATALOG.json and papers/README.md')

    if needs_index_refresh or any(
        p.startswith(('sources/', '_process/research/', 'theories/becoming/chapters/'))
        for p in changed
    ):
        res_tool = hot / 'tools/research/research.py'
        if res_tool.is_file():
            iproc = _run_cmd([*PY, str(res_tool), 'render', '--indexes'], hot)
            if iproc.returncode != 0:
                return False, {
                    'status': 'render_indexes_failed',
                    'stderr': iproc.stderr[-1500:],
                    'stdout': iproc.stdout[-1500:],
                }
            _commit_if_dirty(hot, f'{tid}: refresh directory indexes')

    if auto_render and ('render' in step_names or needs_full_render):
        res_tool = hot / 'tools/research/research.py'
        if res_tool.is_file():
            rproc = _run_cmd([*PY, str(res_tool), 'render'], hot)
            if rproc.returncode != 0:
                return False, {
                    'status': 'render_failed',
                    'stderr': rproc.stderr[-1500:],
                    'stdout': rproc.stdout[-1500:],
                }
            _commit_if_dirty(hot, f'{tid}: render generated views')

    return True, None


def _build_and_verify_batch(
    batch: list[dict],
    *,
    hot: Path,
    source: Path,
    main_sha: str,
    tid: str,
    close_rows: tuple[str, ...],
    auto_render: bool,
    allow_lean: bool,
    allow_headroom_override: bool,
    reduce_only: bool,
) -> dict:
    """Reset `hot` to `main_sha`, merge `batch`, run ticket checks/renders, and invoke gate."""
    _git('merge', '--abort', cwd=hot, check=False)
    _git('switch', '--detach', main_sha, cwd=hot)
    _git('reset', '--hard', '-q', main_sha, cwd=hot)

    merged: list[dict] = []
    already_landed: list[dict] = []
    deferred_conflicts: list[dict] = []
    hotspot_conflicts_resolved: list[str] = []
    needs_index_refresh = False
    needs_full_render = False

    for c in batch:
        anc = subprocess.run(
            ['git', 'merge-base', '--is-ancestor', c['sha'], 'HEAD'],
            cwd=str(hot),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        if anc.returncode == 0:
            already_landed.append(c)
            continue

        ok, hot_res, conflicts, err = _merge_hotspot_or_abort(hot, c['sha'])
        if not ok:
            deferred_conflicts.append({
                'branch': c['branch'],
                'sha': c['sha'][:12],
                'row': c['row'],
                'conflict_files': conflicts[:30],
                'stderr': err,
                '_candidate': c,
            })
            continue
        if hot_res:
            hotspot_conflicts_resolved.extend(hot_res)
            needs_index_refresh = True
            if '_process/architecture/generated-manifest.json' in hot_res:
                needs_full_render = True
        merged.append(c)

    if not merged:
        return {
            'status': 'no_clean_merges',
            'merged': [],
            'already_landed': already_landed,
            'deferred_conflicts': deferred_conflicts,
            'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
        }

    verify_logs: list[dict] = []
    for c in merged:
        for cmd in c['verify_cmds']:
            vproc = _run_cmd(cmd, hot)
            verify_logs.append({'branch': c['branch'], 'cmd': cmd, 'exit': vproc.returncode})
            if vproc.returncode != 0:
                return {
                    'status': 'ticket_verify_failed',
                    'culprit': c,
                    'failed_cmd': cmd,
                    'stdout_tail': vproc.stdout[-1500:],
                    'stderr_tail': vproc.stderr[-1500:],
                    'merged': merged,
                    'already_landed': already_landed,
                    'deferred_conflicts': deferred_conflicts,
                    'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
                    'verify_logs': verify_logs,
                }

    rows_to_close: list[tuple[str, str]] = []
    seen_close: set[str] = set()
    for c in merged:
        row_id = c['row']
        if c['close_row'] and row_id and row_id not in seen_close:
            seen_close.add(row_id)
            rows_to_close.append((row_id, c['sha'][:10]))
    for row_id in close_rows:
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

    landed_waiting_cards: list[str] = []
    if not reduce_only:
        for c in merged:
            wrel = c.get('waiting_card_rel')
            if wrel and _mark_waiting_card_landed(hot, wrel):
                landed_waiting_cards.append(wrel)
        if landed_waiting_cards:
            _commit_if_dirty(hot, f'{tid}: mark waiting queue card(s) landed')

    train_refs = [c['sha'] for c in merged]
    plan = _gate_plan(hot, main_sha, train_refs)
    step_names = [s.get('step') for s in plan.get('before_the_gate', [])]
    effective_allow_lean = allow_lean or all(c['allow_lean'] for c in merged)
    if 'core run' in step_names and not effective_allow_lean:
        return {
            'status': 'requires_lean',
            'before_the_gate': step_names,
            'merged': merged,
            'already_landed': already_landed,
            'deferred_conflicts': deferred_conflicts,
            'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
            'verify_logs': verify_logs,
            'landed_waiting_cards': landed_waiting_cards,
        }

    ok_render, render_err = _refresh_hot_indexes_and_render(
        hot, main_sha, tid, step_names, auto_render, needs_index_refresh, needs_full_render,
    )
    if not ok_render:
        return {
            **(render_err or {'status': 'render_failed'}),
            'merged': merged,
            'already_landed': already_landed,
            'deferred_conflicts': deferred_conflicts,
            'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
            'verify_logs': verify_logs,
            'landed_waiting_cards': landed_waiting_cards,
        }

    gate_code, gate_res = _gate_run(hot, main_sha, train_refs, allow_headroom_override)
    if gate_code != 0:
        return {
            'status': 'gate_failed',
            'failed': gate_res.get('failed'),
            'gate': gate_res,
            'merged': merged,
            'already_landed': already_landed,
            'deferred_conflicts': deferred_conflicts,
            'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
            'verify_logs': verify_logs,
            'landed_waiting_cards': landed_waiting_cards,
        }

    return {
        'status': 'ok',
        'merged': merged,
        'already_landed': already_landed,
        'deferred_conflicts': deferred_conflicts,
        'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
        'verify_logs': verify_logs,
        'landed_waiting_cards': landed_waiting_cards,
        'gate': gate_res,
        'train_refs': train_refs,
        'tip_sha': _git('rev-parse', 'HEAD', cwd=hot).stdout.strip(),
    }


def _reduce_clean_batch(
    initial_batch: list[dict],
    *,
    hot: Path,
    source: Path,
    qdirs: dict[str, Path],
    main_sha: str,
    tid: str,
    close_rows: tuple[str, ...],
    auto_render: bool,
    allow_lean: bool,
    allow_headroom_override: bool,
    drop_on_red: bool,
    reduce_only: bool,
) -> tuple[dict | None, list[dict], list[dict], list[dict], list[dict]]:
    """Find the maximal passing subset via single-blame eviction + binary bisection."""
    all_already_landed: dict[str, dict] = {}
    all_conflicts: dict[str, dict] = {}
    deferred_gate_failures: list[dict] = []
    round_counter = [0]

    def defer_gate(c: dict, reason: str, failed_checks: list[str], salvage_ref: str) -> None:
        info = {
            'branch': c['branch'],
            'sha': c['sha'][:12],
            'row': c['row'],
            'reason': reason,
            'failed_checks': list(failed_checks or ()),
            'salvage_ref': salvage_ref,
        }
        deferred_gate_failures.append(info)
        if not reduce_only and c.get('ticket_path') is not None and c['ticket_path'].exists():
            _move_ticket(c['ticket_path'], qdirs['deferred'], {
                'deferred_by': tid,
                'deferred_utc': _utc_stamp(),
                'reason': reason,
                'failed_checks': list(failed_checks or ()),
                'salvage_ref': salvage_ref,
            })

    def record_side_outcomes(res: dict) -> None:
        for c in res.get('already_landed') or ():
            all_already_landed[c['sha']] = c
        for d in res.get('deferred_conflicts') or ():
            c = d.get('_candidate')
            key = c['sha'] if c else d['sha']
            all_conflicts[key] = {k: v for k, v in d.items() if k != '_candidate'}

    def reduce_slice(slice_batch: list[dict]) -> tuple[dict | None, dict | None]:
        if not slice_batch:
            return None, None
        res = _build_and_verify_batch(
            slice_batch,
            hot=hot,
            source=source,
            main_sha=main_sha,
            tid=tid,
            close_rows=close_rows,
            auto_render=auto_render,
            allow_lean=allow_lean,
            allow_headroom_override=allow_headroom_override,
            reduce_only=reduce_only,
        )
        record_side_outcomes(res)
        st = res['status']
        if st == 'ok':
            return res, None
        if st == 'no_clean_merges':
            return None, res
        if st == 'ticket_verify_failed':
            culprit = res['culprit']
            if not drop_on_red or len(res['merged']) <= 1:
                return None, res
            salv = _save_failed_salvage(hot, source, f'failed-{tid}-r{round_counter[0]}')
            round_counter[0] += 1
            defer_gate(culprit, 'ticket_verify_failed', [res['failed_cmd']], salv)
            rem = [c for c in res['merged'] if c['sha'] != culprit['sha']]
            return reduce_slice(rem)
        if st != 'gate_failed':
            return None, res

        salv = _save_failed_salvage(hot, source, f'failed-{tid}-r{round_counter[0]}')
        round_counter[0] += 1
        merged_here = res['merged']
        failed_checks = list(res.get('failed') or ())

        if not drop_on_red:
            res['salvage_ref'] = salv
            return None, res

        if len(merged_here) == 1:
            defer_gate(merged_here[0], 'gate_failed', failed_checks, salv)
            return None, {**res, 'salvage_ref': salv}

        blamed = _collect_blamed_candidates(res['gate'], merged_here)
        if len(blamed) == 1:
            defer_gate(blamed[0], 'gate_blame', failed_checks, salv)
            rem = [c for c in merged_here if c['sha'] != blamed[0]['sha']]
            return reduce_slice(rem)

        mid = len(merged_here) // 2
        left_res, left_err = reduce_slice(merged_here[:mid])
        right_res, right_err = reduce_slice(merged_here[mid:])

        if left_res and right_res:
            combined_batch = left_res['merged'] + right_res['merged']
            comb = _build_and_verify_batch(
                combined_batch,
                hot=hot,
                source=source,
                main_sha=main_sha,
                tid=tid,
                close_rows=close_rows,
                auto_render=auto_render,
                allow_lean=allow_lean,
                allow_headroom_override=allow_headroom_override,
                reduce_only=reduce_only,
            )
            record_side_outcomes(comb)
            if comb['status'] == 'ok':
                return comb, None
            salv_comb = _save_failed_salvage(hot, source, f'failed-{tid}-r{round_counter[0]}')
            round_counter[0] += 1
            # Keep the larger clean half on pairwise interaction failure
            keep_left = len(left_res['merged']) >= len(right_res['merged'])
            winner_batch = left_res['merged'] if keep_left else right_res['merged']
            loser_batch = right_res['merged'] if keep_left else left_res['merged']
            for lc in loser_batch:
                defer_gate(lc, 'batch_interaction_failure', list(comb.get('failed') or ()), salv_comb)
            rebuilt = _build_and_verify_batch(
                winner_batch,
                hot=hot,
                source=source,
                main_sha=main_sha,
                tid=tid,
                close_rows=close_rows,
                auto_render=auto_render,
                allow_lean=allow_lean,
                allow_headroom_override=allow_headroom_override,
                reduce_only=reduce_only,
            )
            return (rebuilt, None) if rebuilt['status'] == 'ok' else (None, rebuilt)

        winner = left_res or right_res
        if winner is not None:
            cur_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
            if cur_head != winner.get('tip_sha'):
                winner = _build_and_verify_batch(
                    winner['merged'],
                    hot=hot,
                    source=source,
                    main_sha=main_sha,
                    tid=tid,
                    close_rows=close_rows,
                    auto_render=auto_render,
                    allow_lean=allow_lean,
                    allow_headroom_override=allow_headroom_override,
                    reduce_only=reduce_only,
                )
                return (winner, None) if winner['status'] == 'ok' else (None, winner)
            return winner, None

        return None, (right_err or left_err)

    winner, last_err = reduce_slice(initial_batch)
    already_list = list(all_already_landed.values())
    conflict_list = list(all_conflicts.values())
    if not reduce_only:
        for c in already_list:
            if c.get('ticket_path') is not None and c['ticket_path'].exists():
                _move_ticket(c['ticket_path'], qdirs['landed'], {
                    'train_id': tid,
                    'landed_utc': _utc_stamp(),
                    'note': 'already_ancestor_of_main',
                })
        for c_sha, info in all_conflicts.items():
            # Move conflicting dropbox ticket once
            for orig in initial_batch:
                if orig['sha'] == c_sha and orig.get('ticket_path') is not None and orig['ticket_path'].exists():
                    _move_ticket(orig['ticket_path'], qdirs['deferred'], {
                        'deferred_by': tid,
                        'deferred_utc': _utc_stamp(),
                        'conflict_files': info.get('conflict_files', [])[:30],
                    })
                    break
    return winner, already_list, conflict_list, deferred_gate_failures, ([last_err] if last_err else [])


def run_train(
    branches: list[str] | None = None,
    *,
    here: Path = ROOT,
    from_queue: bool = False,
    include_board_waiting: bool = False,
    train_id: str | None = None,
    worktree_path: str = DEFAULT_HOT_WORKTREE_REL,
    close_rows: list[str] | None = None,
    auto_render: bool = False,
    allow_lean: bool = False,
    allow_headroom_override: bool = False,
    drop_on_red: bool = True,
    respect_board_head: bool = True,
    ignore_hc1_active: bool = False,
    reduce_only: bool = False,
    output_branch: str | None = None,
    max_retries: int = 3,
    dry_run: bool = False,
) -> tuple[int, dict]:
    t0 = time.monotonic()
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    stamp = _utc_stamp()
    tid = train_id or f'AUTO-TRAIN-{stamp}'

    board_info = _board_head_info(source)
    if respect_board_head and not reduce_only and not dry_run and board_info.get('present') and not board_info.get('open', True):
        return 2, {
            'train_id': tid,
            'status': 'board_head_held',
            'heads': board_info.get('heads', []),
            'elapsed_seconds': round(time.monotonic() - t0, 2),
        }

    hot = Path(worktree_path)
    if not hot.is_absolute():
        hot = (source / hot).resolve()
    if not reduce_only and not dry_run and not ignore_hc1_active:
        main_now = _git('rev-parse', 'main', cwd=source).stdout.strip()
        active_hc1 = _active_hc1_trains(source, main_now, exclude_worktree=hot)
        if active_hc1:
            return 2, {
                'train_id': tid,
                'status': 'hc1_active',
                'active_trains': active_hc1,
                'elapsed_seconds': round(time.monotonic() - t0, 2),
            }

    candidates: list[dict] = []
    unparsed_waiting_cards: list[dict] = []
    if from_queue:
        for p, t in _read_tickets(qdirs['pending']):
            candidates.append({
                'ticket_path': p,
                'waiting_card_rel': None,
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
            'waiting_card_rel': None,
            'branch': b,
            'sha': None,
            'row': None,
            'close_row': False,
            'verify_cmds': [],
            'allow_lean': allow_lean,
            'title': b,
        })
    if include_board_waiting:
        for w in board_info.get('waiting') or ():
            if w.get('parseable') and w.get('resolved_sha'):
                candidates.append({
                    'ticket_path': None,
                    'waiting_card_rel': w.get('file'),
                    'branch': w.get('resolved_branch') or w.get('item') or w.get('resolved_sha'),
                    'sha': w['resolved_sha'],
                    'row': w.get('item'),
                    'close_row': False,
                    'verify_cmds': [],
                    'allow_lean': allow_lean,
                    'title': w.get('summary') or w.get('item'),
                })
            else:
                unparsed_waiting_cards.append({
                    'file': w.get('file'),
                    'item': w.get('item'),
                    'summary': w.get('summary'),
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
        return 0, {
            'train_id': tid,
            'status': 'empty_queue',
            'unparsed_waiting_cards': unparsed_waiting_cards,
            'elapsed_seconds': round(time.monotonic() - t0, 2),
        }

    if dry_run:
        return 0, {
            'train_id': tid,
            'status': 'dry_run',
            'main_sha': _git('rev-parse', 'main', cwd=source).stdout.strip()[:12],
            'board_head_open': board_info.get('open', True),
            'candidates': [
                {
                    'branch': c['branch'],
                    'sha': c['sha'][:12],
                    'row': c['row'],
                    'source': 'waiting_card' if c.get('waiting_card_rel') else ('dropbox' if c.get('ticket_path') else 'cli'),
                }
                for c in resolved
            ],
            'unparsed_waiting_cards': unparsed_waiting_cards,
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

        winner, already_landed, deferred_conflicts, deferred_gate_failures, err_list = _reduce_clean_batch(
            resolved,
            hot=hot,
            source=source,
            qdirs=qdirs,
            main_sha=main_sha,
            tid=tid,
            close_rows=tuple(close_rows or ()),
            auto_render=auto_render,
            allow_lean=allow_lean,
            allow_headroom_override=allow_headroom_override,
            drop_on_red=drop_on_red,
            reduce_only=reduce_only,
        )

        if winner is None:
            err = err_list[-1] if err_list else {'status': 'no_clean_merges'}
            st = err.get('status', 'no_clean_merges')
            if st == 'no_clean_merges' and not deferred_conflicts and not deferred_gate_failures:
                return 0, {
                    'train_id': tid,
                    'status': 'no_clean_merges',
                    'worktree': str(hot),
                    'worktree_mode': wt_mode,
                    'already_landed': [c['branch'] for c in already_landed],
                    'deferred_conflicts': deferred_conflicts,
                    'deferred_gate_failures': deferred_gate_failures,
                    'unparsed_waiting_cards': unparsed_waiting_cards,
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            if st == 'requires_lean':
                return 2, {
                    'train_id': tid,
                    'status': 'requires_lean',
                    'worktree': str(hot),
                    'before_the_gate': err.get('before_the_gate', []),
                    'merged': [c['branch'] for c in (err.get('merged') or ())],
                    'deferred_conflicts': deferred_conflicts,
                    'deferred_gate_failures': deferred_gate_failures,
                    'unparsed_waiting_cards': unparsed_waiting_cards,
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            if st == 'ticket_verify_failed':
                salvage = _save_failed_salvage(hot, source, f'failed-{tid}')
                return 1, {
                    'train_id': tid,
                    'status': 'ticket_verify_failed',
                    'salvage_ref': salvage,
                    'failed_cmd': err.get('failed_cmd'),
                    'branch': err.get('culprit', {}).get('branch'),
                    'stdout_tail': err.get('stdout_tail', ''),
                    'stderr_tail': err.get('stderr_tail', ''),
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            if st in ('render_catalog_failed', 'render_indexes_failed', 'render_failed'):
                return 1, {
                    'train_id': tid,
                    'status': st,
                    'stderr': err.get('stderr', ''),
                    'stdout': err.get('stdout', ''),
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            if st == 'gate_failed':
                salvage = err.get('salvage_ref') or _save_failed_salvage(hot, source, f'failed-{tid}')
                return 1, {
                    'train_id': tid,
                    'status': 'gate_failed',
                    'salvage_ref': salvage,
                    'failed': err.get('failed'),
                    'gate': err.get('gate'),
                    'deferred_conflicts': deferred_conflicts,
                    'deferred_gate_failures': deferred_gate_failures,
                    'unparsed_waiting_cards': unparsed_waiting_cards,
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            return 1, {
                'train_id': tid,
                'status': st,
                'worktree': str(hot),
                'worktree_mode': wt_mode,
                'already_landed': [c['branch'] for c in already_landed],
                'deferred_conflicts': deferred_conflicts,
                'deferred_gate_failures': deferred_gate_failures,
                'unparsed_waiting_cards': unparsed_waiting_cards,
                'elapsed_seconds': round(time.monotonic() - t0, 2),
            }

        merged = winner['merged']
        hotspot_conflicts_resolved = list(winner.get('hotspot_conflicts_resolved') or ())
        verify_logs = list(winner.get('verify_logs') or ())
        gate_res = winner.get('gate') or {}
        train_refs = list(winner.get('train_refs') or [c['sha'] for c in merged])
        landed_waiting_cards = list(winner.get('landed_waiting_cards') or ())

        if reduce_only:
            reduce_head = _git('rev-parse', 'HEAD', cwd=hot).stdout.strip()
            salvage = f'refs/salvage/merge-train/reduce-{tid}'
            _git('update-ref', salvage, reduce_head, cwd=source)
            if output_branch:
                _git('branch', '-f', output_branch, reduce_head, cwd=source)
            return 0, {
                'train_id': tid,
                'status': 'reduced',
                'main_before': main_sha[:12],
                'reduce_head': reduce_head[:12],
                'reduce_full_sha': reduce_head,
                'output_branch': output_branch,
                'salvage_ref': salvage,
                'worktree': str(hot),
                'worktree_mode': wt_mode,
                'merged': [{'branch': c['branch'], 'sha': c['sha'][:12], 'row': c['row']} for c in merged],
                'already_landed': [c['branch'] for c in already_landed],
                'deferred_conflicts': deferred_conflicts,
                'deferred_gate_failures': deferred_gate_failures,
                'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
                'unparsed_waiting_cards': unparsed_waiting_cards,
                'verify_logs': verify_logs,
                'gate_summary': {
                    'failed': gate_res.get('failed', []),
                    'checks': {k: v.get('status') for k, v in (gate_res.get('results') or {}).items() if isinstance(v, dict)},
                },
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
                        if c.get('ticket_path') is not None:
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
                        'deferred_gate_failures': deferred_gate_failures,
                        'hotspot_conflicts_resolved': sorted(set(hotspot_conflicts_resolved)),
                        'landed_waiting_cards': landed_waiting_cards,
                        'unparsed_waiting_cards': unparsed_waiting_cards,
                        'verify_logs': verify_logs,
                        'salvage_ref': salvage,
                        'gate_summary': {
                            'failed': gate_res.get('failed', []),
                            'checks': {k: v.get('status') for k, v in (gate_res.get('results') or {}).items() if isinstance(v, dict)},
                        },
                        'elapsed_seconds': round(time.monotonic() - t0, 2),
                    }
                recheck_main = _git('rev-parse', 'main', cwd=source).stdout.strip()
                if recheck_main == expected_main:
                    raise RuntimeError(f'git merge --ff-only on main failed: {ff.stderr.strip() or ff.stdout.strip()}')
                current_main = recheck_main

            if attempt >= max_retries:
                salvage = _save_failed_salvage(hot, source, f'max-retries-{tid}')
                return 1, {
                    'train_id': tid,
                    'status': 'max_retries_exceeded',
                    'salvage_ref': salvage,
                    'retries_used': retries_used,
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }

            retries_used += 1
            sync_ok, sync_hot, _, _ = _merge_hotspot_or_abort(hot, current_main)
            if not sync_ok:
                salvage = _save_failed_salvage(hot, source, f'sync-conflict-{tid}')
                return 1, {
                    'train_id': tid,
                    'status': 'main_sync_conflict',
                    'salvage_ref': salvage,
                    'main_head': current_main[:12],
                    'elapsed_seconds': round(time.monotonic() - t0, 2),
                }
            if sync_hot:
                hotspot_conflicts_resolved.extend(sync_hot)
            expected_main = current_main
            res_tool = hot / 'tools/research/research.py'
            if res_tool.is_file():
                idx_chk = _run_cmd([*PY, str(res_tool), 'check', '--indexes'], hot)
                if idx_chk.returncode != 0 or sync_hot:
                    _run_cmd([*PY, str(res_tool), 'render', '--indexes'], hot)
                    _commit_if_dirty(hot, f'{tid}: refresh directory indexes after main sync ({current_main[:10]})')
            gate_code, gate_res = _gate_run(hot, expected_main, train_refs, allow_headroom_override)
            if gate_code != 0:
                salvage = _save_failed_salvage(hot, source, f'failed-{tid}')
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
    batch_size: int = 3,
    batch_wait: int = 120,
    include_board_waiting: bool = False,
    drop_on_red: bool = True,
    auto_render: bool = True,
    allow_headroom_override: bool = False,
    ignore_hc1_active: bool = False,
) -> int:
    trains_done = 0
    first_seen: float | None = None
    source = main_checkout(here)
    common = git_common_dir(source)
    qdirs = queue_dirs(common)
    while True:
        ready_count = len(_read_tickets(qdirs['pending']))
        binfo = _board_head_info(source)
        if include_board_waiting and binfo.get('present'):
            ready_count += sum(1 for w in (binfo.get('waiting') or ()) if w.get('parseable'))
        head_open = (not binfo.get('present')) or binfo.get('open', True)

        now = time.monotonic()
        if ready_count > 0 and first_seen is None:
            first_seen = now
        elif ready_count == 0:
            first_seen = None

        if head_open and _should_dispatch_batch(ready_count, first_seen, now, batch_size=batch_size, batch_wait=batch_wait):
            code, res = run_train(
                here=source,
                from_queue=True,
                include_board_waiting=include_board_waiting,
                drop_on_red=drop_on_red,
                auto_render=auto_render,
                allow_headroom_override=allow_headroom_override,
                ignore_hc1_active=ignore_hc1_active,
            )
            print(json.dumps(res, ensure_ascii=False), flush=True)
            first_seen = None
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

    pf = sub.add_parser('preflight', help='read-only check for generated views, new-paper labels, and board order')
    pf.add_argument('--branch', required=True, help='branch, tag, or commit SHA to check')
    pf.add_argument('--base', default='main', help='base ref to compare against (default: main)')
    pf.add_argument('--strict-clean', action='store_true', help='exit 2 when preflight reports warnings or derived edits')

    pr = sub.add_parser('peers', help='list active unmerged local branches and their top changed paths (read-only)')
    pr.add_argument('--base', default='main', help='base ref to compare against (default: main)')
    pr.add_argument('--limit', type=int, default=50, help='max unmerged peers to inspect')
    pr.add_argument('--include-trains', action='store_true', help='include antigravity/hc-train-* branches')

    ro = sub.add_parser('resolve-owner', help='resolve a conversation ID (or $ANTIGRAVITY_CONVERSATION_ID) to its top-level rootConversationId and clickable link')
    ro.add_argument('--conversation-id', help='conversation ID to resolve (defaults to $ANTIGRAVITY_CONVERSATION_ID)')

    eq = sub.add_parser('enqueue', help='queue a ready branch into <git-common-dir>/train-queue/pending/ (no main commit)')
    eq.add_argument('--branch', required=True, help='branch, tag, or commit SHA to enqueue')
    eq.add_argument('--row', help='optional board row ID (e.g. BO4)')
    eq.add_argument('--close-row', action='store_true', help='git mv rows/<ID>.md -> closed/<ID>.md during train')
    eq.add_argument('--title', help='short human description')
    eq.add_argument('--verify-cmd', action='append', default=[], help='optional command to run inside combined hot worktree')
    eq.add_argument('--allow-lean', action='store_true', help='permit Lean core-run trains')
    eq.add_argument('--strict-clean', action='store_true', help='refuse enqueue (exit 2) if preflight reports warnings or derived edits')
    eq.add_argument('--owner-conversation-id', help='explicit conversation ID to resolve to rootConversationId (defaults to $ANTIGRAVITY_CONVERSATION_ID)')

    rn = sub.add_parser('run', help='merge, verify, and atomically fast-forward main')
    rn.add_argument('--branch', action='append', default=[], help='explicit branch/SHA to merge (repeatable)')
    rn.add_argument('--from-queue', action='store_true', help='drain pending tickets from train-queue/pending/')
    rn.add_argument('--include-board-waiting', action='store_true', help='also ingest parseable board queue waiting cards')
    rn.add_argument('--train-id', help='optional train identifier')
    rn.add_argument('--worktree', default=DEFAULT_HOT_WORKTREE_REL, help='hot worktree path')
    rn.add_argument('--close-row', action='append', default=[], help='board row ID to git mv into closed/ (repeatable)')
    rn.add_argument('--auto-render', action='store_true', help='run research.py render when gate plan requires it')
    rn.add_argument('--allow-lean', action='store_true', help='allow trains whose gate plan includes core run')
    rn.add_argument('--allow-headroom-override', action='store_true', help='pass GATE_HEADROOM=off to gate.py run')
    rn.add_argument('--no-drop-on-red', action='store_true', help='disable automatic Drop-on-Red / Bisect isolation')
    rn.add_argument('--ignore-board-head', action='store_true', help='run even when a queue card has state: head')
    rn.add_argument('--ignore-hc1-active', action='store_true', help='run even when an active hc-train-* worktree is detected')
    rn.add_argument('--reduce-only', action='store_true', help='pre-converge verified batch into salvage/output branch without updating main')
    rn.add_argument('--output-branch', help='local branch to point at --reduce-only verified head')
    rn.add_argument('--max-retries', type=int, default=3, help='max auto-retries if main moves during validation')
    rn.add_argument('--dry-run', action='store_true', help='inspect planned batch without mutating repo')

    wt = sub.add_parser('watch', help='poll train-queue/pending/ and auto-land ready batches')
    wt.add_argument('--interval', type=int, default=30)
    wt.add_argument('--max-trains', type=int, default=0)
    wt.add_argument('--batch-size', type=int, default=3, help='dispatch micro-batch as soon as N ready branches accumulate')
    wt.add_argument('--batch-wait', type=int, default=120, help='max wait seconds before dispatching partial micro-batch')
    wt.add_argument('--include-board-waiting', action='store_true', help='also ingest parseable board queue waiting cards')
    wt.add_argument('--no-drop-on-red', action='store_true', help='disable automatic Drop-on-Red / Bisect isolation')
    wt.add_argument('--no-auto-render', action='store_true')
    wt.add_argument('--allow-headroom-override', action='store_true')
    wt.add_argument('--ignore-hc1-active', action='store_true')

    args = ap.parse_args(argv)
    try:
        if args.command == 'status':
            print(json.dumps(status(worktree_rel=args.worktree), ensure_ascii=False, indent=2))
            return 0
        if args.command == 'preflight':
            res = preflight_branch(args.branch, base=args.base)
            print(json.dumps(res, ensure_ascii=False, indent=2))
            return 2 if (args.strict_clean and not res['clean']) else 0
        if args.command == 'peers':
            print(json.dumps(peers(base=args.base, limit=args.limit, include_trains=args.include_trains), ensure_ascii=False, indent=2))
            return 0
        if args.command == 'resolve-owner':
            print(json.dumps(resolve_conversation_owner(args.conversation_id), ensure_ascii=False, indent=2))
            return 0
        if args.command == 'enqueue':
            res = enqueue(
                args.branch,
                row=args.row,
                close_row=args.close_row,
                title=args.title,
                verify_cmds=args.verify_cmd,
                allow_lean=args.allow_lean,
                strict_clean=args.strict_clean,
                owner_conversation_id=args.owner_conversation_id,
            )
            print(json.dumps(res, ensure_ascii=False, indent=2))
            return 0 if res.get('enqueued', True) else 2
        if args.command == 'run':
            code, res = run_train(
                args.branch,
                from_queue=args.from_queue,
                include_board_waiting=args.include_board_waiting,
                train_id=args.train_id,
                worktree_path=args.worktree,
                close_rows=args.close_row,
                auto_render=args.auto_render,
                allow_lean=args.allow_lean,
                allow_headroom_override=args.allow_headroom_override,
                drop_on_red=not args.no_drop_on_red,
                respect_board_head=not args.ignore_board_head,
                ignore_hc1_active=args.ignore_hc1_active,
                reduce_only=args.reduce_only,
                output_branch=args.output_branch,
                max_retries=args.max_retries,
                dry_run=args.dry_run,
            )
            print(json.dumps(res, ensure_ascii=False, indent=2))
            return code
        return watch(
            interval=args.interval,
            max_trains=args.max_trains,
            batch_size=args.batch_size,
            batch_wait=args.batch_wait,
            include_board_waiting=args.include_board_waiting,
            drop_on_red=not args.no_drop_on_red,
            auto_render=not args.no_auto_render,
            allow_headroom_override=args.allow_headroom_override,
            ignore_hc1_active=args.ignore_hc1_active,
        )
    except Exception as exc:
        print(json.dumps({'status': 'error', 'error': str(exc)}, ensure_ascii=False, indent=2))
        return 1


if __name__ == '__main__':
    sys.exit(main())
