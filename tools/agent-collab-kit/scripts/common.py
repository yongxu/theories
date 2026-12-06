#!/usr/bin/env python3
"""Shared stdlib-only primitives for agent-collab-kit (`-B -O -W error` safe).

Provides lossless git helpers, config loading, path-aware globs, salvage refs,
hardware headroom probing (disk + swap), kernel-released slot locks, and
atomic JSON/text writes. Zero third-party or host-repo imports.
"""
from __future__ import annotations

from contextlib import contextmanager
import copy
import datetime as _dt
import errno
import fcntl
from functools import lru_cache
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Iterator

sys.dont_write_bytecode = True

DEFAULT_CONFIG: dict[str, Any] = {
    'version': 1,
    'main_branch': 'main',
    'train_worktree': '.claude/worktrees/collab-train-auto',
    'headroom': {
        'min_free_disk_gb': 10.0,
        'max_swap_gb': 24.0,
        'wait_seconds': 600.0,
        'heavy_slots': 1,
        'check_slots': 4,
    },
    'worktree_env': {
        'enabled': False,
        'env_file': '.env.worktree',
        'base_port': 3100,
        'port_stride': 10,
        'port_vars': ['PORT'],
        'schema_var': 'WORKTREE_SCHEMA',
    },
    'clone_cache_dirs': [],
    'hotspots': {
        'lockfile_refresh': [],
        'regenerate': [],
    },
    'gate': {
        'unmatched_triggers_all': True,
        'default_jobs': 4,
    },
    'checks': [],
}


def utc_stamp() -> str:
    return _dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')


def git(*args: str, cwd: Path, check: bool = True, env: dict[str, str] | None = None) -> str:
    proc = subprocess.run(
        ['git', *args],
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if check and proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip() or f'exit {proc.returncode}'
        raise RuntimeError(f'git {" ".join(args)}: {detail}')
    return proc.stdout


def repo_root(here: Path | None = None) -> Path:
    cwd = (here or Path.cwd()).resolve()
    out = git('rev-parse', '--show-toplevel', cwd=cwd).strip()
    return Path(out).resolve()


def git_common_dir(here: Path | None = None) -> Path:
    cwd = (here or Path.cwd()).resolve()
    out = git('rev-parse', '--git-common-dir', cwd=cwd).strip()
    p = Path(out)
    return p.resolve() if p.is_absolute() else (cwd / p).resolve()


def main_checkout(here: Path | None = None) -> Path:
    cwd = (here or Path.cwd()).resolve()
    lines = git('worktree', 'list', '--porcelain', cwd=cwd).splitlines()
    for line in lines:
        if line.startswith('worktree '):
            return Path(line[len('worktree '):]).resolve()
    raise RuntimeError(f'no git worktree listed for {cwd}')


def _deep_merge(base: dict[str, Any], override: dict[str, Any]) -> dict[str, Any]:
    out = copy.deepcopy(base)
    for k, v in override.items():
        if isinstance(v, dict) and isinstance(out.get(k), dict):
            out[k] = _deep_merge(out[k], v)
        else:
            out[k] = copy.deepcopy(v)
    return out


def find_config_path(root: Path, explicit: Path | None = None) -> Path | None:
    if explicit is not None:
        p = explicit if explicit.is_absolute() else (root / explicit)
        if not p.is_file():
            raise FileNotFoundError(f'config not found: {p}')
        return p.resolve()
    for rel in ('.collab/collab.json', 'collab.json', '.collab.json'):
        candidate = root / rel
        if candidate.is_file():
            return candidate.resolve()
    return None


def load_config(root: Path, config_path: Path | None = None) -> dict[str, Any]:
    root = root.resolve()
    found = find_config_path(root, config_path)
    if found is None:
        cfg = copy.deepcopy(DEFAULT_CONFIG)
        cfg['_config_path'] = None
        return cfg
    raw = json.loads(found.read_text(encoding='utf-8'))
    if not isinstance(raw, dict):
        raise ValueError(f'config must be a JSON object: {found}')
    cfg = _deep_merge(DEFAULT_CONFIG, raw)
    cfg['_config_path'] = str(found)
    return cfg


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix='.tmp-', suffix=path.suffix or '.tmp', dir=str(path.parent))
    try:
        with os.fdopen(fd, 'w', encoding='utf-8') as fh:
            fh.write(text)
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def atomic_write_json(path: Path, payload: Any) -> None:
    text = json.dumps(payload, ensure_ascii=False, indent=2) + '\n'
    atomic_write_text(path, text)


@lru_cache(maxsize=512)
def compile_glob(pattern: str) -> re.Pattern[str]:
    pat = pattern.strip().lstrip('./')
    i, n = 0, len(pat)
    parts: list[str] = ['^']
    while i < n:
        if pat.startswith('**/', i):
            parts.append('(?:.+/)?')
            i += 3
        elif pat.startswith('**', i):
            parts.append('.*')
            i += 2
        else:
            c = pat[i]
            if c == '*':
                parts.append('[^/]*')
                i += 1
            elif c == '?':
                parts.append('[^/]')
                i += 1
            elif c == '[':
                j = i + 1
                if j < n and pat[j] in ('!', '^'):
                    j += 1
                if j < n and pat[j] == ']':
                    j += 1
                while j < n and pat[j] != ']':
                    j += 1
                if j >= n:
                    parts.append(r'\[')
                    i += 1
                else:
                    body = pat[i + 1:j]
                    if body.startswith('!'):
                        body = '^' + body[1:]
                    parts.append(f'[{body}]')
                    i = j + 1
            else:
                parts.append(re.escape(c))
                i += 1
    parts.append('$')
    return re.compile(''.join(parts))


def glob_match(rel_path: str, pattern: str) -> bool:
    norm = rel_path.strip().lstrip('./')
    if not pattern:
        return False
    return compile_glob(pattern).match(norm) is not None


def sanitize_ref_part(name: str, max_len: int = 80) -> str:
    cleaned = re.sub(r'[^A-Za-z0-9._-]+', '-', name).strip('.-')
    return (cleaned or 'ref')[:max_len]


def write_salvage_ref(cwd: Path, label: str, rev: str = 'HEAD') -> str:
    sha = git('rev-parse', '--verify', f'{rev}^{{commit}}', cwd=cwd).strip()
    safe = sanitize_ref_part(label)
    stamp = utc_stamp()
    candidate = f'refs/salvage/{safe}-{stamp}'
    idx = 1
    while git('show-ref', '--verify', '--quiet', candidate, cwd=cwd, check=False) == '':
        # show-ref returns exit 0 with empty stdout when ref exists; check subprocess returncode instead
        break
    # Reliable existence check via rev-parse
    base = candidate
    while True:
        proc = subprocess.run(
            ['git', 'rev-parse', '--verify', '--quiet', candidate],
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode != 0:
            break
        idx += 1
        candidate = f'{base}-{idx}'
    git('update-ref', candidate, sha, cwd=cwd)
    return candidate


def _swap_used_gb() -> float | None:
    system = platform.system()
    if system == 'Darwin':
        proc = subprocess.run(
            ['sysctl', '-n', 'vm.swapusage'],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode != 0:
            return None
        m = re.search(r'used\s*=\s*([0-9]+(?:\.[0-9]+)?)\s*([KMGTP])?', proc.stdout, re.IGNORECASE)
        if not m:
            return None
        val = float(m.group(1))
        unit = (m.group(2) or 'M').upper()
        scale = {'K': 1.0 / (1024.0 * 1024.0), 'M': 1.0 / 1024.0, 'G': 1.0, 'T': 1024.0, 'P': 1024.0 * 1024.0}
        return round(val * scale.get(unit, 1.0), 2)
    if system == 'Linux':
        meminfo = Path('/proc/meminfo')
        if meminfo.is_file():
            total_kb = free_kb = None
            for line in meminfo.read_text(encoding='utf-8', errors='replace').splitlines():
                if line.startswith('SwapTotal:'):
                    total_kb = float(line.split()[1])
                elif line.startswith('SwapFree:'):
                    free_kb = float(line.split()[1])
            if total_kb is not None and free_kb is not None:
                return round(max(0.0, total_kb - free_kb) / (1024.0 * 1024.0), 2)
    return None


def probe_headroom(
    cwd: Path,
    *,
    min_free_disk_gb: float = 10.0,
    max_swap_gb: float = 24.0,
) -> dict[str, Any]:
    usage = shutil.disk_usage(str(cwd))
    free_gb = round(usage.free / (1024.0 ** 3), 2)
    swap_gb = _swap_used_gb()
    short: list[str] = []
    if free_gb < min_free_disk_gb:
        short.append(f'free_disk_gb={free_gb} < {min_free_disk_gb}')
    if swap_gb is not None and swap_gb > max_swap_gb:
        short.append(f'swap_used_gb={swap_gb} > {max_swap_gb}')
    return {
        'free_disk_gb': free_gb,
        'swap_used_gb': swap_gb,
        'min_free_disk_gb': min_free_disk_gb,
        'max_swap_gb': max_swap_gb,
        'short': short,
        'ok': len(short) == 0,
    }


@contextmanager
def acquire_slot(
    slot_dir: Path,
    max_slots: int = 1,
    wait_seconds: float = 600.0,
    *,
    headroom_cwd: Path | None = None,
    min_free_disk_gb: float = 10.0,
    max_swap_gb: float = 24.0,
    check_headroom: bool = True,
    poll_seconds: float = 0.5,
) -> Iterator[dict[str, Any]]:
    """Kernel-released flock slot with optional disk/swap headroom backpressure."""
    slot_dir.mkdir(parents=True, exist_ok=True)
    slots = max(1, int(max_slots))
    deadline = time.monotonic() + max(0.0, float(wait_seconds))
    env_override = os.environ.get('COLLAB_HEADROOM', '').strip().lower() in ('0', 'off', 'false', 'no')
    enforce_headroom = check_headroom and not env_override and headroom_cwd is not None

    while True:
        headroom = (
            probe_headroom(headroom_cwd, min_free_disk_gb=min_free_disk_gb, max_swap_gb=max_swap_gb)
            if enforce_headroom and headroom_cwd is not None
            else {'ok': True, 'short': []}
        )
        if headroom['ok']:
            for idx in range(slots):
                lock_file = slot_dir / f'slot-{idx}.lock'
                fd = os.open(str(lock_file), os.O_CREAT | os.O_RDWR, 0o644)
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except OSError as exc:
                    os.close(fd)
                    if exc.errno not in (errno.EACCES, errno.EAGAIN):
                        raise
                    continue
                try:
                    yield {'slot': idx, 'lock_file': str(lock_file), 'headroom': headroom}
                finally:
                    try:
                        fcntl.flock(fd, fcntl.LOCK_UN)
                    finally:
                        os.close(fd)
                return
        if time.monotonic() >= deadline:
            reason = '; '.join(headroom['short']) if not headroom['ok'] else f'all {slots} slots busy'
            raise TimeoutError(f'timed out waiting for slot in {slot_dir}: {reason}')
        time.sleep(max(0.05, min(poll_seconds, max(0.05, deadline - time.monotonic()))))
