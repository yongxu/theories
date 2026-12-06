#!/usr/bin/env python3
"""Inspect a repository and generate an initial `.collab/collab.json` config (`bootstrap.py`).

Detects stack markers (`package.json`, lockfiles, Prisma, Playwright, Cargo, Go,
pyproject, Lean) and produces tailored Inner Loop / Seal checks, hotspots, cache
folders, and worktree port-isolation settings without modifying app source files.
"""
from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from common import atomic_write_json, main_checkout  # noqa: E402

KIT_ROOT = SCRIPT_DIR.parent
PRESETS_DIR = KIT_ROOT / 'presets'


def _detect_main_branch(root: Path) -> str:
    for candidate in ('main', 'master'):
        ok = subprocess.run(
            ['git', 'rev-parse', '--verify', '--quiet', candidate],
            cwd=str(root),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        ).returncode == 0
        if ok:
            return candidate
    proc = subprocess.run(
        ['git', 'rev-parse', '--abbrev-ref', 'HEAD'],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    branch = proc.stdout.strip()
    return branch if proc.returncode == 0 and branch and branch != 'HEAD' else 'main'


def _detect_stack(root: Path) -> tuple[str, list[str]]:
    markers: list[str] = []
    if (root / 'package.json').is_file():
        markers.append('package.json')
    if (root / 'Cargo.toml').is_file():
        markers.append('Cargo.toml')
    if (root / 'go.mod').is_file():
        markers.append('go.mod')
    if (root / 'lakefile.toml').is_file() or (root / 'lakefile.lean').is_file():
        markers.append('lakefile')
    if (root / 'pyproject.toml').is_file() or (root / 'pytest.ini').is_file() or (root / 'setup.py').is_file():
        markers.append('python')

    if 'package.json' in markers:
        return 'fullstack-web', markers
    if any(m in markers for m in ('Cargo.toml', 'go.mod', 'lakefile')):
        return 'compiled-systems', markers
    return 'python-ml-docs', markers


def _load_preset(name: str) -> dict[str, Any]:
    preset_file = PRESETS_DIR / f'{name}.json'
    if preset_file.is_file():
        return json.loads(preset_file.read_text(encoding='utf-8'))
    return {}


def _adapt_fullstack_web(root: Path, cfg: dict[str, Any]) -> dict[str, Any]:
    pkg_file = root / 'package.json'
    scripts: dict[str, str] = {}
    if pkg_file.is_file():
        try:
            scripts = dict((json.loads(pkg_file.read_text(encoding='utf-8')) or {}).get('scripts') or {})
        except (OSError, ValueError, AttributeError):
            scripts = {}

    if (root / 'pnpm-lock.yaml').is_file():
        pm = 'pnpm'
        lockfile = 'pnpm-lock.yaml'
        lock_cmd = ['pnpm', 'install', '--lockfile-only']
    elif (root / 'yarn.lock').is_file():
        pm = 'yarn'
        lockfile = 'yarn.lock'
        lock_cmd = ['yarn', 'install', '--mode', 'update-lockfile']
    else:
        pm = 'npm'
        lockfile = 'package-lock.json'
        lock_cmd = ['npm', 'install', '--package-lock-only']

    def pm_run(script_name: str) -> list[str]:
        return [pm, script_name] if pm in ('pnpm', 'yarn') else ['npm', 'run', script_name]

    cfg['hotspots'] = {
        'lockfile_refresh': (
            [{'paths': [lockfile], 'command': lock_cmd}] if (root / lockfile).is_file() or lockfile == 'package-lock.json' else []
        ),
        'regenerate': [],
    }
    if (root / 'prisma/schema.prisma').is_file():
        cfg['hotspots']['regenerate'].append({
            'paths': ['prisma/schema.prisma', 'prisma/migrations/**'],
            'command': ['npx', 'prisma', 'generate'],
            'triggers': ['prisma/schema.prisma'],
        })

    checks: list[dict[str, Any]] = []
    if 'typecheck' in scripts:
        checks.append({
            'name': 'typecheck',
            'tier': 'inner',
            'heavy': False,
            'reads': ['**/*.ts', '**/*.tsx', 'tsconfig*.json', 'package.json'],
            'command': pm_run('typecheck'),
        })
    if 'lint' in scripts:
        checks.append({
            'name': 'lint',
            'tier': 'inner',
            'heavy': False,
            'reads': ['**/*.ts', '**/*.tsx', '**/*.js', '**/*.jsx', 'package.json'],
            'command': pm_run('lint'),
        })
    for unit_key in ('test:unit', 'test'):
        if unit_key in scripts:
            checks.append({
                'name': 'unit-tests',
                'tier': 'inner',
                'heavy': False,
                'reads': ['src/**', 'app/**', 'tests/**', 'test/**', 'package.json'],
                'command': pm_run(unit_key),
            })
            break
    if 'build' in scripts:
        checks.append({
            'name': 'build',
            'tier': 'seal',
            'heavy': True,
            'reads': ['**'],
            'command': pm_run('build'),
        })
    for e2e_key in ('test:e2e', 'e2e'):
        if e2e_key in scripts:
            checks.append({
                'name': 'e2e',
                'tier': 'seal',
                'heavy': True,
                'reads': ['**'],
                'command': pm_run(e2e_key),
            })
            break
    if checks:
        cfg['checks'] = checks
    cfg['clone_cache_dirs'] = [d for d in ('node_modules', '.next/cache') if (root / d).is_dir()]
    return cfg


def _adapt_compiled(root: Path, cfg: dict[str, Any]) -> dict[str, Any]:
    if (root / 'Cargo.toml').is_file():
        cfg['hotspots'] = {
            'lockfile_refresh': [{'paths': ['Cargo.lock'], 'command': ['cargo', 'generate-lockfile']}],
            'regenerate': [],
        }
        cfg['checks'] = [
            {'name': 'cargo-check', 'tier': 'inner', 'heavy': False, 'reads': ['**/*.rs', 'Cargo.toml', 'Cargo.lock'], 'command': ['cargo', 'check', '--workspace']},
            {'name': 'cargo-test', 'tier': 'seal', 'heavy': True, 'reads': ['**/*.rs', 'Cargo.toml', 'Cargo.lock'], 'command': ['cargo', 'test', '--workspace']},
        ]
        cfg['clone_cache_dirs'] = [d for d in ('target',) if (root / d).is_dir()]
    elif (root / 'go.mod').is_file():
        cfg['hotspots'] = {'lockfile_refresh': [], 'regenerate': []}
        cfg['checks'] = [
            {'name': 'go-vet', 'tier': 'inner', 'heavy': False, 'reads': ['**/*.go', 'go.mod', 'go.sum'], 'command': ['go', 'vet', './...']},
            {'name': 'go-test', 'tier': 'seal', 'heavy': True, 'reads': ['**/*.go', 'go.mod', 'go.sum'], 'command': ['go', 'test', './...']},
        ]
        cfg['clone_cache_dirs'] = []
    elif (root / 'lakefile.toml').is_file() or (root / 'lakefile.lean').is_file():
        cfg['hotspots'] = {'lockfile_refresh': [], 'regenerate': []}
        cfg['checks'] = [
            {'name': 'lake-build', 'tier': 'seal', 'heavy': True, 'reads': ['**/*.lean', 'lakefile.*', 'lean-toolchain'], 'command': ['lake', 'build']},
        ]
        cfg['clone_cache_dirs'] = [d for d in ('.lake',) if (root / d).is_dir()]
    return cfg


def _adapt_python_docs(root: Path, cfg: dict[str, Any]) -> dict[str, Any]:
    has_pytest = (root / 'pytest.ini').is_file()
    if (root / 'pyproject.toml').is_file():
        has_pytest = has_pytest or ('pytest' in (root / 'pyproject.toml').read_text(encoding='utf-8', errors='replace').lower())
    cmd = ['pytest', '-q'] if has_pytest else ['python3', '-B', '-O', '-W', 'error', '-m', 'unittest', 'discover', '-s', 'tests']
    cfg['checks'] = [
        {'name': 'python-tests', 'tier': 'inner', 'heavy': False, 'reads': ['**/*.py', 'pyproject.toml'], 'command': cmd},
    ]
    cfg['clone_cache_dirs'] = [d for d in ('.venv',) if (root / d).is_dir()]
    return cfg


def generate_config(repo_path: Path | None = None, preset: str = 'auto') -> dict[str, Any]:
    root = (repo_path or Path.cwd()).resolve()
    try:
        root = main_checkout(root)
    except RuntimeError:
        pass
    detected, markers = _detect_stack(root)
    chosen = detected if preset == 'auto' else preset
    cfg = copy.deepcopy(_load_preset(chosen))
    cfg['main_branch'] = _detect_main_branch(root)
    if chosen == 'fullstack-web':
        cfg = _adapt_fullstack_web(root, cfg)
    elif chosen == 'compiled-systems':
        cfg = _adapt_compiled(root, cfg)
    elif chosen == 'python-ml-docs':
        cfg = _adapt_python_docs(root, cfg)
    cfg['_detected'] = {'preset': chosen, 'markers': markers}
    return cfg


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Detect repo stack and emit starter `.collab/collab.json`.')
    parser.add_argument('--repo', type=Path, default=None)
    parser.add_argument('--preset', choices=('auto', 'fullstack-web', 'compiled-systems', 'python-ml-docs'), default='auto')
    parser.add_argument('--write', action='store_true', help='Write `<repo>/.collab/collab.json`')
    args = parser.parse_args(argv)

    cfg = generate_config(args.repo, preset=args.preset)
    detected = cfg.pop('_detected', {})
    if args.write:
        target_root = (args.repo or Path.cwd()).resolve()
        try:
            target_root = main_checkout(target_root)
        except RuntimeError:
            pass
        out_path = target_root / '.collab' / 'collab.json'
        atomic_write_json(out_path, cfg)
        print(json.dumps({'written': str(out_path), 'detected': detected, 'config': cfg}, ensure_ascii=False, indent=2))
    else:
        print(json.dumps({'detected': detected, 'config': cfg}, ensure_ascii=False, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
