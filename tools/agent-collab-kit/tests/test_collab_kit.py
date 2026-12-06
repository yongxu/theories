#!/usr/bin/env python3
"""Self-contained end-to-end test suite for agent-collab-kit (stdlib unittest, -B -O -W error safe)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.dont_write_bytecode = True

KIT_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = KIT_ROOT / 'scripts'
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import bootstrap  # noqa: E402
import common  # noqa: E402
import doctor  # noqa: E402
import gate  # noqa: E402
import train  # noqa: E402
import worktree  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ['git', *args],
        cwd=str(repo),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f'git {" ".join(args)} failed: {proc.stderr.strip() or proc.stdout.strip()}')
    return proc.stdout


def _init_repo(root: Path, collab_cfg: dict | None = None) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    _git(root, 'init', '-b', 'main')
    _git(root, 'config', 'user.email', 'agent-kit-test@example.com')
    _git(root, 'config', 'user.name', 'Agent Kit Test')
    (root / 'README.md').write_text('# Demo Repo\n', encoding='utf-8')
    if collab_cfg is not None:
        cfg_dir = root / '.collab'
        cfg_dir.mkdir(parents=True, exist_ok=True)
        (cfg_dir / 'collab.json').write_text(json.dumps(collab_cfg, indent=2) + '\n', encoding='utf-8')
    _git(root, 'add', '-A')
    _git(root, 'commit', '-m', 'init')
    return root


class CollabKitTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix='collab-kit-test-')
        self.tmp_root = Path(self._tmp.name).resolve()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_01_glob_match(self) -> None:
        self.assertTrue(common.glob_match('a.py', '**/*.py'))
        self.assertTrue(common.glob_match('pkg/mod/a.py', '**/*.py'))
        self.assertFalse(common.glob_match('pkg/mod/a.pyc', '**/*.py'))
        self.assertTrue(common.glob_match('src/index.ts', 'src/*.ts'))
        self.assertFalse(common.glob_match('src/nested/index.ts', 'src/*.ts'))
        self.assertTrue(common.glob_match('src/nested/index.ts', 'src/**'))
        self.assertTrue(common.glob_match('src/index.ts', 'src/**/index.ts'))
        self.assertTrue(common.glob_match('src/a/b/index.ts', 'src/**/index.ts'))
        self.assertTrue(common.glob_match('package.json', 'package.json'))
        self.assertFalse(common.glob_match('apps/web/package.json', 'package.json'))

    def test_02_doctor_inspect_and_fix_git(self) -> None:
        repo = _init_repo(self.tmp_root / 'repo-doc')
        report = doctor.inspect_repo(repo)
        self.assertEqual(Path(report['repo']), repo)
        self.assertIn('host', report)
        self.assertIn('git', report)
        self.assertFalse(report['git']['commit_graph_present'])

        fixed = doctor.fix_git(repo, force_repack=True)
        self.assertTrue(fixed['after']['git']['commit_graph_present'])
        self.assertEqual(fixed['after']['git']['config']['feature.manyFiles'], 'true')
        self.assertEqual(fixed['after']['git']['config']['core.untrackedCache'], 'true')

    def test_03_worktree_cow_env_and_lossless_prune(self) -> None:
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'worktree_env': {
                'enabled': True,
                'env_file': '.env.worktree',
                'base_port': 3100,
                'port_stride': 10,
                'port_vars': ['PORT', 'API_PORT'],
                'schema_var': 'DATABASE_SCHEMA',
            },
        }
        repo = _init_repo(self.tmp_root / 'repo-wt', cfg)
        wt_a = self.tmp_root / 'wt-alpha'
        wt_b = self.tmp_root / 'wt-beta'

        res_a = worktree.new_worktree(wt_a, branch='feat/alpha', here=repo)
        res_b = worktree.new_worktree(wt_b, branch='feat/beta', here=repo)
        self.assertTrue((wt_a / '.env.worktree').is_file())
        self.assertTrue((wt_b / '.env.worktree').is_file())
        self.assertNotEqual(res_a['env_info']['env']['PORT'], res_b['env_info']['env']['PORT'])
        # Excluded via .git/info/exclude so worktree remains clean
        self.assertEqual(_git(wt_a, 'status', '--porcelain').strip(), '')

        # Merge feat/alpha into main; leave feat/beta unmerged & dirty
        (wt_a / 'alpha.txt').write_text('alpha\n', encoding='utf-8')
        _git(wt_a, 'add', 'alpha.txt')
        _git(wt_a, 'commit', '-m', 'feat alpha')
        _git(repo, 'merge', '--ff-only', 'feat/alpha')

        (wt_b / 'dirty.txt').write_text('wip\n', encoding='utf-8')

        dry = worktree.prune_merged(here=repo, dry_run=True)
        self.assertEqual(dry['removed_count'], 1)
        self.assertTrue(wt_a.exists())

        pruned = worktree.prune_merged(here=repo, dry_run=False)
        self.assertEqual(pruned['removed_count'], 1)
        self.assertFalse(wt_a.exists())
        self.assertTrue(wt_b.exists())
        salv = pruned['removed'][0]['salvage_ref']
        self.assertTrue(salv and salv.startswith('refs/salvage/'))
        # Salvage ref actually points to a valid commit
        _git(repo, 'rev-parse', '--verify', salv)

    def test_04_gate_incremental_cache_and_train_blame(self) -> None:
        counter_file = self.tmp_root / 'gate_runs.txt'
        script_py = (
            'import pathlib, sys; '
            f'pathlib.Path({str(counter_file)!r}).open("a").write("x\\n"); '
            'sys.exit(0 if "FAIL" not in pathlib.Path("app/a.py").read_text() else 1)'
        )
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'gate': {'unmatched_triggers_all': False, 'default_jobs': 2},
            'checks': [
                {
                    'name': 'app-check',
                    'tier': 'inner',
                    'heavy': False,
                    'reads': ['app/**'],
                    'command': [sys.executable, '-B', '-c', script_py],
                },
                {
                    'name': 'docs-check',
                    'tier': 'seal',
                    'heavy': False,
                    'reads': ['docs/**'],
                    'command': [sys.executable, '-B', '-c', 'import sys; sys.exit(0)'],
                },
            ],
        }
        repo = _init_repo(self.tmp_root / 'repo-gate', cfg)
        (repo / 'app').mkdir()
        (repo / 'app' / 'a.py').write_text('OK = True\n', encoding='utf-8')
        (repo / 'docs').mkdir()
        (repo / 'docs' / 'd.md').write_text('hello\n', encoding='utf-8')
        _git(repo, 'add', '-A')
        _git(repo, 'commit', '-m', 'add app and docs')

        wt1 = self.tmp_root / 'wt-g1'
        wt2 = self.tmp_root / 'wt-g2'
        worktree.new_worktree(wt1, branch='feat/doc-only', here=repo)
        (wt1 / 'docs' / 'd.md').write_text('hello world\n', encoding='utf-8')
        _git(wt1, 'add', '-A')
        _git(wt1, 'commit', '-m', 'edit doc')

        plan_inner = gate.plan_gate(here=wt1, tier='inner')
        self.assertEqual(plan_inner['selected_checks'], [])
        plan_seal = gate.plan_gate(here=wt1, tier='seal')
        self.assertEqual([c['name'] for c in plan_seal['selected_checks']], ['docs-check'])

        # Run full gate on wt1 -> executes app-check once and caches it
        code1, res1 = gate.run_gate(here=wt1, full=True, allow_headroom=False)
        self.assertEqual(code1, 0)
        self.assertEqual(len(counter_file.read_text(encoding='utf-8').splitlines()), 1)

        # Second worktree wt2 with identical app/** tree hits cross-worktree cache without re-running app-check!
        worktree.new_worktree(wt2, branch='feat/other-doc', here=repo)
        (wt2 / 'docs' / 'd.md').write_text('second\n', encoding='utf-8')
        _git(wt2, 'add', '-A')
        _git(wt2, 'commit', '-m', 'edit doc 2')
        code2, res2 = gate.run_gate(here=wt2, full=True, allow_headroom=False)
        self.assertEqual(code2, 0)
        app_res2 = next(r for r in res2['results'] if r['name'] == 'app-check')
        self.assertTrue(app_res2['cached'])
        self.assertEqual(len(counter_file.read_text(encoding='utf-8').splitlines()), 1)

        # Fail on wt1 editing app/a.py and check --train blame
        (wt1 / 'app' / 'a.py').write_text('FAIL = True\n', encoding='utf-8')
        _git(wt1, 'add', '-A')
        _git(wt1, 'commit', '-m', 'break app')
        code3, res3 = gate.run_gate(here=wt1, tier='all', train_branches=['feat/doc-only', 'feat/other-doc'], allow_headroom=False)
        self.assertEqual(code3, 1)
        by_br = {item['branch']: item['failed_checks'] for item in res3['landings']}
        self.assertEqual(by_br['feat/doc-only'], ['app-check'])
        self.assertEqual(by_br['feat/other-doc'], [])

    def test_05_train_batch_land_two_clean_branches(self) -> None:
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'checks': [
                {'name': 'ok', 'tier': 'seal', 'reads': ['**'], 'command': [sys.executable, '-B', '-c', 'import sys; sys.exit(0)']},
            ],
        }
        repo = _init_repo(self.tmp_root / 'repo-batch', cfg)
        for name in ('b1', 'b2'):
            wt = self.tmp_root / f'wt-{name}'
            worktree.new_worktree(wt, branch=f'feat/{name}', here=repo)
            (wt / f'{name}.txt').write_text(f'{name}\n', encoding='utf-8')
            _git(wt, 'add', '-A')
            _git(wt, 'commit', '-m', f'add {name}')
            train.enqueue(branch=f'feat/{name}', title=f'Ticket {name}', here=repo)

        code, res = train.land_train(from_queue=True, allow_headroom=False, here=repo)
        self.assertEqual(code, 0)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual(set(res['merged']), {'feat/b1', 'feat/b2'})
        self.assertTrue((repo / 'b1.txt').is_file())
        self.assertTrue((repo / 'b2.txt').is_file())
        st = train.status_train(here=repo)
        self.assertEqual(st['pending_count'], 0)
        self.assertEqual(len(st['landed_recent']), 2)

    def test_06_train_hotspot_auto_resolve_runs_once(self) -> None:
        regen_counter = self.tmp_root / 'regen_count.txt'
        regen_script = (
            'import pathlib; '
            f'pathlib.Path({str(regen_counter)!r}).open("a").write("regen\\n"); '
            'files = sorted(p.name for p in pathlib.Path("items").glob("*.txt")); '
            'pathlib.Path("INDEX.md").write_text("\\n".join(files) + "\\n", encoding="utf-8")'
        )
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'hotspots': {
                'regenerate': [
                    {
                        'paths': ['INDEX.md'],
                        'command': [sys.executable, '-B', '-c', regen_script],
                    }
                ]
            },
            'checks': [
                {'name': 'index-check', 'tier': 'seal', 'reads': ['INDEX.md', 'items/**'], 'command': [sys.executable, '-B', '-c', 'import pathlib, sys; txt = pathlib.Path("INDEX.md").read_text(); sys.exit(0 if "a.txt" in txt and "b.txt" in txt else 1)']},
            ],
        }
        repo = _init_repo(self.tmp_root / 'repo-hot', cfg)
        (repo / 'items').mkdir()
        (repo / 'items' / '.keep').write_text('', encoding='utf-8')
        (repo / 'INDEX.md').write_text('', encoding='utf-8')
        _git(repo, 'add', '-A')
        _git(repo, 'commit', '-m', 'base index')

        for item in ('a', 'b'):
            wt = self.tmp_root / f'wt-{item}'
            worktree.new_worktree(wt, branch=f'feat/{item}', here=repo)
            (wt / 'items' / f'{item}.txt').write_text(f'{item}\n', encoding='utf-8')
            # Both branches touch INDEX.md differently -> guaranteed merge conflict without hotspot resolver
            (wt / 'INDEX.md').write_text(f'{item}.txt\n', encoding='utf-8')
            _git(wt, 'add', '-A')
            _git(wt, 'commit', '-m', f'add {item} and stale index')
            train.enqueue(branch=f'feat/{item}', here=repo)

        code, res = train.land_train(from_queue=True, allow_headroom=False, here=repo)
        self.assertEqual(code, 0)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual(res['regen_runs'], 1)
        self.assertEqual(len(regen_counter.read_text(encoding='utf-8').splitlines()), 1)
        idx_text = (repo / 'INDEX.md').read_text(encoding='utf-8')
        self.assertIn('a.txt', idx_text)
        self.assertIn('b.txt', idx_text)

    def test_07_train_drop_on_red_fast_evict(self) -> None:
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'gate': {'unmatched_triggers_all': False},
            'checks': [
                {'name': 'mod-a', 'tier': 'seal', 'reads': ['a/**'], 'command': [sys.executable, '-B', '-c', 'import pathlib, sys; sys.exit(1 if "BAD" in pathlib.Path("a/f.txt").read_text() else 0)']},
                {'name': 'mod-b', 'tier': 'seal', 'reads': ['b/**'], 'command': [sys.executable, '-B', '-c', 'import sys; sys.exit(0)']},
                {'name': 'mod-c', 'tier': 'seal', 'reads': ['c/**'], 'command': [sys.executable, '-B', '-c', 'import sys; sys.exit(0)']},
            ],
        }
        repo = _init_repo(self.tmp_root / 'repo-evict', cfg)
        for d in ('a', 'b', 'c'):
            (repo / d).mkdir()
            (repo / d / 'f.txt').write_text('ok\n', encoding='utf-8')
        _git(repo, 'add', '-A')
        _git(repo, 'commit', '-m', 'modules')

        for d, content in (('a', 'BAD\n'), ('b', 'good-b\n'), ('c', 'good-c\n')):
            wt = self.tmp_root / f'wt-{d}'
            worktree.new_worktree(wt, branch=f'feat/{d}', here=repo)
            (wt / d / 'f.txt').write_text(content, encoding='utf-8')
            _git(wt, 'add', '-A')
            _git(wt, 'commit', '-m', f'update {d}')
            train.enqueue(branch=f'feat/{d}', here=repo)

        code, res = train.land_train(from_queue=True, allow_headroom=False, here=repo)
        self.assertEqual(code, 0)
        self.assertEqual(set(res['merged']), {'feat/b', 'feat/c'})
        self.assertEqual(len(res['deferred']), 1)
        self.assertEqual(res['deferred'][0]['branch'], 'feat/a')
        self.assertEqual(res['deferred'][0]['reason'], 'gate_blame')
        self.assertTrue(res['deferred'][0]['salvage_ref'].startswith('refs/salvage/'))

    def test_08_train_binary_bisect_fallback_unattributed_failure(self) -> None:
        # Both branches touch `shared/` so gate --train blames BOTH (2/2) -> triggers binary bisect fallback!
        check_cmd = 'import pathlib, sys; sys.exit(1 if (pathlib.Path("shared/bad.flag")).exists() else 0)'
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'checks': [
                {'name': 'shared-check', 'tier': 'seal', 'reads': ['shared/**'], 'command': [sys.executable, '-B', '-c', check_cmd]},
            ],
        }
        repo = _init_repo(self.tmp_root / 'repo-bisect', cfg)
        (repo / 'shared').mkdir()
        (repo / 'shared' / 'base.txt').write_text('base\n', encoding='utf-8')
        _git(repo, 'add', '-A')
        _git(repo, 'commit', '-m', 'shared')

        wt_good = self.tmp_root / 'wt-good'
        worktree.new_worktree(wt_good, branch='feat/good', here=repo)
        (wt_good / 'shared' / 'good.txt').write_text('ok\n', encoding='utf-8')
        _git(wt_good, 'add', '-A')
        _git(wt_good, 'commit', '-m', 'good')
        train.enqueue(branch='feat/good', here=repo)

        wt_bad = self.tmp_root / 'wt-bad'
        worktree.new_worktree(wt_bad, branch='feat/bad', here=repo)
        (wt_bad / 'shared' / 'bad.flag').write_text('boom\n', encoding='utf-8')
        _git(wt_bad, 'add', '-A')
        _git(wt_bad, 'commit', '-m', 'bad')
        train.enqueue(branch='feat/bad', here=repo)

        code, res = train.land_train(from_queue=True, allow_headroom=False, here=repo)
        self.assertEqual(code, 0)
        self.assertEqual(res['merged'], ['feat/good'])
        self.assertEqual([d['branch'] for d in res['deferred']], ['feat/bad'])
        self.assertTrue((repo / 'shared' / 'good.txt').is_file())
        self.assertFalse((repo / 'shared' / 'bad.flag').exists())

    def test_09_train_reduce_only_leaves_main_and_queue_untouched(self) -> None:
        cfg = {
            'version': 1,
            'main_branch': 'main',
            'checks': [{'name': 'ok', 'tier': 'seal', 'reads': ['**'], 'command': [sys.executable, '-B', '-c', 'import sys; sys.exit(0)']}],
        }
        repo = _init_repo(self.tmp_root / 'repo-redonly', cfg)
        main_before = _git(repo, 'rev-parse', 'main').strip()
        wt = self.tmp_root / 'wt-ro'
        worktree.new_worktree(wt, branch='feat/ro', here=repo)
        (wt / 'ro.txt').write_text('ro\n', encoding='utf-8')
        _git(wt, 'add', '-A')
        _git(wt, 'commit', '-m', 'ro')
        train.enqueue(branch='feat/ro', here=repo)

        code, res = train.land_train(
            from_queue=True,
            reduce_only=True,
            output_branch='train/reduced-head',
            allow_headroom=False,
            here=repo,
        )
        self.assertEqual(code, 0)
        self.assertEqual(res['status'], 'reduced_only')
        self.assertEqual(_git(repo, 'rev-parse', 'main').strip(), main_before)
        _git(repo, 'rev-parse', '--verify', 'train/reduced-head')
        self.assertEqual(train.status_train(here=repo)['pending_count'], 1)

    def test_10_should_dispatch_batch_micro_batching(self) -> None:
        p = Path('dummy.json')
        now = 1000.0
        self.assertEqual(train._should_dispatch_batch([], now=now, batch_size=4, batch_wait=15.0)[0], False)
        young = [(p, {'enqueued_epoch': 995.0}), (p, {'enqueued_epoch': 998.0})]
        self.assertFalse(train._should_dispatch_batch(young, now=now, batch_size=4, batch_wait=15.0)[0])
        full = [(p, {'enqueued_epoch': 999.0})] * 4
        self.assertTrue(train._should_dispatch_batch(full, now=now, batch_size=4, batch_wait=15.0)[0])
        aged = [(p, {'enqueued_epoch': 980.0})]
        self.assertTrue(train._should_dispatch_batch(aged, now=now, batch_size=4, batch_wait=15.0)[0])

    def test_11_bootstrap_detects_stacks(self) -> None:
        web_dir = self.tmp_root / 'stack-web'
        web_dir.mkdir()
        (web_dir / 'package.json').write_text(json.dumps({
            'scripts': {'typecheck': 'tsc --noEmit', 'lint': 'eslint .', 'build': 'next build', 'test:e2e': 'playwright test'}
        }), encoding='utf-8')
        (web_dir / 'pnpm-lock.yaml').write_text('', encoding='utf-8')
        (web_dir / 'prisma').mkdir()
        (web_dir / 'prisma' / 'schema.prisma').write_text('', encoding='utf-8')
        cfg_web = bootstrap.generate_config(web_dir)
        self.assertEqual(cfg_web['_detected']['preset'], 'fullstack-web')
        names = {c['name'] for c in cfg_web['checks']}
        self.assertTrue({'typecheck', 'lint', 'build', 'e2e'}.issubset(names))
        self.assertEqual(cfg_web['hotspots']['lockfile_refresh'][0]['paths'], ['pnpm-lock.yaml'])

        rust_dir = self.tmp_root / 'stack-rust'
        rust_dir.mkdir()
        (rust_dir / 'Cargo.toml').write_text('[package]\nname="x"\n', encoding='utf-8')
        cfg_rust = bootstrap.generate_config(rust_dir)
        self.assertEqual(cfg_rust['_detected']['preset'], 'compiled-systems')
        self.assertEqual([c['name'] for c in cfg_rust['checks']], ['cargo-check', 'cargo-test'])

        py_dir = self.tmp_root / 'stack-py'
        py_dir.mkdir()
        (py_dir / 'pyproject.toml').write_text('[project]\nname="y"\n', encoding='utf-8')
        cfg_py = bootstrap.generate_config(py_dir)
        self.assertEqual(cfg_py['_detected']['preset'], 'python-ml-docs')
        self.assertEqual([c['name'] for c in cfg_py['checks']], ['python-tests'])


if __name__ == '__main__':
    unittest.main()
