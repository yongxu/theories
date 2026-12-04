"""The disk tool (tools/machine/disk.py) on a made-up cache in a temporary folder: a prune names and removes only
scratch folders not written for the given hours and step entries neither read nor written for the given days,
removes nothing without --apply, and touches nothing else in the cache."""
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

REPOSITORY = Path(__file__).resolve().parents[3]
TOOL = REPOSITORY / 'tools/machine/disk.py'
OLD, NEW = 'a' * 64, 'b' * 64
NOTE_ONLY = 'c' * 64


class Case(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.cache = Path(temporary.name).resolve() / 'cache'
        spec = importlib.util.spec_from_file_location('machine_disk_under_test', TOOL)
        self.disk = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.disk)
        patcher = mock.patch.dict(os.environ, {'BECOMING_LEAN_CACHE': str(self.cache)})
        patcher.start()
        self.addCleanup(patcher.stop)
        self.now = time.time()
        day = 86400
        self.step(OLD, age=10 * day)
        self.step(NEW, age=0.5 * day)
        self.step(NOTE_ONLY, age=10 * day, products=False)
        self.scratch('tree-old', age=2 * day)
        self.scratch('tree-new', age=3600)
        for kept in ('runs/r1', 'salvage/s1', 'locks', 'slots'):
            (self.cache / kept).mkdir(parents=True)
        (self.cache / 'runs/r1/receipt.json').write_text('{}')
        (self.cache / 'notes.txt').write_text('not a step')
        self.aged(self.cache / 'notes.txt', 30 * day)
        self.aged(self.cache / 'runs/r1/receipt.json', 30 * day)

    def aged(self, path, age):
        os.utime(path, (self.now - age, self.now - age))

    def step(self, key, age, products=True):
        self.cache.mkdir(parents=True, exist_ok=True)
        (self.cache / (key + '.json')).write_text('{"outputs": []}')
        self.aged(self.cache / (key + '.json'), age)
        if products:
            (self.cache / key).mkdir()
            (self.cache / key / 'M.olean').write_bytes(b'x' * 4096)
            self.aged(self.cache / key / 'M.olean', age)
            self.aged(self.cache / key, age)

    def scratch(self, name, age):
        folder = self.cache / 'scratch' / name
        (folder / 'Becoming').mkdir(parents=True)
        (folder / 'Becoming' / 'M.olean').write_bytes(b'x' * 4096)
        for path in (folder / 'Becoming' / 'M.olean', folder / 'Becoming', folder):
            self.aged(path, age)

    def run_tool(self, *arguments):
        said = io.StringIO()
        with contextlib.redirect_stdout(said):
            code = self.disk.main(list(arguments))
        return code, json.loads(said.getvalue())

    def names(self):
        return sorted(str(p.relative_to(self.cache)) for p in self.cache.rglob('*'))


class PruneTests(Case):
    def test_without_apply_it_names_what_would_go_and_removes_nothing(self):
        before = self.names()
        code, out = self.run_tool('prune')
        self.assertEqual((code, out['applied']), (0, False))
        self.assertEqual((out['scratch']['remove'], out['scratch']['keep']), (1, 1))
        self.assertEqual((out['steps']['remove'], out['steps']['keep']), (2, 1))
        self.assertEqual(self.names(), before)

    def test_apply_removes_the_old_scratch_folder_and_the_unread_steps_and_nothing_else(self):
        code, out = self.run_tool('prune', '--apply')
        self.assertEqual((code, out['applied'], out['removed']), (0, True, {'scratch': 1, 'steps': 2, 'errors': []}))
        left = self.names()
        for gone in (OLD, OLD + '.json', NOTE_ONLY + '.json', 'scratch/tree-old'):
            self.assertNotIn(gone, left)
        for kept in (NEW, NEW + '.json', NEW + '/M.olean', 'scratch/tree-new/Becoming/M.olean', 'runs/r1/receipt.json',
                     'salvage/s1', 'locks', 'slots', 'notes.txt'):
            self.assertIn(kept, left)

    def test_a_step_read_lately_stays_however_long_ago_it_was_made(self):
        product = self.cache / OLD / 'M.olean'
        os.utime(product, (self.now - 3600, self.now - 10 * 86400))  # read an hour ago, written ten days ago
        code, out = self.run_tool('prune', '--apply')
        self.assertEqual(out['removed']['steps'], 1)
        self.assertTrue(product.is_file())

    def test_the_ages_are_the_callers_to_set(self):
        code, out = self.run_tool('prune', '--scratch-hours', '0.5', '--steps-days', '0.25')
        self.assertEqual((out['scratch']['remove'], out['steps']['remove']), (2, 3))
        code, out = self.run_tool('prune', '--scratch-hours', '100', '--steps-days', '100')
        self.assertEqual((out['scratch']['remove'], out['steps']['remove']), (0, 0))

    def test_a_name_that_is_no_key_or_folder_is_refused(self):
        planned = self.disk.plan(self.cache, 12, 3)
        planned['steps']['remove'].append('../runs')
        planned['scratch']['remove'].append('../runs')
        removed = self.disk.apply(self.cache, planned)
        self.assertEqual(len(removed['errors']), 2)
        self.assertTrue((self.cache / 'runs/r1/receipt.json').is_file())

    def test_a_cache_that_is_not_there_gives_an_empty_plan(self):
        with mock.patch.dict(os.environ, {'BECOMING_LEAN_CACHE': str(self.cache / 'absent')}):
            code, out = self.run_tool('prune', '--apply')
        self.assertEqual((code, out['scratch']['remove'], out['steps']['remove']), (0, 0, 0))


class WorktreeStatusTests(Case):
    def test_ignored_paths_a_run_does_not_make_again_are_named_and_do_not_make_it_unclean(self):
        status = '!! tmp/\n!! experiments/lean/.lake/\n!! tools/research/__pycache__/\n!! _process/BECOMING-WORKBOARD.md\n!! output/draft.png\n'
        self.assertEqual(self.disk.split_status(status), (True, ['tmp/', 'output/draft.png']))
        self.assertEqual(self.disk.split_status(''), (True, []))

    def test_a_changed_or_untracked_file_makes_it_unclean(self):
        self.assertEqual(self.disk.split_status(' M a.txt\n!! tmp/\n'), (False, ['tmp/']))
        self.assertEqual(self.disk.split_status('?? new.txt\n'), (False, []))

    def test_git_removes_a_worktrees_ignored_files_without_refusing(self):
        """What the report warns of, seen on a throwaway repository: the removal succeeds and the ignored file is gone."""
        import subprocess
        import tempfile
        env = {**{k: v for k, v in os.environ.items() if not k.startswith('GIT_')}, 'GIT_AUTHOR_NAME': 'Test',
               'GIT_AUTHOR_EMAIL': 'test@example.invalid', 'GIT_COMMITTER_NAME': 'Test',
               'GIT_COMMITTER_EMAIL': 'test@example.invalid', 'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_CONFIG_NOSYSTEM': '1'}
        with tempfile.TemporaryDirectory() as folder:
            main, tree = Path(folder).resolve() / 'main', Path(folder).resolve() / 'tree'
            main.mkdir()
            run = lambda *a, cwd=main: subprocess.run(['git', *a], cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            run('init', '-q', '-b', 'main')
            (main / '.gitignore').write_text('tmp/\n')
            run('add', '-A')
            run('commit', '-q', '-m', 'first')
            run('worktree', 'add', '-q', '-b', 'side', str(tree))
            (tree / 'tmp').mkdir()
            (tree / 'tmp/sketch.lean').write_text('-- exists only here\n')
            clean, ignored = self.disk.split_status(run('status', '--porcelain', '--untracked-files=normal', '--ignored', cwd=tree).stdout)
            self.assertEqual((clean, ignored), (True, ['tmp/']))
            self.assertEqual(run('worktree', 'remove', str(tree)).returncode, 0)
            self.assertFalse((tree / 'tmp/sketch.lean').exists())


class GatePruneTests(Case):
    def test_prune_gate_removes_only_old_logs_and_passes_and_keeps_slots(self):
        gdir = self.cache / 'gate'
        for sub in ('logs', 'passes/old-check', 'passes/new-check', 'slots', 'batches'):
            (gdir / sub).mkdir(parents=True)
        (gdir / 'logs/old.log').write_text('old')
        (gdir / 'logs/new.log').write_text('new')
        (gdir / 'passes/old-check/t.json').write_text('{}')
        (gdir / 'passes/new-check/t.json').write_text('{}')
        (gdir / 'slots/slot-0.lock').write_text('')
        (gdir / 'batches/b.json').write_text('{}')
        old_t = self.now - 10 * 86400
        for p in (gdir / 'logs/old.log', gdir / 'passes/old-check/t.json', gdir / 'passes/old-check', gdir / 'slots/slot-0.lock'):
            os.utime(p, (old_t, old_t))
        dry = self.disk.prune_gate(gdir, days=7.0, apply_prune=False, now=self.now)
        self.assertEqual((dry['logs']['remove'], dry['passes']['remove'], dry['applied']), (1, 1, False))
        self.assertTrue((gdir / 'logs/old.log').is_file())
        applied = self.disk.prune_gate(gdir, days=7.0, apply_prune=True, now=self.now)
        self.assertEqual((applied['logs']['remove'], applied['passes']['remove'], applied['applied'], applied['errors']), (1, 1, True, []))
        self.assertFalse((gdir / 'logs/old.log').exists())
        self.assertFalse((gdir / 'passes/old-check').exists())
        self.assertTrue((gdir / 'logs/new.log').is_file())
        self.assertTrue((gdir / 'passes/new-check/t.json').is_file())
        self.assertTrue((gdir / 'slots/slot-0.lock').is_file())
        self.assertTrue((gdir / 'batches/b.json').is_file())


if __name__ == '__main__':
    unittest.main()
