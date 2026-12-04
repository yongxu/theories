"""The worktree tool (tools/machine/worktree.py) on a throwaway repository: a new worktree is an ordinary one, clean at
the commit asked for, whatever the main checkout held uncommitted or untracked; modes and links are kept; a path
that exists is refused. Where the system clones files the test also sees that they were cloned; elsewhere the
tool falls back to git and the same things hold."""
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

REPOSITORY = Path(__file__).resolve().parents[3]
TOOL = REPOSITORY / 'tools/machine/worktree.py'
PEOPLE = {'GIT_AUTHOR_NAME': 'Test', 'GIT_AUTHOR_EMAIL': 'test@example.invalid',
          'GIT_COMMITTER_NAME': 'Test', 'GIT_COMMITTER_EMAIL': 'test@example.invalid'}


class Case(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.tmp = Path(temporary.name).resolve()
        spec = importlib.util.spec_from_file_location('machine_worktree_under_test', TOOL)
        self.tool = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.tool)
        self.env = {**{k: v for k, v in os.environ.items() if not k.startswith('GIT_')}, **PEOPLE,
                    'GIT_CONFIG_GLOBAL': str(self.tmp / 'gitconfig'), 'GIT_CONFIG_NOSYSTEM': '1'}
        (self.tmp / 'gitconfig').write_text('')
        self.main = self.tmp / 'main'
        self.main.mkdir()
        self.git('init', '-q', '-b', 'main')
        self.write('a.txt', 'a, first\n')
        self.write('deep/er/b.txt', 'b\n')
        self.write('run.sh', '#!/bin/sh\n')
        os.chmod(self.main / 'run.sh', 0o755)
        os.symlink('a.txt', self.main / 'link')
        self.write(self.tool.LEAN + '/M.lean', '-- m\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'first')
        self.first = self.git('rev-parse', 'HEAD').strip()
        self.write('a.txt', 'a, second\n')
        self.git('commit', '-q', '-am', 'second')
        self.second = self.git('rev-parse', 'HEAD').strip()

    def git(self, *args, cwd=None):
        return subprocess.run(['git', *args], cwd=cwd or self.main, env=self.env, check=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True).stdout

    def write(self, name, text):
        path = self.main / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def new(self, name, **kw):
        kw.setdefault('branch', name)
        kw.setdefault('start', None)
        kw.setdefault('lake', False)
        patched = dict(os.environ)
        os.environ.update(self.env)
        try:
            return self.tool.new(self.tmp / name, here=self.main, **kw), self.tmp / name
        finally:
            os.environ.clear()
            os.environ.update(patched)

    def clean(self, path):
        return self.git('status', '--porcelain', '--untracked-files=normal', cwd=path).strip() == ''


class NewWorktreeTests(Case):
    def test_it_is_a_clean_worktree_on_its_branch_at_the_main_checkouts_commit(self):
        out, path = self.new('feature')
        self.assertTrue(self.clean(path))
        self.assertEqual(self.git('rev-parse', 'HEAD', cwd=path).strip(), self.second)
        self.assertEqual(self.git('branch', '--show-current', cwd=path).strip(), 'feature')
        self.assertEqual((path / 'a.txt').read_text(), 'a, second\n')
        self.assertEqual((path / 'deep/er/b.txt').read_text(), 'b\n')
        self.assertTrue(os.access(path / 'run.sh', os.X_OK))
        self.assertEqual(os.readlink(path / 'link'), 'a.txt')
        self.assertIn(str(path), self.git('worktree', 'list'))
        if self.tool.cloner() is not None and out['how'].startswith('cloned'):
            self.assertEqual((out['cloned'], out['left_to_git']), (5, 0))

    def test_what_the_main_checkout_held_uncommitted_or_untracked_does_not_come_along(self):
        self.write('a.txt', 'a, edited and not committed\n')
        self.write('untracked.txt', 'someone else\'s draft\n')
        (self.main / 'deep/er/b.txt').unlink()
        out, path = self.new('feature')
        self.assertTrue(self.clean(path))
        self.assertEqual((path / 'a.txt').read_text(), 'a, second\n')
        self.assertEqual((path / 'deep/er/b.txt').read_text(), 'b\n')
        self.assertFalse((path / 'untracked.txt').exists())
        self.assertEqual((self.main / 'a.txt').read_text(), 'a, edited and not committed\n', 'the main checkout was changed')

    def test_what_another_session_staged_and_did_not_commit_does_not_come_along(self):
        """1 December 2026: a claim staged in the shared checkout (a new file added to the index) was cloned, stood
        untracked in the new worktree, and the tool then called the worktree unclean."""
        self.write('claim.md', 'a row another session is about to commit\n')
        self.write('a.txt', 'a, edited and staged\n')
        self.git('add', 'claim.md', 'a.txt')
        out, path = self.new('feature')
        self.assertTrue(self.clean(path))
        self.assertFalse((path / 'claim.md').exists())
        self.assertEqual((path / 'a.txt').read_text(), 'a, second\n')
        self.assertEqual(sorted(self.git('diff', '--cached', '--name-only').split()), ['a.txt', 'claim.md'], 'the main checkout lost what was staged')
        self.assertEqual((self.main / 'claim.md').read_text(), 'a row another session is about to commit\n')

    def test_writing_in_the_new_worktree_leaves_the_main_checkout_as_it_was(self):
        out, path = self.new('feature')
        (path / 'a.txt').write_text('a, changed in the worktree\n')
        self.assertEqual((self.main / 'a.txt').read_text(), 'a, second\n')

    def test_it_starts_at_the_commit_asked_for_and_can_be_detached(self):
        out, path = self.new('older', branch=None, start=self.first)
        self.assertTrue(self.clean(path))
        self.assertEqual(self.git('rev-parse', 'HEAD', cwd=path).strip(), self.first)
        self.assertEqual(self.git('branch', '--show-current', cwd=path).strip(), '')
        self.assertEqual((path / 'a.txt').read_text(), 'a, first\n')

    def test_a_path_that_exists_and_a_commit_that_does_not_are_refused(self):
        (self.tmp / 'taken').mkdir()
        with self.assertRaises(ValueError):
            self.new('taken')
        with self.assertRaises(ValueError):
            self.new('nowhere', start='no-such-commit')
        self.assertFalse((self.tmp / 'nowhere').exists())

    def lake_in_main(self, built=True):
        lake = self.main / self.tool.LEAN / '.lake'
        (lake / 'packages/mathlib/.git').mkdir(parents=True)
        (lake / 'packages/mathlib/Mathlib.lean').write_text('-- source\n')
        (lake / 'packages/aesop').mkdir()
        (lake / 'packages/aesop/Aesop.lean').write_text('-- aesop\n')
        os.symlink('Aesop.lean', lake / 'packages/aesop/alias')
        if built:
            (lake / 'packages' / self.tool.MATHLIB_BUILT).parent.mkdir(parents=True)
            (lake / 'packages' / self.tool.MATHLIB_BUILT).write_bytes(b'olean')
        (lake / 'build/lib').mkdir(parents=True)
        (lake / 'build/lib/M.olean').write_bytes(b'olean')
        (self.main / '.git/info/exclude').write_text('.lake/\n')
        return lake

    @unittest.skipIf(importlib.util.find_spec('ctypes') is None, 'no ctypes')
    def test_lake_clones_the_packages_and_the_build_and_never_links_them(self):
        lake = self.lake_in_main()
        out, path = self.new('feature', lake=True)
        mine = path / self.tool.LEAN / '.lake'
        self.assertTrue(self.clean(path))
        if self.tool.cloner() is None:
            self.assertFalse((mine / 'packages').exists())
            return
        self.assertFalse((mine / 'packages').is_symlink())
        self.assertFalse((mine / 'build').is_symlink())
        self.assertEqual((mine / 'packages' / self.tool.MATHLIB_BUILT).read_bytes(), b'olean')
        self.assertEqual((mine / 'build/lib/M.olean').read_bytes(), b'olean')
        self.assertEqual(os.readlink(mine / 'packages/aesop/alias'), 'Aesop.lean')
        self.assertTrue(out['lake']['packages'].startswith('cloned (') and out['lake']['build'].startswith('cloned ('), out['lake'])

    def test_removing_a_package_in_the_worktree_leaves_the_main_checkouts_whole(self):
        """30 November 2026: a removal by path inside a worktree whose packages were a link took the shared Mathlib."""
        lake = self.lake_in_main()
        out, path = self.new('feature', lake=True)
        mine = path / self.tool.LEAN / '.lake'
        if self.tool.cloner() is None:
            self.skipTest('files cannot be cloned here')
        import shutil
        shutil.rmtree(mine / 'packages/mathlib')
        (mine / 'packages/aesop/Aesop.lean').write_text('-- rebuilt in the worktree\n')
        self.assertEqual((lake / 'packages' / self.tool.MATHLIB_BUILT).read_bytes(), b'olean')
        self.assertTrue((lake / 'packages/mathlib/.git').is_dir())
        self.assertEqual((lake / 'packages/aesop/Aesop.lean').read_text(), '-- aesop\n')

    def test_a_clone_of_read_only_packages_is_writable_and_the_main_checkouts_stay_read_only(self):
        if self.tool.cloner() is None:
            self.skipTest('files cannot be cloned here')
        import subprocess as sp
        lake = self.lake_in_main()
        sp.run(['chmod', '-R', 'a-w', str(lake / 'packages')], check=True)
        self.addCleanup(lambda: sp.run(['chmod', '-R', 'u+w', str(lake / 'packages')]))
        out, path = self.new('feature', lake=True)
        mine = path / self.tool.LEAN / '.lake'
        self.assertIn('made writable', out['lake']['packages'])
        (mine / 'packages' / self.tool.MATHLIB_BUILT).write_bytes(b'rebuilt here')
        (mine / 'packages/aesop/New.lean').write_text('-- new\n')
        self.assertEqual((lake / 'packages' / self.tool.MATHLIB_BUILT).read_bytes(), b'olean')
        self.assertFalse((lake / 'packages' / self.tool.MATHLIB_BUILT).stat().st_mode & 0o222)
        self.assertNotIn('made writable', out['lake']['build'])

    def test_a_mathlib_that_is_not_built_is_not_cloned_and_what_is_there_is_left(self):
        if self.tool.cloner() is None:
            self.skipTest('files cannot be cloned here')
        self.lake_in_main(built=False)
        out, path = self.new('feature', lake=True)
        mine = path / self.tool.LEAN / '.lake'
        self.assertIn('not cloned', out['lake']['packages'])
        self.assertFalse((mine / 'packages').exists())
        self.assertTrue(out['lake']['build'].startswith('cloned ('))
        (self.main / self.tool.LEAN / '.lake' / 'packages' / self.tool.MATHLIB_BUILT).parent.mkdir(parents=True)
        (self.main / self.tool.LEAN / '.lake' / 'packages' / self.tool.MATHLIB_BUILT).write_bytes(b'olean')
        again = self.tool.lake_ready(self.main, path)
        self.assertTrue(again['packages'].startswith('cloned ('))
        self.assertEqual(again['build'], 'already there, left as it is')

    def test_sync_lake_clones_missing_and_newer_build_files_only(self):
        lake = self.lake_in_main()
        _, path = self.new('feature', lake=True)
        mine = path / self.tool.LEAN / '.lake'
        # Add a missing file and a newer file in main; make another file newer in worktree
        (lake / 'build/lib/New.olean').write_bytes(b'new-main')
        keep_path = mine / 'build/lib/Keep.olean'
        keep_path.write_bytes(b'newer-wt')
        src_keep = lake / 'build/lib/Keep.olean'
        src_keep.write_bytes(b'older-main')
        now = os.stat(keep_path).st_mtime
        os.utime(src_keep, (now - 60, now - 60))
        out = self.tool.sync_lake(path, here=self.main)
        self.assertGreaterEqual(out['synced'], 1)
        self.assertEqual((mine / 'build/lib/New.olean').read_bytes(), b'new-main')
        self.assertEqual(keep_path.read_bytes(), b'newer-wt')

    def test_warm_lake_dry_run_separates_fresh_and_missing_or_stale_libs(self):
        lean_dir = self.main / self.tool.LEAN
        (lean_dir / 'fresh').mkdir(parents=True)
        (lean_dir / 'fresh/Fresh.lean').write_text('-- fresh\n')
        (lean_dir / 'stale').mkdir(parents=True)
        (lean_dir / 'stale/Stale.lean').write_text('-- stale\n')
        (lean_dir / 'missing').mkdir(parents=True)
        (lean_dir / 'missing/Missing.lean').write_text('-- missing\n')
        (lean_dir / 'lakefile.toml').write_text(
            'name = "test"\n'
            '[[lean_lib]]\nname = "Fresh"\nsrcDir = "fresh"\nroots = ["Fresh"]\n'
            '[[lean_lib]]\nname = "Stale"\nsrcDir = "stale"\nroots = ["Stale"]\n'
            '[[lean_lib]]\nname = "Missing"\nsrcDir = "missing"\nroots = ["Missing"]\n'
        )
        build_lib = lean_dir / '.lake/build/lib/lean'
        build_lib.mkdir(parents=True)
        (build_lib / 'Fresh.olean').write_bytes(b'ok')
        (build_lib / 'Stale.olean').write_bytes(b'old')
        now = os.stat(build_lib / 'Fresh.olean').st_mtime
        os.utime(lean_dir / 'fresh/Fresh.lean', (now - 60, now - 60))
        os.utime(build_lib / 'Stale.olean', (now - 60, now - 60))
        os.utime(lean_dir / 'stale/Stale.lean', (now, now))
        out = self.tool.warm_lake(here=self.main, dry_run=True)
        self.assertEqual(out['already_fresh'], ['Fresh'])
        self.assertEqual(out['to_build'], ['Stale', 'Missing'])
        self.assertEqual(out['total_libs'], 3)

    def test_build_target_dry_run_separates_fresh_and_stale_dotted_modules(self):
        lean_dir = self.main / self.tool.LEAN
        (lean_dir / 'Mod').mkdir(parents=True)
        (lean_dir / 'Mod/Fresh.lean').write_text('-- fresh\n')
        (lean_dir / 'Mod/Stale.lean').write_text('-- stale\n')
        build_lib = lean_dir / '.lake/build/lib/lean/Mod'
        build_lib.mkdir(parents=True)
        (build_lib / 'Fresh.olean').write_bytes(b'ok')
        (build_lib / 'Stale.olean').write_bytes(b'old')
        now = os.stat(build_lib / 'Fresh.olean').st_mtime
        os.utime(lean_dir / 'Mod/Fresh.lean', (now - 60, now - 60))
        os.utime(build_lib / 'Stale.olean', (now - 60, now - 60))
        os.utime(lean_dir / 'Mod/Stale.lean', (now, now))
        out = self.tool.build_target(['Mod.Fresh', 'Mod.Stale'], here=self.main, sync=False, dry_run=True)
        self.assertEqual(out['already_fresh'], ['Mod.Fresh'])
        self.assertEqual(out['to_build'], ['Mod.Stale'])
        self.assertEqual(out['max_slots'], 3)

    def test_prune_merged_dry_run_and_apply_protects_dirty_untracked_unmerged_and_protected(self):
        _, wt_clean = self.new('old-merged')
        _, wt_protected = self.new('hc-train-1')
        _, wt_untracked = self.new('has-untracked')
        _, wt_dirty = self.new('has-dirty')
        _, wt_unmerged = self.new('unmerged-wip')

        (wt_untracked / 'notes.tmp').write_text('keep untracked\n')
        (wt_dirty / 'a.txt').write_text('edited tracked file\n')
        (wt_unmerged / 'wip.txt').write_text('unmerged commit\n')
        self.git('add', 'wip.txt', cwd=wt_unmerged)
        self.git('commit', '-q', '-m', 'wip commit', cwd=wt_unmerged)

        # Default min_age_minutes=30 protects freshly created worktrees as too_recent.
        patched = dict(os.environ)
        os.environ.update(self.env)
        try:
            age_guarded = self.tool.prune_merged(here=self.main, min_age_minutes=30, apply=False)
            reasons = {rec['name']: rec['reason'] for rec in age_guarded['skipped']}
            self.assertEqual(age_guarded['eligible'], [])
            self.assertEqual(reasons['old-merged'], 'too_recent')

            dry = self.tool.prune_merged(here=self.main, min_age_minutes=0, apply=False)
            self.assertTrue(dry['dry_run'])
            self.assertEqual([r['name'] for r in dry['eligible']], ['old-merged'])
            self.assertEqual(dry['removed'], [])
            self.assertTrue(wt_clean.exists())
            dry_reasons = {rec['name']: rec['reason'] for rec in dry['skipped']}
            self.assertEqual(dry_reasons['hc-train-1'], 'protected')
            self.assertEqual(dry_reasons['has-untracked'], 'dirty_or_untracked')
            self.assertEqual(dry_reasons['has-dirty'], 'dirty_or_untracked')
            self.assertEqual(dry_reasons['unmerged-wip'], 'not_merged')

            applied = self.tool.prune_merged(here=self.main, min_age_minutes=0, apply=True)
            self.assertFalse(applied['dry_run'])
            self.assertEqual([r['name'] for r in applied['removed']], ['old-merged'])
            self.assertEqual(len(applied['salvaged_refs']), 1)
            salvage_ref = applied['salvaged_refs'][0]
            self.assertTrue(salvage_ref.startswith('refs/salvage/worktree-prune/old-merged-'))
            self.assertEqual(self.git('rev-parse', salvage_ref).strip(), self.second)
            self.assertFalse(wt_clean.exists())
            for kept in (wt_protected, wt_untracked, wt_dirty, wt_unmerged):
                self.assertTrue(kept.exists(), f'{kept} must remain intact')
        finally:
            os.environ.clear()
            os.environ.update(patched)


if __name__ == '__main__':
    unittest.main()
