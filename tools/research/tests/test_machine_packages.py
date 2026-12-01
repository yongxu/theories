"""The packages tool (tools/machine/packages.py) on made-up packages in a temporary folder: a lock puts the zeros
back on the hash files Lake would rewrite and on nothing else, after it nothing in the folder can be written,
removed or replaced, git still reads each package as clean, and an unlock gives the owner's write back."""
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPOSITORY = Path(__file__).resolve().parents[3]
TOOL = REPOSITORY / 'tools/machine/packages.py'
PEOPLE = {'GIT_AUTHOR_NAME': 'Test', 'GIT_AUTHOR_EMAIL': 'test@example.invalid',
          'GIT_COMMITTER_NAME': 'Test', 'GIT_COMMITTER_EMAIL': 'test@example.invalid'}


@unittest.skipIf(os.geteuid() == 0, 'the superuser writes whatever the permissions say')
class Case(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.tmp = Path(temporary.name).resolve()
        self.addCleanup(temporary.cleanup)
        self.addCleanup(lambda: subprocess.run(['chmod', '-R', 'u+w', str(self.tmp)]))  # runs before the cleanup above
        spec = importlib.util.spec_from_file_location('machine_packages_under_test', TOOL)
        self.tool = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.tool)
        self.packages = self.tmp / 'packages'
        self.built = self.packages / self.tool.worktree.MATHLIB_BUILT
        self.lib = self.built.parent
        self.lib.mkdir(parents=True)
        self.built.write_bytes(b'olean')
        (self.lib / 'Init.olean.hash').write_text('04bdf6669c142c72')
        (self.lib / 'Short.ir.hash').write_text('687536021318021')
        (self.lib / 'Shorter.ilean.hash').write_text('89242335637068')
        (self.lib / 'Odd.hash').write_text('not a hash')
        (self.lib / 'Init.trace').write_text('{"depHash": "687536021318021"}')
        (self.packages / 'aesop').mkdir()
        (self.packages / 'aesop/Aesop.lean').write_text('-- aesop\n')

    def texts(self):
        return {p.name: p.read_text() for p in self.lib.iterdir() if p.suffix in ('.hash', '.trace')}


class LockTests(Case):
    def test_status_says_what_a_lock_would_settle_and_whether_it_is_locked(self):
        before = self.tool.status(self.packages, here=REPOSITORY)
        self.assertEqual((before['mathlib_whole'], before['locked'], before['hash_files_lake_would_rewrite']), (True, False, 2))
        self.tool.lock(self.packages)
        after = self.tool.status(self.packages, here=REPOSITORY)
        self.assertEqual((after['mathlib_whole'], after['locked'], after['hash_files_lake_would_rewrite']), (True, True, 0))

    def test_a_lock_puts_the_zeros_back_and_changes_no_other_file(self):
        out = self.tool.lock(self.packages)
        self.assertEqual(sorted(Path(p).name for p in out['hash_files_settled']), ['Short.ir.hash', 'Shorter.ilean.hash'])
        self.assertEqual(self.texts(), {'Init.olean.hash': '04bdf6669c142c72', 'Short.ir.hash': '0687536021318021',
                                        'Shorter.ilean.hash': '0089242335637068', 'Odd.hash': 'not a hash',
                                        'Init.trace': '{"depHash": "687536021318021"}'})

    def test_after_a_lock_nothing_there_is_written_removed_or_replaced(self):
        self.tool.lock(self.packages)
        with self.assertRaises(PermissionError):
            self.built.write_bytes(b'rebuilt')
        with self.assertRaises(PermissionError):
            (self.lib / 'New.olean').write_bytes(b'new')
        with self.assertRaises(PermissionError):
            self.built.unlink()
        shutil.rmtree(self.packages / 'mathlib', ignore_errors=True)  # what took the shared Mathlib on 30 November
        subprocess.run(['rm', '-rf', str(self.packages / 'aesop')], stderr=subprocess.DEVNULL)
        self.assertEqual(self.built.read_bytes(), b'olean')
        self.assertEqual((self.packages / 'aesop/Aesop.lean').read_text(), '-- aesop\n')

    def test_an_unlock_gives_the_write_back_and_a_second_lock_holds(self):
        self.tool.lock(self.packages)
        self.assertFalse(self.tool.unlock(self.packages)['locked'])
        self.built.write_bytes(b'repaired')
        (self.lib / 'Short.ir.hash').write_text('687536021318021')  # a repair leaves the short form again
        self.assertEqual(len(self.tool.lock(self.packages)['hash_files_settled']), 1)
        self.assertEqual(len(self.tool.lock(self.packages)['hash_files_settled']), 0)  # locked already: settles nothing, stays locked
        self.assertTrue(self.tool.is_locked(self.packages))

    def test_git_reads_a_locked_package_as_clean(self):
        env = {**{k: v for k, v in os.environ.items() if not k.startswith('GIT_')}, **PEOPLE,
               'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_CONFIG_NOSYSTEM': '1'}
        aesop = self.packages / 'aesop'
        for command in (('init', '-q'), ('add', '-A'), ('commit', '-q', '-m', 'first')):
            subprocess.run(['git', *command], cwd=aesop, env=env, check=True, stdout=subprocess.DEVNULL)
        out = self.tool.lock(self.packages)
        self.assertEqual(out['git_indexes_refreshed'], 1)
        said = subprocess.run(['git', 'status', '--porcelain'], cwd=aesop, env=env, stdout=subprocess.PIPE, text=True)
        self.assertEqual((said.returncode, said.stdout), (0, ''))
        self.assertFalse((aesop / '.git').stat().st_mode & 0o222)
        self.assertFalse((aesop / '.git/index').stat().st_mode & 0o222)

    def test_a_link_a_missing_folder_and_a_mathlib_not_whole_are_refused(self):
        os.symlink(self.packages, self.tmp / 'link')
        for bad in (self.tmp / 'link', self.tmp / 'absent'):
            with self.assertRaises(ValueError):
                self.tool.lock(bad)
            with self.assertRaises(ValueError):
                self.tool.unlock(bad)
        self.built.unlink()
        with self.assertRaises(ValueError):
            self.tool.lock(self.packages)
        self.assertFalse(self.tool.is_locked(self.packages))


if __name__ == '__main__':
    unittest.main()
