"""scratch_build.prune_scratch on made-up folders: it removes the scratch folders nothing has written for the given
hours, keeps the build's own folder and the ones written lately, and a negative number of hours removes none."""
import importlib.util
import os
from pathlib import Path
import tempfile
import time
import unittest

REPOSITORY = Path(__file__).resolve().parents[3]
SCRIPT = REPOSITORY / 'experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py'


class PruneScratchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location('scratch_build_under_test', SCRIPT)
        cls.scratch_build = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.scratch_build)

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve() / 'scratch'
        self.now = time.time()

    def folder(self, name, hours, inner_hours=None):
        path = self.root / name
        (path / 'Becoming').mkdir(parents=True)
        (path / 'Becoming' / 'M.olean').write_bytes(b'x')
        inner = hours if inner_hours is None else inner_hours
        os.utime(path / 'Becoming', (self.now - inner * 3600,) * 2)
        os.utime(path, (self.now - hours * 3600,) * 2)
        return path

    def left(self):
        return sorted(p.name for p in self.root.iterdir())

    def test_it_removes_what_was_not_written_for_the_hours_and_keeps_the_rest(self):
        own = self.folder('own-1', hours=40)
        self.folder('old-2', hours=30)
        self.folder('new-3', hours=2)
        self.folder('old-outside-written-inside-4', hours=30, inner_hours=1)
        (self.root / 'a-file').write_text('not a folder')
        os.utime(self.root / 'a-file', (self.now - 90 * 3600,) * 2)
        removed = self.scratch_build.prune_scratch(self.root, own, hours=12, now=self.now)
        self.assertEqual(removed, ['old-2'])
        self.assertEqual(self.left(), ['a-file', 'new-3', 'old-outside-written-inside-4', 'own-1'])

    def test_a_negative_number_of_hours_removes_none_and_a_missing_root_is_nothing(self):
        own = self.folder('own-1', hours=1)
        self.folder('old-2', hours=300)
        self.assertEqual(self.scratch_build.prune_scratch(self.root, own, hours=-1, now=self.now), [])
        self.assertEqual(self.left(), ['old-2', 'own-1'])
        self.assertEqual(self.scratch_build.prune_scratch(self.root / 'absent', own, hours=12, now=self.now), [])


if __name__ == '__main__':
    unittest.main()
