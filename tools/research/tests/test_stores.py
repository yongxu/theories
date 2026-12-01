"""The record-store convention (tools/research/stores.py): which store a path is in, what strict skips, the owner check."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from tools.research import stores  # noqa: E402

PASSES = 'theories/becoming/results/wisdom/passes'


def git(root, *args, **kw):
    return subprocess.run(['git', '-C', root, '-c', 'user.name=t', '-c', 'user.email=t@t', *args],
                          check=True, capture_output=True, **kw)


def write(root, rel, text):
    p = Path(root, rel)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding='utf-8')


def commit(root, msg, *paths):
    git(root, 'add', '--', *paths)
    git(root, 'commit', '-q', '-m', msg)
    return git(root, 'rev-parse', 'HEAD').stdout.decode().strip()


class Declared(unittest.TestCase):
    def test_paths_find_their_store(self):
        self.assertEqual(stores.store_of(f'{PASSES}/r-wt-indian/sayings.jsonl').name, 'wisdom-passes')
        self.assertEqual(stores.store_of('theories/becoming/results/records/a-need-with-a-cap.json').name, 'results')
        self.assertEqual(stores.store_of('sources/15-codex-theory-conversations/x.md').name, 'filings')
        self.assertIsNone(stores.store_of('tools/research/gate.py'))

    def test_strict_skips_the_wisdom_store_and_never_the_records(self):
        skip = stores.strict_unread()
        self.assertIn(f'{PASSES}/*/**', skip)
        self.assertFalse(any('results/records' in g for g in skip))
        self.assertFalse(any(g.startswith('sources/') for g in skip))

    def test_verbatim_kinds_are_marked(self):
        self.assertTrue(stores.store_of(f'{PASSES}/r-x/sayings.jsonl').verbatim)
        self.assertTrue(stores.store_of('sources/15-codex-theory-conversations/x.md').verbatim)


class Owners(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        r = self.root = self.d.name
        git(r, 'init', '-q')
        for row, rid in (('WT', 'r-wt-a'), ('DT', 'r-dt-b')):
            write(r, f'{PASSES}/{rid}/read.json', json.dumps({'id': rid, 'owner': row}))
            write(r, f'{PASSES}/{rid}/sayings.jsonl', '{"id": "s-x-1"}\n')
        commit(r, 'Claim row WS: the store', PASSES)

    def tearDown(self):
        self.d.cleanup()

    def flags(self, rev):
        return stores.owner_flags(rev, self.root)

    def test_a_row_changing_another_rows_record_is_flagged(self):
        write(self.root, f'{PASSES}/r-dt-b/sayings.jsonl', '{"id": "s-x-1", "text": "changed"}\n')
        rev = commit(self.root, 'Row WT: a fix', f'{PASSES}/r-dt-b/sayings.jsonl')
        f = self.flags(rev)
        self.assertEqual(len(f), 1)
        self.assertIn('owned by row DT, changed under row WT', f[0][2])

    def test_a_pass_id_names_its_row_before_any_row_its_reader_text_mentions(self):
        write(self.root, f'{PASSES}/r-way-c/read.json',
              json.dumps({'id': 'r-way-c', 'reader': 'a session of row WAY, handed to row WS as one pass'}))
        self.assertEqual(stores.owner_of(f'{PASSES}/r-way-c/links.jsonl', self.root), 'WAY')

    def test_an_addition_is_never_flagged(self):
        write(self.root, f'{PASSES}/r-dt-b/terms.jsonl', '{"id": "t-x-1"}\n')
        self.assertEqual(self.flags(commit(self.root, 'Row WT: an addition', f'{PASSES}/r-dt-b/terms.jsonl')), [])

    def test_a_row_changing_its_own_record_is_not_flagged(self):
        write(self.root, f'{PASSES}/r-wt-a/sayings.jsonl', '{"id": "s-x-1", "text": "mine"}\n')
        self.assertEqual(self.flags(commit(self.root, 'Row WT: my fix', f'{PASSES}/r-wt-a/sayings.jsonl')), [])

    def test_no_row_in_the_subject_and_two_owners_is_flagged(self):
        write(self.root, f'{PASSES}/r-wt-a/sayings.jsonl', '{"id": "s-x-1", "text": "a"}\n')
        write(self.root, f'{PASSES}/r-dt-b/sayings.jsonl', '{"id": "s-x-1", "text": "b"}\n')
        rev = commit(self.root, 'A sweep', f'{PASSES}/r-wt-a/sayings.jsonl', f'{PASSES}/r-dt-b/sayings.jsonl')
        self.assertEqual(len(self.flags(rev)), 2)

    def test_a_reason_line_clears_the_flag(self):
        write(self.root, f'{PASSES}/r-dt-b/sayings.jsonl', '{"id": "s-x-1", "text": "asked"}\n')
        rev = commit(self.root, 'Row WT: a fix row DT asked for\n\nReason: row DT asked, 02:40 WIB', f'{PASSES}/r-dt-b/sayings.jsonl')
        self.assertEqual(self.flags(rev), [])

    def test_commit_refuses_a_path_in_no_store_and_another_owners_record(self):
        write(self.root, 'notes.txt', 'x')
        code, lines = stores.commit(['notes.txt'], 'Row WT: x', self.root, dry=True)
        self.assertEqual(code, 1)
        self.assertIn('in no declared store', lines[0])
        code, lines = stores.commit([f'{PASSES}/r-dt-b/sayings.jsonl'], 'Row WT: x', self.root, dry=True)
        self.assertEqual(code, 1)
        self.assertIn('owned by row DT', lines[0])
        code, _ = stores.commit([f'{PASSES}/r-wt-a/sayings.jsonl'], 'Row WT: x', self.root, dry=True)
        self.assertEqual(code, 0)

    def test_commit_takes_a_new_file_and_only_the_paths_named(self):
        git(self.root, 'config', 'user.name', 't')
        git(self.root, 'config', 'user.email', 't@t')
        new = f'{PASSES}/r-wt-a/terms.jsonl'
        write(self.root, new, '{"id": "t-x-1"}\n')
        write(self.root, f'{PASSES}/r-wt-a/links.jsonl', '{"saying": "s-other"}\n')   # new, not named: stays out
        code, lines = stores.commit([new], 'Row WT: x', self.root, dry=True)
        self.assertEqual((code, lines), (0, [f'would commit: {new} (new: {new})']))
        code, lines = stores.commit([new], 'Row WT: a new file', self.root)
        self.assertEqual(code, 0, lines)
        names = git(self.root, 'show', '--name-only', '--format=', 'HEAD').stdout.decode().split()
        self.assertEqual(names, [new])
        self.assertNotIn(f'{PASSES}/r-wt-a/links.jsonl', git(self.root, 'ls-files').stdout.decode())


if __name__ == '__main__':
    unittest.main()
