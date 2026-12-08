"""The work board as record stores and a view (tools/research/board.py, row NS stage 1): the split gives the page back
byte for byte, the cut-over commits exactly its files, the hooks keep the view current, and the per-file rules and the
owner check catch what one shared page could not."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO))
from tools.research import board, moves  # noqa: E402

PAGE = """# Work board

Why it exists.

## Rules

1. **Claim before proving.** Read [the workflow](RESULT-WORKFLOW.md).
4. **Edit only your own rows.** Update your row when ownership changes, or when the item lands or is dropped. Landed rows move to the history file in the landing commit; the open-claims table holds only open items.
5. **Landing queue.** Edit the board and other shared files in your own worktree: an uncommitted edit in the shared checkout blocks a fast-forward and is swept into the next commit of that file.

## Now

- **Integrator:** a session.
- **Queue:** AA landed (first). Earlier landed clauses are in the archive. Then, in the integrator's order: whichever is ready first. Current queue head: Open.
- **Main:** receipts.

## Open claims

Rows below.

| Item | Owner | State | Workspace | Needs → feeds |
|---|---|---|---|---|
| **AA: the first row** ([design](RESULT-WORKFLOW.md#no-such-heading)) | a | claimed | `x` | none |
| **BB: the second row** | b | claimed | `y` | [now](#now) |

<a id="落地队列--landing-queue"></a>
## Landing queue

See the Queue line.

## Batched precision pass, next edition

Nothing.

## Decisions pending Ren

None.
"""

ENV = {'GIT_AUTHOR_NAME': 't', 'GIT_AUTHOR_EMAIL': 't@t', 'GIT_COMMITTER_NAME': 't', 'GIT_COMMITTER_EMAIL': 't@t'}


def git(root, *args):
    return subprocess.run(['git', '-C', str(root), *args], check=True, capture_output=True, text=True).stdout


def write(root, rel, text):
    p = Path(root, rel)
    p.parent.mkdir(parents=True, exist_ok=True)
    if p.exists():
        p.chmod(0o644)
    p.write_text(text, encoding='utf-8')


def commit(root, message, *paths):
    git(root, 'add', '-A', '--', *paths)
    git(root, 'commit', '-q', '-m', message)
    return git(root, 'rev-parse', 'HEAD').strip()


class RoundTrip(unittest.TestCase):
    def test_split_and_view_give_the_page_back(self):
        files = board.split(PAGE)
        self.assertEqual(board.view(files=board.Mapping(files)), PAGE)
        self.assertEqual(sorted(p for p in files if p.startswith('rows/')), ['rows/AA.md', 'rows/BB.md'])
        self.assertEqual(board.parse(files['queue/00000000T000000Z-before-cutover.md'])[1], 'AA landed (first).\n')

    def test_a_held_head_is_its_own_clause(self):
        held = PAGE.replace('Current queue head: Open.', 'Current queue head: CC (landing now, ahead of the train).')
        files = board.split(held)
        self.assertEqual(board.parse(files['queue/00000000T000000Z-CC.md'])[0]['state'], 'head')
        self.assertEqual(board.view(files=board.Mapping(files)), held)

    def test_the_repository_board_round_trips(self):
        files = board.Files(REPO, 'HEAD')
        page = board.view(files=files) if files.exists() else git(REPO, 'show', f'HEAD:{board.BOARD}')
        self.assertEqual(board.view(files=board.Mapping(board.split(page))), page)


class InARepository(unittest.TestCase):
    """A small repository with the board page, the cut-over run in it, and its hooks writing the view."""

    def setUp(self):
        self.env = {k: os.environ.get(k) for k in ENV}
        os.environ.update(ENV)
        self.root = Path(tempfile.mkdtemp(prefix='board-'))
        git(self.root, 'init', '-q', '-b', 'main')
        for rel in ('tools/research/board.py', 'tools/research/stores.py', 'tools/research/__init__.py'):
            write(self.root, rel, (REPO / rel).read_text(encoding='utf-8'))
        write(self.root, board.BOARD, PAGE)
        write(self.root, '_process/RESULT-WORKFLOW.md', '# Workflow\n\n## Integration and concurrent sessions\n')
        self.before = commit(self.root, 'the page', '.')
        self.result = board.cutover('Row NS: the cut-over', root=self.root)

    def tearDown(self):
        for k, v in self.env.items():
            os.environ.pop(k) if v is None else os.environ.__setitem__(k, v)
        shutil.rmtree(self.root, ignore_errors=True)

    def view_text(self):
        return (self.root / board.BOARD).read_text(encoding='utf-8')

    def test_the_cutover_commits_its_files_untracks_the_page_and_writes_the_view(self):
        self.assertFalse(git(self.root, 'ls-files', '--', board.BOARD).strip())
        self.assertIn('/' + board.BOARD, (self.root / '.gitignore').read_text())
        self.assertFalse(git(self.root, 'status', '--porcelain').strip())
        expected = PAGE.replace('# Work board\n', '# Work board\n\n' + board.GENERATED + '\n', 1)
        for old, new in board.RULE_EDITS:
            expected = expected.replace(old, new)
        self.assertEqual(self.view_text(), expected)
        self.assertFalse(os.access(self.root / board.BOARD, os.W_OK))
        hooks = Path(git(self.root, 'rev-parse', '--path-format=absolute', '--git-path', 'hooks').strip())
        self.assertTrue(all(board.HOOK_LINE in (hooks / h).read_text() for h in board.HOOKS))
        self.assertEqual(board.check(self.before, root=self.root)['errors'], [])

    def test_a_hook_rewrites_the_view_after_a_commit(self):
        write(self.root, '_process/board/rows/CC.md', board.front({'item': 'CC', 'order': 3}) + '| **CC: a third row** | c | claimed | `z` | none |\n')
        commit(self.root, 'Claim row CC: a third row', '_process/board/rows/CC.md')
        self.assertIn('| **CC: a third row** |', self.view_text().split('<a id=')[0].split('| **BB')[1])
        self.assertEqual(board.check(self.before, root=self.root)['errors'], [])

    def test_a_commit_that_changes_another_rows_file_is_flagged(self):
        base = git(self.root, 'rev-parse', 'HEAD').strip()
        path = '_process/board/rows/BB.md'
        write(self.root, path, (self.root / path).read_text().replace('claimed', 'landed'))
        commit(self.root, 'Row AA: also touched BB', path)
        errors = board.check(base, root=self.root)['errors']
        self.assertTrue(any('owned by row BB, changed under row AA' in e for e in errors), errors)

    def test_a_deleted_row_or_clause_and_a_changed_landed_clause_fail(self):
        base = git(self.root, 'rev-parse', 'HEAD').strip()
        clause = next(p for p in (self.root / '_process/board/queue').glob('*.md'))
        write(self.root, str(clause.relative_to(self.root)), clause.read_text().replace('first', 'second'))
        (self.root / '_process/board/rows/BB.md').unlink()
        commit(self.root, 'Row BB: dropped', '_process/board')
        errors = board.check(base, root=self.root)['errors']
        self.assertTrue(any('was deleted; a row leaves only by moving to closed/' in e for e in errors), errors)
        self.assertTrue(any('a landed clause never changes' in e for e in errors), errors)

    def test_a_row_moved_to_closed_passes(self):
        base = git(self.root, 'rev-parse', 'HEAD').strip()
        git(self.root, 'mv', '_process/board/rows/BB.md', '_process/board/closed/BB.md')
        git(self.root, 'commit', '-q', '-m', 'Row BB: landed, moved to closed/')
        self.assertEqual(board.check(base, root=self.root)['errors'], [])
        self.assertNotIn('**BB:', self.view_text())

    def test_a_new_clause_must_sort_after_the_base_and_a_held_head_holds_board_commits(self):
        base = git(self.root, 'rev-parse', 'HEAD').strip()
        write(self.root, '_process/board/queue/00000000T000001Z-CC.md', board.front({'item': 'CC', 'state': 'waiting'}) + 'CC waits.\n')
        commit(self.root, 'Row CC: waiting', '_process/board/queue')
        self.assertTrue(any('sorts after every clause' in e for e in board.check(base, root=self.root)['errors']))
        git(self.root, 'reset', '-q', '--hard', base)
        write(self.root, '_process/board/queue/29991231T235959Z-CC.md', board.front({'item': 'CC', 'state': 'head'}) + 'CC (landing now)\n')
        held = commit(self.root, 'Row CC: at the head of the queue', '_process/board/queue')
        self.assertIn('Current queue head: CC (landing now).', self.view_text())
        write(self.root, '_process/board/rows/AA.md', (self.root / '_process/board/rows/AA.md').read_text().replace('claimed', 'claimed, edited'))
        commit(self.root, 'Row AA: a board line under the head', '_process/board/rows/AA.md')
        # Stage 3: a row line under a held head goes in when it makes the lander redo nothing heavy ...
        self.assertEqual(board.check(held, root=self.root, reach=lambda base, root: [])['errors'], [])
        # ... and waits for a gap when it reaches strict or a writing step.
        errors = board.check(held, root=self.root, reach=lambda base, root: ['strict', 'render'])['errors']
        self.assertTrue(any('a clause holds the head, and this change reaches strict, render' in e for e in errors), errors)

    def test_an_edit_made_to_the_view_is_moved_aside_not_lost(self):
        target = self.root / board.BOARD
        target.chmod(0o644)
        target.write_text(self.view_text() + 'an old habit\n', encoding='utf-8')
        result = board.write_view(self.root, quiet=True)
        self.assertTrue(result['moved_aside'])
        self.assertTrue((self.root / result['moved_aside']).read_text().endswith('an old habit\n'))
        self.assertNotIn('an old habit', self.view_text())

    def test_absorb_takes_only_the_named_row_from_an_old_page(self):
        old = PAGE.replace('| a | claimed |', '| a | claimed, then edited on a branch |').replace('| b | claimed |', '| b | other |')
        self.assertTrue(board.absorb(old, 'AA', root=self.root)['changed'])
        self.assertIn('then edited on a branch', (self.root / '_process/board/rows/AA.md').read_text())
        self.assertNotIn('other', (self.root / '_process/board/rows/BB.md').read_text())

    def test_links_are_checked_on_the_assembled_page_not_the_files(self):
        result = moves.check_links(self.root)
        broken = [(b['file'], b['target']) for b in result['list']]
        self.assertNotIn('_process/board/rows/AA.md', [f for f, _ in broken])
        self.assertIn((board.BOARD, 'RESULT-WORKFLOW.md#no-such-heading'), broken)  # resolved from _process/
        write(self.root, '_process/board/rows/AA.md',
              (self.root / '_process/board/rows/AA.md').read_text().replace('#no-such-heading', '#integration-and-concurrent-sessions'))
        broken = [(b['file'], b['target']) for b in moves.check_links(self.root)['list']]
        self.assertEqual(broken, [], broken)

    def test_revision_files_batch_read_matches_git_show(self):
        files = board.Files(self.root, 'HEAD')
        self.assertTrue(files.paths)
        for rel in files.paths:
            expected = git(self.root, 'show', f'HEAD:{board.FOLDER}/{rel}')
            self.assertEqual(files.read(rel), expected)
        self.assertIsNotNone(files._cache)

    def test_tracked_workboard_snapshot_passes_check_and_hooks_do_not_dirty_it(self):
        base = git(self.root, 'rev-parse', 'HEAD').strip()
        write(self.root, '.gitignore', '')
        git(self.root, 'add', '-f', '.gitignore', board.BOARD)
        git(self.root, 'commit', '-q', '-m', 'Track slim workboard snapshot')
        self.assertEqual(board.check(base, root=self.root)['errors'], [])
        # Editing and committing a row triggers the post-commit hook (`view --quiet`),
        # which must not dirty the tracked snapshot.
        write(self.root, '_process/board/rows/AA.md',
              (self.root / '_process/board/rows/AA.md').read_text().replace('claimed', 'working'))
        commit(self.root, 'Row AA: update state', '_process/board/rows/AA.md')
        self.assertEqual(git(self.root, 'status', '--porcelain'), '')
        self.assertEqual(board.check(base, root=self.root)['errors'], [])
        # Explicit `write_view(quiet=False)` refreshes the tracked snapshot cleanly.
        res = board.write_view(self.root, quiet=False)
        self.assertTrue(res['written'])
        self.assertIn('working', self.view_text())


if __name__ == '__main__':
    unittest.main()
