"""The landing gate (gate.py) against what it promises, on throwaway repositories. A landing runs the checks its
changed paths reach, and a path outside every area reaches all of them; a rule naming what the tree lacks stops the
gate. A pass is kept for a clean tree after exit 0, under its check, environment and checker code, and reused on the
same tree or across an ancestor whose diff reaches nothing the check reads, never across a commit that does not
descend from it. Heavy runs queue for the machine's slots and a twin is refused; a heavy check takes a slot of its
own kind, a run does several checks at once, and one that fails beside others counts only as it does alone. A
run waits for the machine's headroom before it takes a slot and is refused if none comes. The gate's own checks
guard the
board's Queue line and the freezes, and `restated` lists the live lines linking a home section or record the change
rewrote. A test marked expectedFailure names a place where gate.py breaks that promise; it is left for its owner."""
import functools
import hashlib
import io
import json
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

from tools.research import gate, paths, registry

REPOSITORY = Path(gate.__file__).resolve().parents[2]
PEOPLE = {'GIT_AUTHOR_NAME': 'Test', 'GIT_AUTHOR_EMAIL': 'test@example.invalid',
          'GIT_COMMITTER_NAME': 'Test', 'GIT_COMMITTER_EMAIL': 'test@example.invalid'}
CONFIG = {'record_directories': ['theories/becoming/results/records']}
CACHED = ('files_at', 'manifests', 'pins', 'frozen_paths', 'quoted_paths', 'timed_paths', 'registry_sources',
          'draft_paths', 'review_reads', 'proof_uses_sources', '_direct_tool_imports', 'research_tool_deps')
PROBE = 'experiments/probe.py'


def clear_caches():
    """gate caches what it reads of a tree; a test moves HEAD and changes repository, so it clears them each time."""
    for name in CACHED:
        cached = getattr(gate, name, None)
        if hasattr(cached, 'cache_clear'):
            cached.cache_clear()


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def three(command=lambda name: (sys.executable, '-c', 'pass')):
    """Two checks reading one area each, and one reading every Markdown page that any addition or deletion reaches."""
    return (gate.Check('drafts', command('drafts'), ('drafts/**',)),
            gate.Check('tools', command('tools'), ('tools/**',)),
            gate.Check('pages', command('pages'), ('**/*.md',), added=True))


def strict(command=(sys.executable, '-c', 'pass')):
    """A check shaped like the strict one: every path, except modifications of the tests and of a board whose
    headings stay; the render follows it."""
    return gate.Check('strict', command, ('**',), added=True, unread=('tools/research/tests/**',),
                      unread_when=((gate.BOARD, 'same_headings'),))


TEST_FILE = 'tools/research/tests/test_x.py'
SMALL_BOARD = '# Board\n\n## Now\n\nA row.\n'


class Repo:
    """A throwaway repository whose first commit, on main, holds `files` ({path: text}; None deletes a path)."""

    def __init__(self, root: Path, files: dict):
        self.root = root
        root.mkdir()
        self.git('init', '-q', '-b', 'main')
        self.commit(files, 'base')

    def git(self, *args):
        try:
            return subprocess.run(['git', *args], cwd=self.root, check=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True).stdout
        finally:
            clear_caches()

    def write(self, files):
        for name, body in files.items():
            p = self.root / name
            if body is None:
                p.unlink()
            else:
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body)
        clear_caches()

    def commit(self, files, message='step'):
        self.write(files)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', message)
        return self.head()

    def head(self):
        return self.git('rev-parse', 'HEAD').strip()

    def tree(self, rev='HEAD'):
        return self.git('rev-parse', rev + '^{tree}').strip()

    def short(self, rev):
        return self.git('rev-parse', '--short', rev).strip()

    def branch(self, name, start='main'):
        self.git('checkout', '-q', '-b', name, start)

    def descends(self, rev):
        return subprocess.run(['git', 'merge-base', '--is-ancestor', rev, 'HEAD'], cwd=self.root).returncode == 0


class GateCase(unittest.TestCase):
    """Each test has its own repository on branch `work` off main, its own gate directory and git configuration, and
    the module pointed at them; nothing is written under the real repository or its git directory."""
    FILES = {'drafts/a.md': '# A\n', 'drafts/b.md': '# B\n', 'drafts/名 b.md': '# 名\n', 'tools/x.py': 'x = 1\n',
             'README.txt': 'top\n', 'experiments/data.csv': '1\n', 'newarea/f.txt': 'f\n', TEST_FILE: 'pass\n',
             PROBE: "import os\nopen(os.environ['PROBE_NOTE'], 'a').write('x')\n"}

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.tmp = Path(temporary.name).resolve()
        (self.tmp / 'gitconfig').write_text('')
        env = {k: v for k, v in os.environ.items() if not k.startswith(('GIT_', 'GATE_'))}
        env.update(PEOPLE, GIT_CONFIG_GLOBAL=str(self.tmp / 'gitconfig'), GIT_CONFIG_NOSYSTEM='1',
                   GATE_DIR=str(self.tmp / 'gate'), GATE_SLOTS='2', GATE_CHECK_SLOTS='4', GATE_IN_SHARED_CHECKOUT='1',
                   GATE_JOBS='1',  # one check at a time, in order, unless a test asks for more
                   GATE_HEADROOM='off',  # this machine's disk and swap are not the tests' subject, unless one asks
                   PROBE_NOTE=str(self.tmp / 'ran-probe'))
        self.patch(mock.patch.dict(os.environ, env, clear=True))
        clear_caches()
        self.addCleanup(clear_caches)
        self.repo = Repo(self.tmp / 'repo', self.FILES)
        self.repo.branch('work')
        root = self.repo.root
        self.patch(mock.patch.object(gate, 'ROOT', root))
        self.patch(mock.patch.object(paths, 'role', lambda p: paths.Classifier(settings=CONFIG, root=root).role(p)))
        # gate reads history through the registry (a frozen file's earlier versions), so it reads this repository too
        self.patch(mock.patch.object(registry, 'ROOT', root))
        self.patch(mock.patch.object(registry, 'VERSION_CACHE', self.tmp / 'versions.json'))
        self.patch(mock.patch.dict(registry._versions, clear=True))

    def patch(self, patcher):
        patcher.start()
        self.addCleanup(patcher.stop)

    def on_main(self, files):
        """Move main (as a commit made there outside this landing would), and start `work` again from it."""
        self.repo.git('checkout', '-q', 'main')
        self.repo.commit(files, 'on main')
        self.fresh()

    def fresh(self):
        self.repo.git('checkout', '-q', '-B', 'work', 'main')

    def counting(self, name, code=0):
        """A command that notes each run in a file outside the repository, then exits with `code`."""
        note = self.tmp / f'ran-{name}'
        return (sys.executable, '-c', f'import sys; open({str(note)!r}, "a").write("x"); sys.exit({code})')

    def runs(self, name):
        note = self.tmp / f'ran-{name}'
        return len(note.read_text()) if note.exists() else 0

    def gate_run(self, **kw):
        kw.setdefault('checks', three(self.counting))
        return gate.run('main', **kw)

    @staticmethod
    def status(out):
        return {n: r['status'] for n, r in out['results'].items()}

    def kept(self, name):
        return [json.loads(p.read_text()) for p in (self.tmp / 'gate' / 'passes').glob(f'{name}-*/*.json')]


class SelectionTests(GateCase):
    def selected(self, checks=None):
        return set(gate.plan('main', checks=checks or three())['selected'])

    def test_a_check_is_selected_only_by_a_path_it_reads(self):
        self.repo.commit({'tools/x.py': 'x = 2\n'})
        plan = gate.plan('main', checks=three())
        self.assertEqual(set(plan['selected']), {'tools'})
        self.assertEqual(plan['selected']['tools']['paths'], ['tools/x.py'])
        self.assertEqual(sorted(plan['skipped']), ['drafts', 'pages'])

    def test_a_changed_page_selects_each_check_reading_it(self):
        self.repo.commit({'drafts/名 b.md': '# 名, changed\n'})
        plan = gate.plan('main', checks=three())
        self.assertEqual(set(plan['selected']), {'drafts', 'pages'})
        self.assertEqual(plan['selected']['pages']['paths'], ['drafts/名 b.md'])

    def test_a_literal_read_is_reached_by_that_path_alone(self):
        one = (gate.Check('one', (sys.executable, '-c', 'pass'), ('drafts/a.md',)),)
        self.repo.commit({'drafts/b.md': '# B, changed\n'})
        self.assertEqual(self.selected(one), set())
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(self.selected(one), {'one'})

    def test_an_added_or_deleted_path_reaches_the_checks_marked_added(self):
        self.repo.commit({'experiments/new.csv': '2\n'}, 'add a file no check reads')
        self.assertEqual(self.selected(), {'pages'})
        self.repo.branch('deleting')
        self.repo.commit({'tools/x.py': None}, 'delete')
        self.assertEqual(self.selected(), {'tools', 'pages'})
        self.repo.branch('modifying')
        self.repo.commit({'experiments/data.csv': '2\n'}, 'modify a file no check reads')
        self.assertEqual(self.selected(), set())

    def test_a_path_outside_every_area_selects_every_check(self):
        self.repo.commit({'newarea/f.txt': 'g\n'})  # modified, not added: only its being unplaced can select
        plan = gate.plan('main', checks=three())
        self.assertEqual(set(plan['selected']), {'drafts', 'tools', 'pages'})
        self.assertEqual(plan['unplaced'], ['newarea/f.txt'])
        self.assertEqual([s['step'] for s in plan['before_the_gate']], ['core run', 'shared laws'])  # no strict check to render for
        plan = gate.plan('main', checks=three() + (strict(),))
        self.assertEqual(set(plan['selected']), {'drafts', 'tools', 'pages', 'strict'})
        self.assertEqual([s['step'] for s in plan['before_the_gate']], ['core run', 'shared laws', 'render'])

    def test_a_top_level_file_is_placed(self):
        self.repo.commit({'README.txt': 'changed\n'})
        plan = gate.plan('main', checks=three())
        self.assertEqual((plan['unplaced'], plan['selected']), ([], {}))

    def test_the_steps_before_the_gate_are_listed_when_reached_and_run_in_a_slot(self):
        def steps():
            return [s['step'] for s in gate.plan('main', checks=three() + (strict(),))['before_the_gate']]
        self.assertEqual(steps(), [])
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(steps(), ['render'])  # the render follows the strict check
        self.repo.commit({gate.BECOMING + '/Becoming/New.lean': 'theorem t : True := trivial\n'})
        self.assertEqual(steps(), ['core run', 'shared laws', 'render'])  # the shared laws follow a change to the Lean
        self.fresh()
        self.repo.commit({TEST_FILE: 'pass  # changed\n'})  # a modification the strict check never reads
        self.assertEqual(steps(), [])
        self.assertTrue(all('gate.py hold -- ' in s.command for s in gate.STEPS))

    def test_a_modification_the_check_never_reads_does_not_select_it(self):
        self.repo.commit({TEST_FILE: 'pass  # changed\n'})
        self.assertEqual(self.selected((strict(),)), set())
        self.fresh()
        self.repo.commit({'tools/research/tests/test_new.py': 'pass\n'})  # an addition it reads
        self.assertEqual(self.selected((strict(),)), {'strict'})

    def test_an_addition_or_deletion_in_a_store_strict_skips_does_not_reach_it(self):
        # Row NS stage 3: a claim (a new row file), a row moved to closed/ and a new filing of Ren's words reach nothing
        # strict compares, so they need not wait for a gap; a changed filing, an added record and an added test do.
        skips = gate.Check('strict', (sys.executable, '-c', 'pass'), ('**',), added=True,
                           unread_added=('_process/board/rows/*.md', '_process/board/closed/*.md', 'sources/15-*/*.md'),
                           unread_deleted=('_process/board/rows/*.md',))
        self.on_main({'_process/board/rows/AA.md': 'a\n', 'sources/15-x/old.md': '# Old\n'})
        self.repo.commit({'_process/board/rows/BB.md': 'b\n', 'sources/15-x/new.md': '# New\n'})
        self.assertEqual(self.selected((skips,)), set())
        self.fresh()
        self.repo.commit({'_process/board/rows/AA.md': None, '_process/board/closed/AA.md': 'a\n'})
        self.assertEqual(self.selected((skips,)), set())
        for change in ({'sources/15-x/old.md': '# Old, changed\n'}, {'sources/15-x/old.md': None},
                       {'theories/new.json': '{}\n'}):
            self.fresh()
            self.repo.commit(change)
            self.assertEqual(self.selected((skips,)), {'strict'}, change)
        self.assertEqual(gate.BY_NAME['strict'].unread_added, gate.stores.strict_unread_added())
        self.assertIn('sources/15-*/*.md', gate.BY_NAME['strict'].unread_added)
        self.assertNotIn('sources/15-*/*.md', gate.BY_NAME['strict'].unread_deleted)

    def test_a_board_change_that_keeps_its_headings_is_not_read_by_the_strict_check(self):
        self.on_main({gate.BOARD: SMALL_BOARD})
        self.repo.commit({gate.BOARD: SMALL_BOARD.replace('A row.', 'A row, changed.')})
        self.assertEqual(self.selected((strict(),)), set())
        self.fresh()
        self.repo.commit({gate.BOARD: SMALL_BOARD.replace('## Now', '## Later')})
        self.assertEqual(self.selected((strict(),)), {'strict'})

    def test_an_optional_read_watches_for_a_path_that_may_appear(self):
        optional = (gate.Check('optional', (sys.executable, '-c', 'pass'), ('?drafts/maybe.md',)),)
        self.assertEqual(gate.plan('main', checks=optional)['stale_rules'], [])
        self.repo.commit({'drafts/maybe.md': 'here\n'})
        self.assertEqual(self.selected(optional), {'optional'})

    def test_the_landing_is_its_own_changes_from_the_merge_base(self):
        self.repo.git('checkout', '-q', 'main')
        self.repo.commit({'tools/x.py': 'x = 3\n'}, 'main moves')
        self.repo.git('checkout', '-q', 'work')
        self.repo.commit({'drafts/a.md': '# A, changed\n'}, 'the landing')
        self.assertEqual(self.selected(), {'drafts', 'pages'})

    def test_a_board_only_change_is_marked(self):
        self.repo.commit({gate.BOARD: 'a board\n'})
        self.assertTrue(gate.plan('main', checks=three())['board_only'])
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertFalse(gate.plan('main', checks=three())['board_only'])

    def test_a_dossiers_quotations_are_read(self):
        self.on_main({gate.REVIEW + '/D.md': 'Quote [experiments/data.csv]: "1"\n引〔drafts/b.md〕：「too」\nSource [MJ-S-001]: "a unit, not a file"\n'})
        quoting = (gate.Check('quotes', (sys.executable, '-c', 'pass'), (), derived='quoted_paths'),)
        for path, reached in (('experiments/data.csv', True), ('drafts/b.md', True), ('drafts/a.md', False)):
            with self.subTest(path):
                self.fresh()
                self.repo.commit({path: 'changed\n'})
                self.assertEqual(self.selected(quoting), {'quotes'} if reached else set())

    def test_a_rule_naming_what_the_tree_lacks_stops_the_gate(self):
        stale = (gate.Check('literal', (sys.executable, '-c', 'pass'), ('drafts/missing.md',)),
                 gate.Check('glob', (sys.executable, '-c', 'pass'), ('nowhere/**',)),
                 gate.Check('script', (sys.executable, '-B', 'experiments/gone.py'), ('drafts/**',)))
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        found = gate.plan('main', checks=stale)['stale_rules']
        self.assertEqual([s.split(':')[0] for s in found], ['literal', 'glob', 'script'], found)
        code, out = gate.run('main', checks=stale)
        self.assertEqual(code, 1)
        self.assertNotIn('results', out)
        self.assertEqual(out['errors'][1:], found)

    def test_a_pattern_argument_is_not_a_script(self):
        suite = gate.Check('suite', (sys.executable, '-B', '-m', 'unittest', 'discover', '-s', 'drafts', '-p', 'test_*.py'),
                           ('drafts/**',))
        self.assertIsNone(gate.script_of(suite))
        self.assertEqual(gate.script_of(gate.Check('probe', (sys.executable, '-B', PROBE), ('drafts/**',))), PROBE)
        self.assertEqual(gate.plan('main', checks=(suite,))['stale_rules'], [])

    def test_a_change_to_a_checks_own_script_selects_it(self):
        # Bug: selection (gate.py reached(), lines 346-351) reads only `reads`, while code_hash (line 404) admits the
        # check's script and tools/research as inputs of its result. A landing that changes only a checker is
        # therefore never checked by it: in the real table, a change to tools/research/gate.py selects neither
        # `board` nor `frozen`, whose commands are gate.py. The pass key keeps a stale pass from being reused; it does
        # not make the changed checker run.
        self.repo.commit({PROBE: 'raise SystemExit(1)\n'})
        probe = (gate.Check('probe', (sys.executable, '-B', PROBE), ('drafts/**',)),)
        self.assertEqual(self.selected(probe), {'probe'})

    def test_a_train_names_the_landings_whose_change_reaches_each_check(self):
        # Bug: plan(train=...) (gate.py line 393) diffs each branch from base_commit(b), the merge base of b and HEAD.
        # On the train's merged commit every landing is an ancestor of HEAD, so that merge base is b itself, the diff
        # is empty and every `landings` list is empty. It should diff from the merge base of `base` and b.
        self.repo.branch('t1')
        self.repo.commit({'drafts/a.md': '# A, by t1\n'}, 't1')
        self.repo.branch('t2')
        self.repo.commit({'tools/x.py': 'x = 9\n'}, 't2')
        self.repo.branch('train')
        self.repo.git('merge', '-q', '--no-ff', '-m', 'the train', 't1', 't2')
        selected = gate.plan('main', checks=three(), train=['t1', 't2'])['selected']
        self.assertEqual({n: s['landings'] for n, s in selected.items()},
                         {'drafts': ['t1'], 'tools': ['t2'], 'pages': ['t1']})


class PassTests(GateCase):
    def test_a_pass_is_kept_and_reused_on_the_same_tree(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        code, out = self.gate_run()
        self.assertEqual(code, 0, out)
        self.assertEqual(self.status(out), {'drafts': 'passed', 'pages': 'passed'})
        [entry] = self.kept('drafts')
        self.assertEqual((entry['tree'], entry['commit']), (self.repo.tree(), self.repo.head()))
        code, out = self.gate_run()
        self.assertEqual(code, 0, out)
        self.assertEqual(self.status(out), {'drafts': 'reused', 'pages': 'reused'})
        self.assertEqual(out['results']['drafts']['from'], self.repo.tree()[:12])
        self.assertEqual((self.runs('drafts'), self.runs('pages'), self.runs('tools')), (1, 1, 0))

    def test_a_pass_is_reused_on_the_same_tree_under_a_descendant(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.gate_run()
        self.repo.git('commit', '-q', '--allow-empty', '-m', 'the same tree, one commit on')
        code, out = self.gate_run()
        self.assertEqual(self.status(out), {'drafts': 'reused', 'pages': 'reused'})
        self.assertEqual(out['results']['drafts']['from'], self.repo.tree()[:12])

    def test_a_pass_is_not_reused_on_the_same_tree_under_a_commit_that_does_not_descend_from_it(self):
        # The drift check reads history, so the same tree under another history is not the same input.
        first = self.repo.commit({'drafts/a.md': '# A, changed\n'}, 'on work')
        self.gate_run()
        self.repo.branch('other')
        self.repo.commit({'drafts/a.md': '# A, changed\n'}, 'the same change, another commit')
        self.assertEqual(self.repo.tree(), self.repo.tree(first))
        self.assertFalse(self.repo.descends(first))
        code, out = self.gate_run()
        self.assertEqual(self.status(out), {'drafts': 'passed', 'pages': 'passed'})
        self.assertEqual(self.runs('drafts'), 2)

    def test_a_pass_is_reused_across_a_modification_the_check_never_reads(self):
        self.on_main({gate.BOARD: SMALL_BOARD})
        checks = (strict(self.counting('strict')),)
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(self.status(self.gate_run(checks=checks)[1]), {'strict': 'passed'})
        self.repo.commit({gate.BOARD: SMALL_BOARD.replace('A row.', 'A row, changed.')})
        self.assertEqual(self.status(self.gate_run(checks=checks)[1]), {'strict': 'reused'})
        self.repo.commit({gate.BOARD: SMALL_BOARD.replace('## Now', '## Later')})
        self.assertEqual(self.status(self.gate_run(checks=checks)[1]), {'strict': 'passed'})
        self.assertEqual(self.runs('strict'), 2)

    def test_an_ignored_lean_file_makes_the_tree_dirty(self):
        self.repo.commit({'.gitignore': 'ignored/\n.lake/\n', 'drafts/a.md': '# A, changed\n'})
        self.repo.write({'experiments/ignored/A.lean': 'x\n', 'experiments/.lake/B.lean': 'x\n'})
        code, out = self.gate_run()
        self.assertEqual(code, 1, out)
        self.assertIn('!! experiments/ignored/A.lean', out['errors'])
        self.assertFalse(any('.lake' in e for e in out['errors']), out)
        self.assertEqual(self.runs('drafts'), 0)

    def test_a_pass_is_reused_across_an_ancestor_whose_diff_reaches_nothing_the_check_reads(self):
        passed = self.repo.commit({'drafts/a.md': '# A, changed\n'}, 'drafts')
        self.gate_run()
        self.repo.commit({'tools/x.py': 'x = 2\n'}, 'tools')
        code, out = self.gate_run()
        self.assertEqual(code, 0, out)
        self.assertEqual(self.status(out), {'drafts': 'reused', 'pages': 'reused', 'tools': 'passed'})
        self.assertEqual(out['results']['drafts']['from'], self.repo.short(passed))
        self.assertEqual((self.runs('drafts'), self.runs('pages'), self.runs('tools')), (1, 1, 1))

    def test_a_pass_is_not_reused_when_the_diff_from_it_reaches_the_check(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.gate_run()
        self.repo.commit({'drafts/b.md': '# B, changed\n'})
        code, out = self.gate_run()
        self.assertEqual(self.status(out), {'drafts': 'passed', 'pages': 'passed'})
        self.assertEqual((self.runs('drafts'), self.runs('pages')), (2, 2))

    def test_shared_python_fixture_edits_invalidate_research_passes(self):
        check = gate.Check('test:test_x', self.counting('research'), (TEST_FILE,))
        env = gate.environment(check)
        sibling = f'{gate.TEST_DIR}/test_unrelated.py'
        helper = f'{gate.TEST_DIR}/json.py'
        moved = f'{gate.TEST_DIR}/json_fixture.py'
        self.repo.commit({sibling: 'value = 1\n'})
        gate.keep(check, env, 0, (self.repo.tree(), self.repo.head()))
        self.repo.commit({sibling: 'value = 2\n'})
        self.assertIsNotNone(gate.reusable(check, env))

        for edit in ({helper: 'value = 1\n'}, {helper: 'value = 2\n'},
                     {helper: None, moved: 'value = 2\n'}, {moved: None, sibling: 'value = 3\n'}):
            with self.subTest(edit=edit):
                self.repo.commit(edit)
                self.assertIsNone(gate.reusable(check, env, limit=1))
                gate.keep(check, env, 0, (self.repo.tree(), self.repo.head()))

    def test_an_added_or_deleted_path_reaches_an_added_check_across_an_ancestor(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.gate_run()
        self.repo.commit({'experiments/new.csv': '2\n'})
        self.assertEqual(self.status(self.gate_run()[1]), {'drafts': 'reused', 'pages': 'passed'})
        self.repo.commit({'experiments/data.csv': None})
        self.assertEqual(self.status(self.gate_run()[1]), {'drafts': 'reused', 'pages': 'passed'})
        self.repo.commit({'experiments/new.csv': '3\n'})  # a modification of a path pages does not read
        self.assertEqual(self.status(self.gate_run()[1]), {'drafts': 'reused', 'pages': 'reused'})
        self.assertEqual((self.runs('drafts'), self.runs('pages')), (1, 3))

    def test_a_path_outside_every_area_reaches_every_kept_pass(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.gate_run()
        self.repo.commit({'newarea/f.txt': 'g\n'})
        self.assertEqual(self.status(self.gate_run()[1]), {'drafts': 'passed', 'pages': 'passed', 'tools': 'passed'})

    def test_a_pass_is_not_reused_for_a_commit_that_does_not_descend_from_it(self):
        passed = self.repo.commit({'drafts/a.md': '# A, changed\n'}, 'drafts on work')
        self.gate_run()
        self.repo.branch('other')
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'}, 'the same drafts, and tools')
        # As in the ancestor case, the diff from the passed commit reaches only tools; only the ancestry differs.
        self.assertEqual(self.repo.git('diff', '--name-only', passed, 'HEAD').split(), ['tools/x.py'])
        self.assertFalse(self.repo.descends(passed))
        code, out = self.gate_run()
        self.assertEqual(self.status(out), {'drafts': 'passed', 'pages': 'passed', 'tools': 'passed'})
        self.assertEqual((self.runs('drafts'), self.runs('pages')), (2, 2))

    def test_a_pass_does_not_outlive_a_change_to_the_research_tools(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.gate_run()
        self.repo.commit({'tools/research/helper.py': 'y = 1\n'})  # nothing drafts reads
        self.assertEqual(self.status(self.gate_run()[1])['drafts'], 'passed')
        self.assertEqual(self.runs('drafts'), 2)

    def test_a_pass_does_not_outlive_a_change_to_its_script(self):
        probe = (gate.Check('probe', (sys.executable, '-B', PROBE), ('drafts/**',)),)
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(self.status(self.gate_run(checks=probe)[1]), {'probe': 'passed'})
        self.repo.commit({'experiments/data.csv': '2\n'})  # neither what it reads nor its script
        self.assertEqual(self.status(self.gate_run(checks=probe)[1]), {'probe': 'reused'})
        self.repo.commit({PROBE: self.FILES[PROBE] + '# changed\n'})
        self.assertEqual(self.status(self.gate_run(checks=probe)[1]), {'probe': 'passed'})
        self.assertEqual(self.runs('probe'), 2)

    def test_a_failing_command_keeps_no_pass(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        failing = (gate.Check('drafts', self.counting('drafts', code=3), ('drafts/**',)),)
        code, out = self.gate_run(checks=failing)
        self.assertEqual((code, out['failed']), (1, ['drafts']))
        self.assertEqual((out['results']['drafts']['status'], out['results']['drafts']['exit']), ('failed', 3))
        self.assertEqual(self.kept('drafts'), [])
        code, out = self.gate_run(checks=failing)
        self.assertEqual(self.status(out), {'drafts': 'failed'})
        self.assertEqual(self.runs('drafts'), 2)

    def test_a_dirty_tree_refuses_to_run_and_keeps_nothing(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        for name, body in (('drafts/untracked.md', 'new\n'), ('drafts/b.md', '# B, uncommitted\n')):
            with self.subTest(name):
                self.repo.write({name: body})
                code, out = self.gate_run()
                self.assertEqual(code, 1)
                self.assertIn('uncommitted or untracked', out['errors'][0])
                self.assertTrue(any(name in e for e in out['errors'][1:]), out)
                self.assertNotIn('results', out)
                if name.endswith('untracked.md'):
                    self.repo.write({name: None})
                self.repo.git('checkout', '-q', '--', '.')
        self.assertEqual((self.runs('drafts'), self.runs('pages')), (0, 0))
        self.assertEqual(self.kept('drafts') + self.kept('pages'), [])

    def test_without_keeping_a_dirty_tree_runs_and_keeps_nothing(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.repo.write({'drafts/untracked.md': 'new\n'})
        code, out = self.gate_run(keep_passes=False)
        self.assertEqual(code, 0, out)
        self.assertEqual(self.status(out), {'drafts': 'passed', 'pages': 'passed'})
        self.assertEqual(self.kept('drafts') + self.kept('pages'), [])

    def test_a_check_that_leaves_the_tree_dirty_keeps_no_pass(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        script = "import pathlib; pathlib.Path('drafts/left-behind.md').write_text('x')"
        code, out = self.gate_run(checks=(gate.Check('drafts', (sys.executable, '-c', script), ('drafts/**',)),))
        self.assertEqual(self.status(out), {'drafts': 'passed'})
        self.assertEqual(self.kept('drafts'), [])

    def test_a_pass_belongs_to_its_environment(self):
        version = self.tmp / 'version'
        probe = (sys.executable, '-c', f'print(open({str(version)!r}).read())')
        checks = (gate.Check('drafts', self.counting('drafts'), ('drafts/**',), env=(probe,)),)
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        seen = []
        for v in ('1', '1', '2', '1'):
            version.write_text(v)
            seen.append(self.status(self.gate_run(checks=checks)[1])['drafts'])
        self.assertEqual(seen, ['passed', 'reused', 'passed', 'reused'])

    def test_full_runs_every_check_reusing_only_a_pass_on_the_same_tree_and_fresh_reuses_none(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.gate_run()
        self.assertEqual(self.status(self.gate_run(full=True)[1]), {'drafts': 'reused', 'tools': 'passed', 'pages': 'reused'})
        self.repo.commit({'tools/x.py': 'x = 2\n'})  # drafts' pass now holds only across an ancestor
        self.assertEqual(self.status(self.gate_run(full=True)[1]), {'drafts': 'passed', 'tools': 'passed', 'pages': 'passed'})
        self.assertEqual(self.status(self.gate_run(full=True, fresh=True)[1]),
                         {'drafts': 'passed', 'tools': 'passed', 'pages': 'passed'})
        self.assertEqual((self.runs('drafts'), self.runs('tools'), self.runs('pages')), (3, 3, 3))

    def test_a_full_only_check_runs_in_a_full_run_and_is_never_selected_by_a_path(self):
        # The directory indexes' check (row NS): only the integrator's batch writes those pages, so a path-selected run
        # never fails a feature branch on them, and the batch's full run always runs it.
        late = gate.Check('late', self.counting('late'), ('**',), added=True, full_only=True)
        checks = three(self.counting) + (late,)
        self.repo.commit({'drafts/new.md': '# New\n'})
        plan = gate.plan('main', checks=checks)
        self.assertNotIn('late', plan['selected'])
        self.assertIn('late', plan['skipped'])
        self.assertEqual(plan['full_only'], ['late'])
        self.assertNotIn('late', self.status(self.gate_run(checks=checks)[1]))
        self.assertEqual(self.status(self.gate_run(checks=checks, full=True)[1])['late'], 'passed')
        self.assertTrue(gate.BY_NAME['indexes'].full_only)
        self.assertEqual(gate.BY_NAME['indexes'].command[-2:], ('check', '--indexes'))

    def test_only_limits_the_run_to_the_named_checks(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(self.status(self.gate_run(only=['drafts'])[1]), {'drafts': 'passed'})
        self.assertEqual(self.runs('pages'), 0)

    def test_a_pass_is_kept_for_the_tree_the_check_ran_on(self):
        # Bug: run() (gate.py lines 695-696) calls keep(), which reads tree() and HEAD only after the command has
        # ended (line 461), and dirty() then compares the working tree with that new HEAD. A commit made in the
        # worktree while a check runs therefore takes the pass for a tree the check never read, and the next run
        # reuses it on the same tree. Here the command commits, standing for any commit during a long run; the
        # tree it leaves would fail it. Read the tree and HEAD before the command, and keep the pass only if HEAD
        # is unchanged and the tree clean when it ends.
        self.repo.commit({'drafts/a.md': 'good\n'})
        started = self.repo.tree()
        script = ("import pathlib, subprocess, sys\n"
                  "if pathlib.Path('drafts/a.md').read_text() != 'good\\n': sys.exit(1)\n"
                  "pathlib.Path('drafts/a.md').write_text('bad\\n')\n"
                  "subprocess.run(['git', 'commit', '-q', '-am', 'during the run'], check=True)\n")
        code, out = self.gate_run(checks=(gate.Check('drafts', (sys.executable, '-c', script), ('drafts/**',)),))
        if self.status(out) != {'drafts': 'passed'} or self.repo.tree() == started:
            self.skipTest('the command did not pass and commit, as the case needs')
        self.assertEqual({e['tree'] for e in self.kept('drafts')} - {started}, set())


class CheckoutTests(GateCase):
    """The gate runs in a worktree of the merged commit, never the shared checkout other sessions move."""

    def setUp(self):
        super().setUp()
        del os.environ['GATE_IN_SHARED_CHECKOUT']
        self.repo.commit({'drafts/a.md': '# A, changed\n'})

    def chdir(self, where):
        before = os.getcwd()
        os.chdir(where)
        self.addCleanup(os.chdir, before)

    def test_the_gate_refuses_the_shared_checkout(self):
        self.chdir(self.repo.root)
        code, out = self.gate_run()
        self.assertEqual(code, 1, out)
        self.assertIn('never the shared checkout', out['errors'][0])
        self.assertEqual(self.runs('drafts'), 0)

    def test_the_gate_refuses_the_shared_checkout_from_any_working_directory(self):
        # Bug: shared_checkout() (gate.py line 271) resolves the output of `git rev-parse --git-dir`, which in the main
        # checkout is the relative '.git', against the process's working directory instead of ROOT (common_dir() joins
        # it to ROOT, line 267). Run from anywhere but the checkout's root (a subdirectory, or a tool that does not cd),
        # the guard finds no shared checkout and the gate runs there.
        self.chdir(self.tmp)
        code, out = self.gate_run()
        self.assertEqual(code, 1, out)

    def test_a_linked_worktree_runs(self):
        linked = self.tmp / 'linked'
        self.repo.git('worktree', 'add', '-q', '-b', 'linked', str(linked), 'work')
        self.patch(mock.patch.object(gate, 'ROOT', linked))
        self.chdir(linked)
        code, out = self.gate_run()
        self.assertEqual((code, self.status(out)), (0, {'drafts': 'passed', 'pages': 'passed'}), out)

    def test_the_shared_checkout_can_be_allowed(self):
        self.chdir(self.repo.root)
        os.environ['GATE_IN_SHARED_CHECKOUT'] = '1'
        code, out = self.gate_run()
        self.assertEqual((code, self.status(out)), (0, {'drafts': 'passed', 'pages': 'passed'}), out)


HOLDER = ('import sys\n'
          'from pathlib import Path\n'
          'sys.path.insert(0, sys.argv[1])\n'
          'from tools.research import gate\n'
          'gate.ROOT = Path(sys.argv[2])\n'
          'with gate.slot(sys.argv[3], wait=0.02, kind=sys.argv[4]) as i:\n'
          '    print(i, flush=True)\n'
          '    sys.stdin.read()\n')


class Waiter(threading.Thread):
    """Takes a slot in this process, through gate.slot, and holds it until released."""

    def __init__(self, label):
        super().__init__(daemon=True)
        self.label, self.index = label, None
        self.got, self.release = threading.Event(), threading.Event()

    def run(self):
        with gate.slot(self.label, wait=0.02) as i:
            self.index = i
            self.got.set()
            self.release.wait(30)


class SlotTests(GateCase):
    """Every wait is bounded: a holder is another process, killed at the end, and each waiting thread is a daemon."""

    def setUp(self):
        super().setUp()
        self.said = io.StringIO()
        self.patch(mock.patch.object(sys, 'stderr', self.said))

    def hold(self, label='holder', kind='run'):
        """Another process holding a slot of a kind through gate.slot, on this repository's tree, until it is killed."""
        # The helper tests slot locking, never host headroom (HeadroomTests mocks gate.headroom in-process only).
        env = {**os.environ, 'GATE_HEADROOM': 'off'}
        holder = subprocess.Popen([sys.executable, '-B', '-c', HOLDER, str(REPOSITORY), str(self.repo.root), label, kind],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
        self.addCleanup(self.end, holder)
        ready, _, _ = select.select([holder.stdout], [], [], 30)
        line = holder.stdout.readline() if ready else ''
        if not line.strip():
            self.fail('the holder took no slot: ' + (holder.stderr.read() if holder.poll() is not None else 'waiting'))
        return holder, int(line)

    @staticmethod
    def end(holder):
        if holder.poll() is None:
            holder.kill()
        holder.wait(10)
        for stream in (holder.stdin, holder.stdout, holder.stderr):
            stream.close()

    def waiter(self, label):
        w = Waiter(label)
        self.addCleanup(lambda: (w.release.set(), w.join(10)))
        w.start()
        return w

    def lock_probe(self, index=0, prefix='slot'):
        """A script that exits 0 only while another holds slot `index` of a kind (`slot`: a run's; `check`: a check's)."""
        lock = self.tmp / 'gate' / 'slots' / f'{prefix}-{index}.lock'
        lock.parent.mkdir(parents=True, exist_ok=True)
        lock.touch()
        return ('import fcntl, sys\n'
                f'stream = open({str(lock)!r}, "a+")\n'
                'try:\n'
                '    fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)\n'
                'except BlockingIOError:\n'
                '    sys.exit(0)\n'
                'sys.exit(1)\n')

    @staticmethod
    def until(condition, timeout=20.0):
        end = time.monotonic() + timeout
        while time.monotonic() < end:
            if condition():
                return True
            time.sleep(0.02)
        return condition()

    def test_with_one_slot_a_second_taker_waits_until_the_holder_ends(self):
        os.environ['GATE_SLOTS'] = '1'
        holder, index = self.hold()
        self.assertEqual(index, 0)
        self.assertEqual([h['run'] for h in gate.status()['held']], ['holder'])
        second = self.waiter('second')
        self.assertFalse(second.got.wait(0.5), 'took a slot while the only one was held')
        self.assertTrue(self.until(lambda: 'waiting for a slot for second' in self.said.getvalue()))
        holder.kill()  # a slot is released when its process ends, however it ends
        self.assertTrue(second.got.wait(20), 'still waiting after the holder ended')
        self.assertEqual(second.index, 0)

    def test_with_two_slots_a_second_taker_takes_the_other_and_a_third_waits(self):
        os.environ['GATE_SLOTS'] = '2'
        holder, index = self.hold()
        second = self.waiter('second')
        self.assertTrue(second.got.wait(20), 'waited although a slot was free')
        self.assertEqual({index, second.index}, {0, 1})
        third = self.waiter('third')
        self.assertFalse(third.got.wait(0.5), 'took a slot while both were held')
        second.release.set()
        self.assertTrue(third.got.wait(20), 'still waiting after a slot was released')
        self.assertEqual(third.index, second.index)

    def test_a_twin_of_a_held_run_is_refused(self):
        os.environ['GATE_SLOTS'] = '2'
        self.hold('strict')
        with self.assertRaises(ValueError):  # refused at once, although a slot is free
            with gate.slot('strict', wait=0.02):
                pass
        other = self.waiter('links')  # another run on the same tree is no twin
        self.assertTrue(other.got.wait(20))
        other.release.set()
        other.join(10)
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        later = self.waiter('strict')  # nor is the same run on another tree
        self.assertTrue(later.got.wait(20))

    def test_hold_runs_a_command_in_a_slot_returns_its_exit_and_refuses_a_twin(self):
        os.environ['GATE_SLOTS'] = '1'
        probe = [sys.executable, '-c', self.lock_probe()]
        self.assertEqual(gate.hold(probe), 0)
        self.assertEqual(gate.hold([sys.executable, '-c', 'raise SystemExit(4)']), 4)
        self.assertEqual(gate.status()['held'], [])
        os.environ['GATE_SLOTS'] = '2'
        self.hold(' '.join(probe))
        with self.assertRaises(ValueError):
            gate.hold(probe)

    def test_a_heavy_check_runs_holding_a_check_slot_and_a_light_one_does_not(self):
        os.environ['GATE_CHECK_SLOTS'] = '1'
        os.environ['GATE_SLOTS'] = '1'
        held, run_held = self.lock_probe(prefix='check'), self.lock_probe()
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        checks = (gate.Check('heavy', (sys.executable, '-c', held), ('drafts/**',), heavy=True),
                  gate.Check('light', (sys.executable, '-c', held), ('drafts/**',)),
                  gate.Check('no-run-slot', (sys.executable, '-c', run_held), ('drafts/**',), heavy=True))
        code, out = gate.run('main', checks=checks)
        self.assertEqual(self.status(out), {'heavy': 'passed', 'light': 'failed', 'no-run-slot': 'failed'})
        self.assertEqual(gate.status()['held'], [])

    def test_a_heavy_check_waits_for_a_check_slot_and_a_light_one_does_not(self):
        os.environ['GATE_CHECK_SLOTS'] = '1'
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'})
        checks = (gate.Check('tools', self.counting('tools'), ('tools/**',)),
                  gate.Check('drafts', self.counting('drafts'), ('drafts/**',), heavy=True))
        holder, _ = self.hold(kind='check')
        self.patch(mock.patch.object(gate, 'slot', functools.partial(gate.slot, wait=0.02)))
        result = {}
        worker = threading.Thread(target=lambda: result.setdefault('out', gate.run('main', checks=checks)), daemon=True)
        self.addCleanup(lambda: (self.end(holder), worker.join(60)))  # before the patches are undone
        worker.start()
        self.assertTrue(self.until(lambda: self.runs('tools') == 1), 'the light check did not run')
        # Wait on the line, not on a fixed sleep: under load the worker may not have reached the slot in 0.3 s, and
        # then takes it unwaited once the holder ends (a red on 6 November 2026 that passed alone).
        self.assertTrue(self.until(lambda: 'waiting for a slot for drafts' in self.said.getvalue()),
                        'the heavy check did not wait for a slot')
        self.assertEqual(self.runs('drafts'), 0, 'the heavy check ran while every slot was held')
        self.assertTrue(worker.is_alive())
        holder.kill()
        worker.join(30)
        self.assertFalse(worker.is_alive(), 'the heavy check still waits after the holder ended')
        code, out = result['out']
        self.assertEqual((code, self.status(out)), (0, {'tools': 'passed', 'drafts': 'passed'}))
        self.assertIn('waiting for a slot for drafts', self.said.getvalue())

    def test_a_heavy_check_does_not_wait_behind_a_held_run(self):
        os.environ['GATE_SLOTS'] = '1'
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.hold()  # a core run or a render, in the only run slot
        code, out = gate.run('main', checks=(gate.Check('drafts', self.counting('drafts'), ('drafts/**',), heavy=True),))
        self.assertEqual((code, self.status(out), self.runs('drafts')), (0, {'drafts': 'passed'}, 1))
        self.assertNotIn('waiting for a slot', self.said.getvalue())

    def test_the_status_names_both_kinds_of_slot_and_the_jobs(self):
        os.environ.update(GATE_SLOTS='3', GATE_CHECK_SLOTS='5', GATE_JOBS='6')
        self.hold(kind='check')
        status = gate.status()
        self.assertEqual((status['slots'], status['check_slots'], status['jobs']), (3, 5, 6))
        self.assertEqual([(h['run'], h['kind']) for h in status['held']], [('holder', 'check')])


class HeadroomTests(SlotTests):
    """What the machine has left is given by the test, never read from it."""

    def setUp(self):
        super().setUp()
        os.environ.update(GATE_HEADROOM='on', GATE_MIN_FREE_DISK_GB='10', GATE_MAX_SWAP_GB='24', GATE_HEADROOM_WAIT='30')
        self.room = {'free_disk_gb': 90.0, 'swap_used_gb': 0.0}
        self.patch(mock.patch.object(gate, 'headroom', lambda: dict(self.room)))

    def test_what_is_short_is_named_and_what_cannot_be_read_is_not_judged(self):
        self.assertEqual(gate.short_of(), [])
        self.assertEqual(gate.short_of({'free_disk_gb': 3.0, 'swap_used_gb': 40.5}),
                         ['free disk 3.0 GiB is under 10', 'swap in use 40.5 GiB is over 24'])
        self.assertEqual(gate.short_of({'free_disk_gb': 10.0, 'swap_used_gb': 24.0}), [])
        self.assertEqual(gate.short_of({'free_disk_gb': None, 'swap_used_gb': None}), [])
        os.environ.update(GATE_MIN_FREE_DISK_GB='2', GATE_MAX_SWAP_GB='50')
        self.assertEqual(gate.short_of({'free_disk_gb': 3.0, 'swap_used_gb': 40.5}), [])

    def test_a_taker_waits_while_the_machine_is_short_and_goes_on_when_it_is_not(self):
        self.room['free_disk_gb'] = 3.0
        taker = self.waiter('core run')
        self.assertFalse(taker.got.wait(0.5), 'took a slot while the disk was short')
        self.assertTrue(self.until(lambda: 'waiting for headroom for core run: free disk 3.0 GiB is under 10' in self.said.getvalue()))
        self.assertEqual(gate.status()['held'], [])
        self.room['free_disk_gb'] = 40.0
        self.assertTrue(taker.got.wait(20), 'still waiting after the disk was freed')

    def test_a_taker_is_refused_when_no_headroom_comes_and_holds_nothing(self):
        os.environ['GATE_HEADROOM_WAIT'] = '0.2'
        self.room['swap_used_gb'] = 41.0
        with self.assertRaises(ValueError) as refused:
            with gate.slot('render', wait=0.02):
                self.fail('took a slot')
        self.assertIn('no headroom for render: swap in use 41.0 GiB is over 24', str(refused.exception))
        self.assertIn('GATE_HEADROOM=off', str(refused.exception))
        self.assertEqual(gate.status()['held'], [])

    def test_off_takes_the_slot_whatever_is_left(self):
        os.environ['GATE_HEADROOM'] = 'off'
        self.room.update(free_disk_gb=0.5, swap_used_gb=60.0)
        with gate.slot('render', wait=0.02) as index:
            self.assertEqual(index, 0)
        self.assertNotIn('headroom', self.said.getvalue())

    def test_a_heavy_check_is_refused_for_want_of_headroom_and_a_light_one_runs(self):
        os.environ['GATE_HEADROOM_WAIT'] = '0.1'
        self.room['free_disk_gb'] = 1.0
        self.patch(mock.patch.object(gate, 'slot', functools.partial(gate.slot, wait=0.02)))
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'})
        light = (gate.Check('tools', self.counting('tools'), ('tools/**',)),)
        code, out = gate.run('main', checks=light)
        self.assertEqual((code, self.status(out), self.runs('tools')), (0, {'tools': 'passed'}, 1))
        heavy = (gate.Check('drafts', self.counting('drafts'), ('drafts/**',), heavy=True),)
        with self.assertRaises(ValueError):
            gate.run('main', checks=heavy)
        self.assertEqual(self.runs('drafts'), 0)

    def test_the_status_says_what_is_left_and_what_is_short(self):
        self.room.update(free_disk_gb=4.0, swap_used_gb=None)
        self.assertEqual(gate.status()['headroom'], {'free_disk_gb': 4.0, 'swap_used_gb': None, 'short': ['free disk 4.0 GiB is under 10']})


class ConcurrentTests(GateCase):
    """A run does several checks at once. Each wait here is bounded by the check's own time limit."""

    def meeting(self, name, other, limit=30.0):
        """A command that passes only if the check `other` starts while it runs."""
        mine, theirs = self.tmp / f'started-{name}', self.tmp / f'started-{other}'
        return (sys.executable, '-c',
                'import sys, time\n'
                'from pathlib import Path\n'
                f'Path({str(mine)!r}).touch()\n'
                f'end = time.monotonic() + {limit}\n'
                'while time.monotonic() < end:\n'
                f'    if Path({str(theirs)!r}).exists():\n'
                '        sys.exit(0)\n'
                '    time.sleep(0.02)\n'
                'sys.exit(1)\n')

    def passing_second(self, name):
        """A command that fails the first time it runs and passes after."""
        note = self.tmp / f'ran-{name}'
        return (sys.executable, '-c', 'import sys\n'
                f'seen = open({str(note)!r}, "a+")\n'
                'seen.seek(0)\n'
                'first = not seen.read()\n'
                'seen.write("x")\n'
                'print("first" if first else "again")\n'
                'sys.exit(1 if first else 0)\n')

    def alone(self, name):
        """A command that fails if another of its kind runs while it does."""
        mark = self.tmp / 'one-at-a-time'
        return (sys.executable, '-c', 'import os, sys, time\n'
                'try:\n'
                f'    os.mkdir({str(mark)!r})\n'
                'except FileExistsError:\n'
                '    sys.exit(1)\n'
                'time.sleep(0.3)\n'
                f'os.rmdir({str(mark)!r})\n')

    def test_two_jobs_run_two_checks_at_the_same_time_and_report_them_in_order(self):
        os.environ['GATE_JOBS'] = '2'
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'})
        checks = (gate.Check('drafts', self.meeting('drafts', 'tools'), ('drafts/**',), heavy=True),
                  gate.Check('tools', self.meeting('tools', 'drafts'), ('tools/**',), heavy=True))
        code, out = gate.run('main', checks=checks)
        self.assertEqual((code, list(out['results']), self.status(out)), (0, ['drafts', 'tools'], {'drafts': 'passed', 'tools': 'passed'}))
        self.assertEqual((out['jobs'], out['passed_alone_after_a_red_beside_others']), (2, []))
        self.assertEqual((len(self.kept('drafts')), len(self.kept('tools'))), (1, 1))
        self.assertEqual(gate.status()['held'], [])

    def test_a_red_beside_others_is_run_again_alone_and_counts_as_it_does_alone(self):
        os.environ['GATE_JOBS'] = '3'
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'})
        checks = (gate.Check('drafts', self.passing_second('drafts'), ('drafts/**',)),
                  gate.Check('tools', self.counting('tools', 1), ('tools/**',)),
                  gate.Check('pages', self.counting('pages'), ('**/*.md',), added=True))
        code, out = gate.run('main', checks=checks)
        self.assertEqual((code, out['failed']), (1, ['tools']))
        self.assertEqual(self.status(out), {'drafts': 'passed', 'tools': 'failed', 'pages': 'passed'})
        self.assertEqual((self.runs('drafts'), self.runs('tools'), self.runs('pages')), (2, 2, 1))
        self.assertEqual(out['passed_alone_after_a_red_beside_others'], ['drafts'])
        first = out['results']['drafts']['beside_others']
        self.assertEqual((first['exit'], Path(first['log']).read_text().strip()), (1, 'first'))
        self.assertEqual(Path(out['results']['drafts']['log']).read_text().strip(), 'again')
        self.assertEqual(out['results']['tools']['beside_others']['exit'], 1)
        self.assertNotIn('beside_others', out['results']['pages'])
        self.assertEqual((len(self.kept('drafts')), len(self.kept('tools')), len(self.kept('pages'))), (1, 0, 1))

    def test_one_job_runs_a_red_once(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'})
        code, out = self.gate_run(checks=(gate.Check('drafts', self.counting('drafts', 1), ('drafts/**',)),
                                         gate.Check('tools', self.counting('tools'), ('tools/**',))))
        self.assertEqual((code, self.runs('drafts'), out['jobs']), (1, 1, 1))
        self.assertNotIn('beside_others', out['results']['drafts'])

    def test_a_single_check_to_run_is_run_once_whatever_the_jobs(self):
        os.environ['GATE_JOBS'] = '4'
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        code, out = self.gate_run(checks=(gate.Check('drafts', self.counting('drafts', 1), ('drafts/**',)),))
        self.assertEqual((code, self.runs('drafts'), out['jobs']), (1, 1, 1))

    def test_heavy_checks_beyond_the_check_slots_wait_their_turn(self):
        os.environ.update(GATE_JOBS='3', GATE_CHECK_SLOTS='1')
        self.patch(mock.patch.object(gate, 'slot', functools.partial(gate.slot, wait=0.02)))
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        checks = tuple(gate.Check(name, self.alone(name), ('drafts/**',), heavy=True) for name in ('one', 'two', 'three'))
        code, out = gate.run('main', checks=checks)
        self.assertEqual((code, self.status(out)), (0, {'one': 'passed', 'two': 'passed', 'three': 'passed'}))
        self.assertEqual(out['passed_alone_after_a_red_beside_others'], [])

    def test_a_reused_pass_is_not_run_beside_the_others(self):
        os.environ['GATE_JOBS'] = '2'
        self.repo.commit({'drafts/a.md': '# A, changed\n', 'tools/x.py': 'x = 2\n'})
        self.assertEqual(self.gate_run()[0], 0)
        code, out = self.gate_run()
        self.assertEqual((code, set(self.status(out).values()), out['jobs']), (0, {'reused'}, 0))
        self.assertEqual((self.runs('drafts'), self.runs('tools'), self.runs('pages')), (1, 1, 1))


SECTIONS = ('## Rules', '## Now', '## Open claims', '## Landing queue', '## Decisions pending Ren')
HEAD = '(landing now: L1, its gate running).'
QUEUE = [HEAD, 'L2 waits on its readers.', 'L3 waits on L2 (after the freeze; see GATE.md).',
         "Then, in the coordinator's order: L2;", 'L3.']


def board(queue=QUEUE, sections=SECTIONS, queue_lines=1, body='A row of the board.\n' * 40):
    out = ['# Board', '']
    for h in sections:
        out += [h, '', body]
        if h == '## Landing queue':
            out += ['- **Queue:** ' + ' '.join(queue)] * queue_lines + ['']
    return '\n'.join(out) + '\n'


class BoardTests(GateCase):
    FILES = {**GateCase.FILES, gate.BOARD: board()}

    def check(self, text, board_only=False, **env):
        """The board check on a landing off main that commits `text` as the board (and a page, unless board_only)."""
        self.fresh()
        self.repo.commit({gate.BOARD: text, **({} if board_only else {'drafts/a.md': '# A, changed\n'})})
        with mock.patch.dict(os.environ, env):
            return gate.board_check('main')

    def assertFails(self, result, fragment):
        self.assertTrue(any(fragment in e for e in result['errors']), result)

    def test_clauses_are_cut_outside_brackets_before_a_space_or_the_end(self):
        self.assertEqual(gate.clauses('A (b. c; d) e. F; g.h i.'), ['A (b. c; d) e.', 'F;', 'g.h i.'])
        self.assertEqual(gate.clauses('[x](y.md) z. w'), ['[x](y.md) z.', 'w'])
        self.assertEqual(gate.clauses('0.8 of it.'), ['0.8 of it.'])
        self.assertEqual(gate.clauses(' '.join(QUEUE)), QUEUE)

    def test_a_clause_that_moves_keeps_its_place_whatever_its_closing_mark(self):
        # A clause's closing ';' becomes '.' as clauses move along the line; it is the same clause.
        self.on_main({gate.BOARD: board([HEAD, 'L2 waits on its readers;', "Then, in the coordinator's order: L2."])})
        self.assertEqual(self.check(board(['L2 waits on its readers.', "Then, in the coordinator's order: L2."]))['errors'], [])

    def test_a_waiting_clause_may_become_its_items_head_clause(self):
        self.on_main({gate.BOARD: board(['L1 landed (its gate passed).', 'RAE behind L1 (ready: its readers done);', 'L3 waits.'])})
        promoted = board(['RAE at the head of the queue (landing now: the verifiers);', 'L1 landed (its gate passed).', 'L3 waits.'])
        self.assertEqual(self.check(promoted, board_only=True)['errors'], [])
        dropped = board(['L1 landed (its gate passed).', 'L3 waits.'])  # the waiting clause gone with no head clause for RAE
        self.assertFails(self.check(dropped, board_only=True), 'lost 1 clause(s)')

    def test_a_reworded_landed_clause_needs_its_reason(self):
        self.on_main({gate.BOARD: board(['L1 landed (its gate passed).', 'L3 waits.'])})
        reworded = board(['L1 landed (its gate passed, requirements never loosening).', 'L3 waits.'])
        self.assertFails(self.check(reworded), 'lost 1 clause(s)')
        accepted = self.check(reworded, GATE_BOARD_REWRITE="L1's clause amended with its review's qualifier")
        self.assertEqual(accepted['errors'], [])
        self.assertTrue(accepted['would_fail'])

    def test_a_landing_may_drop_its_head_clauses_and_the_closing_order(self):
        self.assertEqual(self.check(board(QUEUE[1:]))['errors'], [])
        self.assertEqual(self.check(board(QUEUE[1:3] + ["Then, in the coordinator's order: L3, then L2."]))['errors'], [])
        self.on_main({gate.BOARD: board([HEAD, 'L4 (landing now, in the same train).'] + QUEUE[1:])})
        self.assertEqual(self.check(board(QUEUE[1:]))['errors'], [])  # a train's head clauses

    def test_a_clause_that_only_mentions_the_head_is_kept(self):
        # A clause that only mentions the head ("waits until L1 no longer holds the head of the queue") is not a head
        # clause being replaced, and a short clause recurring inside another is still a clause of its own.
        queue = [HEAD, 'L2 waits until L1 no longer holds the head of the queue.', 'Ties are read as sets.',
                 'L3 holds that ties are read as sets.', "Then, in the coordinator's order: L2;", 'L3.']
        self.on_main({gate.BOARD: board(queue)})
        self.assertFails(self.check(board(queue[2:])), 'lost 1 clause(s)')
        self.assertFails(self.check(board([queue[0], queue[1]] + queue[3:])), 'lost 1 clause(s)')
        self.assertEqual(self.check(board(queue[1:]))['errors'], [])

    def test_losing_another_clause_fails(self):
        result = self.check(board([HEAD] + QUEUE[2:]))
        self.assertFails(result, 'lost 1 clause(s)')
        self.assertFails(result, 'L2 waits on its readers.')

    def test_the_board_keeps_its_sections_and_one_queue_line(self):
        self.assertFails(self.check(board(sections=SECTIONS[:2] + SECTIONS[3:])), 'lost its section "## Open claims"')
        self.assertFails(self.check(board(queue_lines=2)), 'exactly one Queue line')
        self.assertFails(self.check(board(queue_lines=0)), 'exactly one Queue line')

    def test_a_sharp_shrink_fails_unless_a_rewrite_is_named(self):
        self.assertFails(self.check(board(body='A row.\n')), 'shrank')
        self.assertEqual(self.check(board(body='A row of the board.\n' * 33))['errors'], [])  # above 0.8
        result = self.check(board(body='A row.\n'), GATE_BOARD_REWRITE='rows moved to history')
        self.assertEqual((result['errors'], result['accepted_rewrite']), ([], 'rows moved to history'))
        self.assertTrue(any('shrank' in e for e in result['would_fail']), result)

    def test_a_board_only_change_waits_while_a_clause_holds_the_head(self):
        later = board(QUEUE + ['L5 waits on its design.'])
        self.assertFails(self.check(later, board_only=True), 'board-only commit waits')
        self.assertEqual(self.check(later)['errors'], [])
        self.on_main({gate.BOARD: board(QUEUE[1:])})
        self.assertEqual(self.check(board(QUEUE[1:] + ['L5 waits on its design.']), board_only=True)['errors'], [])

    def test_the_first_clause_is_kept_unless_it_is_a_head_clause(self):
        # Bug: board_check() (gate.py line 581) checks the clauses a[1:end], so the base's first clause may vanish
        # whatever it says. When no landing holds the head, the first clause is an ordinary one (here "L2 waits on
        # its readers."), and losing it passes. Exempt a[0] only when HEAD_CLAUSE matches it.
        self.on_main({gate.BOARD: board(QUEUE[1:])})
        self.assertFails(self.check(board(QUEUE[2:])), 'lost 1 clause(s)')


PIN = 'experiments/exp/results/FROZEN-AT'


class FrozenTests(GateCase):
    FILES = {**GateCase.FILES, 'experiments/exp/design.py': 'design\n', 'experiments/exp/results/data.csv': '1\n',
             'experiments/f1/a.txt': 'a\n',
             'experiments/f1/FROZEN.sha256': sha('a\n') + '  experiments/f1/a.txt\n',
             'experiments/f2/b.txt': 'b\n',
             'experiments/f2/FREEZE.json': json.dumps({'files': [{'path': 'experiments/f2/b.txt', 'sha256': sha('b\n')}]})}

    def setUp(self):
        super().setUp()
        self.pinned = self.repo.head()
        self.on_main({PIN: f'exp {self.pinned[:9]} (the freeze)\n'})

    def frozen(self, everything=False, **env):
        with mock.patch.dict(os.environ, env):
            return gate.frozen_check('main', everything)

    def assertFails(self, result, fragment):
        self.assertTrue(any(fragment in e for e in result['errors']), result)

    def freeze_check(self):
        return gate.Check('freeze', self.counting('freeze'), (), derived='frozen_paths')

    def test_a_landing_that_touches_no_freeze_is_clean(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        result = self.frozen()
        self.assertEqual((result['errors'], result['standing'], result['unverified']), ([], [], []))

    def test_a_frozen_file_the_landing_changes_fails(self):
        self.repo.commit({'experiments/f1/a.txt': 'a, changed\n', 'experiments/f2/b.txt': None})
        result = self.frozen()
        self.assertFails(result, 'this landing changes experiments/f1/a.txt, which it froze')
        self.assertFails(result, 'this landing changes experiments/f2/b.txt, which it froze')  # a deletion too
        self.assertEqual(self.frozen(GATE_FROZEN_ACK='experiments/f1/a.txt: rewritten; experiments/f2/b.txt: retired')['errors'], [])

    def test_a_freeze_the_landing_does_not_touch_is_standing_unless_everything_is_asked(self):
        self.on_main({'experiments/f2/b.txt': 'b, changed on main\n'})
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        result = self.frozen()
        self.assertEqual(result['errors'], [])
        self.assertEqual(result['standing'], ['experiments/f2/FREEZE.json: 1'])  # counted per record, for its owner
        everything = self.frozen(everything=True)  # the full set lists it whole and still does not fail on what stands
        self.assertEqual(everything['errors'], [])
        self.assertTrue(any('experiments/f2/b.txt is not the bytes frozen' in s for s in everything['standing']), everything)

    def link_only_case(self):
        """A frozen Markdown file, then the same file with one link target rewritten, as a move would."""
        text = 'See [the design](../old/DESIGN.md) and [the run](run.md).\n'
        self.on_main({'experiments/f4/NOTE.md': text,
                      'experiments/f4/FROZEN.sha256': sha(text) + '  experiments/f4/NOTE.md\n'})
        return text

    def test_a_link_only_difference_is_listed_apart_and_does_not_fail(self):
        text = self.link_only_case()
        self.repo.commit({'experiments/f4/NOTE.md': text.replace('../old/DESIGN.md', '../history/DESIGN.md')})
        result = self.frozen(everything=True)
        self.assertEqual(result['errors'], [])
        self.assertTrue(any('experiments/f4/NOTE.md' in x and 'link targets only' in x for x in result['link_only']), result)
        self.assertFalse(any('experiments/f4/NOTE.md' in x for x in result['standing']), result)

    def test_a_change_beyond_link_targets_is_a_content_change(self):
        text = self.link_only_case()
        self.repo.commit({'experiments/f4/NOTE.md': text.replace('the design', 'the old design')})
        result = self.frozen()
        self.assertFails(result, 'this landing changes experiments/f4/NOTE.md, which it froze')
        self.assertEqual(result['link_only'], [])

    def test_a_pin_may_name_a_salvaged_original_beside_the_commit_on_main(self):
        self.repo.branch('rebased-away')
        original = self.repo.commit({'drafts/b.md': '# B, before a rebase\n'}, 'rebased-away')
        self.fresh()
        self.repo.git('update-ref', 'refs/salvage/pin-original', original)
        self.repo.commit({'experiments/new/results/FROZEN-AT': f'new {original[:9]} (salvaged), on main {self.pinned[:9]}\n',
                          'experiments/new/x.txt': 'x\n'})
        self.assertEqual(self.frozen()['errors'], [])
        self.repo.git('update-ref', '-d', 'refs/salvage/pin-original')
        self.assertFails(self.frozen(), 'neither in HEAD')

    def test_a_record_pinned_to_a_parent_is_read_there(self):
        self.on_main({'experiments/f5/source.md': 'v1\n'})
        parent = self.repo.head()
        self.on_main({'experiments/f5/FREEZE.json': json.dumps({'parent_commit': parent, 'source_sha256': {'experiments/f5/source.md': sha('v1\n')}})})
        self.repo.commit({'experiments/f5/source.md': 'v2, moved on\n'})
        result = self.frozen(everything=True)
        self.assertEqual(result['errors'], [])
        self.assertTrue(any('moved on since its pinned parent' in x for x in result['moved_on_since_parent']), result)

    def test_a_hash_never_matched_in_history_is_a_note(self):
        self.on_main({'experiments/f6/code.py': 'committed\n',
                      'experiments/f6/FROZEN.sha256': sha('before the first commit\n') + '  experiments/f6/code.py\n'})
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        result = self.frozen(everything=True)
        self.assertEqual(result['errors'], [])
        self.assertTrue(any('never at its frozen bytes in history' in x for x in result['never_at_frozen_bytes']), result)

    def test_a_pins_rebased_commit_must_be_on_main(self):
        self.repo.branch('elsewhere')
        other = self.repo.commit({'drafts/b.md': '# B, elsewhere\n'}, 'elsewhere')
        self.fresh()
        self.repo.git('update-ref', 'refs/salvage/kept', other)
        self.repo.commit({'experiments/r/results/FROZEN-AT': f'r {other[:9]} (kept); on main, rebased, {self.pinned[:9]}\n', 'experiments/r/x.txt': 'x\n'})
        self.assertEqual(self.frozen()['errors'], [])
        self.fresh()
        self.repo.commit({'experiments/s/results/FROZEN-AT': f's {self.pinned[:9]}; rebased onto main as {other[:9]}\n', 'experiments/s/x.txt': 'x\n'})
        self.assertFails(self.frozen(), 'its rebased commit')

    def test_a_pin_is_never_changed(self):
        self.repo.commit({PIN: f'exp {self.pinned[:9]} (the freeze, reworded)\n'})
        self.assertFails(self.frozen(), 'a pin is committed once and never changed')

    def test_a_pin_names_a_commit_that_is_an_ancestor(self):
        self.repo.branch('elsewhere')
        other = self.repo.commit({'drafts/b.md': '# B, elsewhere\n'}, 'elsewhere')
        self.fresh()
        self.repo.commit({'experiments/new/results/FROZEN-AT': f'new {other[:9]}\n', 'experiments/new/x.txt': 'x\n'})
        self.assertFails(self.frozen(), "names no commit in HEAD's history")  # a pin this landing adds
        self.fresh()
        self.repo.commit({'experiments/none/results/FROZEN-AT': 'not yet frozen\n'})
        self.assertFails(self.frozen(), 'names no commit')

    def test_a_file_the_pin_held_changes_only_when_acknowledged(self):
        self.repo.commit({'experiments/exp/design.py': 'design, changed\n'})
        self.assertFails(self.frozen(), 'changes experiments/exp/design.py')
        self.assertEqual(self.frozen(GATE_FROZEN_ACK='experiments/exp/design.py: the design was wrong')['errors'], [])
        self.fresh()
        self.repo.commit({'experiments/exp/results/round2.csv': '2\n'})  # not held at the pin
        self.assertEqual(self.frozen()['errors'], [])

    def test_the_freezes_select_the_frozen_check(self):
        for path, reached in (('experiments/f1/a.txt', True), ('experiments/exp/design.py', True),
                              ('experiments/f2/FREEZE.json', True), ('drafts/a.md', False)):
            with self.subTest(path):
                self.fresh()
                self.repo.commit({path: 'changed\n'})
                self.assertEqual(set(gate.plan('main', checks=(self.freeze_check(),))['selected']),
                                 {'freeze'} if reached else set())

    def test_an_acknowledgement_names_the_file_exactly(self):
        # Bug: frozen_check() (gate.py line 648) tests `p not in ack`, a substring test on the GATE_FROZEN_ACK string,
        # so an acknowledgement naming another file whose path contains this one (design.py.old) lets design.py change.
        self.repo.commit({'experiments/exp/design.py': 'design, changed\n'})
        self.assertFails(self.frozen(GATE_FROZEN_ACK='experiments/exp/design.py.old: retired'),
                         'changes experiments/exp/design.py')

    def test_a_freeze_json_listing_files_by_path_is_verified(self):
        # Bug: manifests() (gate.py lines 600-605) reads FREEZE*.json `files` only as a list of {path, sha256}; a
        # `files` mapping path to sha256 yields no entries, is listed as unverified, and nothing in it is checked or
        # selects the check. The repository has one: experiments/integrated-correction/selective-handoff/FREEZE.json,
        # 36 files.
        self.on_main({'experiments/f3/c.txt': 'c\n',
                      'experiments/f3/FREEZE.json': json.dumps({'files': {'experiments/f3/c.txt': sha('c\n')}})})
        self.repo.commit({'experiments/f3/c.txt': 'c, changed\n'})
        self.assertFails(self.frozen(), 'experiments/f3/c.txt')

    def test_a_deleted_pin_fails(self):
        # Bug: pins() and manifests() (gate.py lines 594-612) read only the tree at HEAD, so a landing that deletes a
        # FROZEN-AT pin (or a FROZEN.sha256 manifest) removes it from what frozen_check() verifies: the deletion that
        # most changes a pin passes.
        self.repo.commit({PIN: None})
        self.assertNotEqual(self.frozen()['errors'], [])

    def test_a_deleted_pin_selects_the_frozen_check(self):
        # Bug: the frozen check's reads are derived from HEAD's manifests and pins (frozen_paths, line 82) and it is not
        # `added`, so deleting a pin (or a manifest) reaches it by no rule and the gate does not run it.
        self.repo.commit({PIN: None})
        self.assertIn('freeze', gate.plan('main', checks=(self.freeze_check(),))['selected'])

    def test_a_missing_file_in_a_freeze_the_landing_does_not_touch_does_not_stop_the_gate(self):
        # A derived read is its check's own business: a file missing from a freeze no landing touches is standing, for
        # its owner, not a stale rule that would refuse every landing.
        self.on_main({'experiments/f1/FROZEN.sha256': self.FILES['experiments/f1/FROZEN.sha256'] +
                      sha('gone\n') + '  experiments/f1/gone.txt\n'})
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertTrue(any('gone.txt is missing' in s for s in self.frozen(everything=True)['standing']))
        code, out = gate.run('main', checks=(self.freeze_check(),))
        self.assertEqual((code, out.get('errors')), (0, None), out)


CHAPTER_PATH = 'theories/becoming/chapters/01-ONE.md'
FRONT_PATH = 'theories/becoming/FRONT.md'
RECORDS = 'theories/becoming/results/records/'
ALPHA_ANCHOR = '<a id="r-alpha"></a>'
CHAPTER = [
    '# One',
    '',
    'Intro, in no home.',
    '',
    ALPHA_ANCHOR,
    '**Theorem.** Alpha holds ([record](../results/records/alpha.md)).',
    '',
    'More about alpha.',
    '',
    '## Two',
    '',
    'After the heading, in no home.',
    '',
    '<a id="r-beta"></a>',
    '**Theorem.** Beta holds.',
    '',
    '<a id="r-gamma"></a>',
    '<a id="r-delta"></a>',
    '**Theorem.** Gamma and delta hold together.',
    '',
    '## Three',
    '',
    '| Result | Says |',
    '|---|---|',
    '| <a id="r-eps"></a><a id="r-zeta"></a>Eps and zeta | they hold |',
    '',
    '<a id="r-alpha-two"></a>',
    '**Theorem.** Alpha two holds.',
]
FRONT = [
    '# Front',
    'Alpha, as [01](chapters/01-ONE.md#r-alpha) says.',
    'The [record of alpha](results/records/alpha.md).',
    'Beta, as [01](chapters/01-ONE.md#r-beta) says.',
    'Gamma, as [01](chapters/01-ONE.md#r-gamma) says.',
    'Delta, as [01](chapters/01-ONE.md#r-delta) says.',
    'Eps, as [01](chapters/01-ONE.md#r-eps) says.',
    'Zeta, as [01](chapters/01-ONE.md#r-zeta) says.',
    'Alpha two, as [01](chapters/01-ONE.md#r-alpha-two) says.',
]
LINK = '[alpha](../../../theories/becoming/chapters/01-ONE.md#r-alpha)\n'


def record(rid, statement, digest='0' * 64):
    return json.dumps({'id': rid, 'title': rid.title(), 'statement': statement, 'status': 'proved', 'kind': 'theorem',
                       'references': [{'path': CHAPTER_PATH, 'role': 'home', 'sha256': digest}]}, indent=2) + '\n'


def front(text):
    return f'{FRONT_PATH}:{FRONT.index(text) + 1}'


class RestatedTests(GateCase):
    FILES = {CHAPTER_PATH: '\n'.join(CHAPTER) + '\n', FRONT_PATH: '\n'.join(FRONT) + '\n',
             '_process/research/study/NOTE.md': LINK,          # a study: past work, not kept in step
             '_process/history/OLD.md': LINK,                   # history
             'sources/talk.md': 'We spoke of r-alpha.\n',       # a source
             RECORDS + 'alpha.md': '# Alpha\n\nHome: [01](../../chapters/01-ONE.md#r-alpha)\n',  # generated
             RECORDS + 'alpha.json': record('alpha', 'Alpha holds.'),
             RECORDS + 'beta.json': record('beta', 'Beta holds.'),
             RECORDS + 'alpha-two.json': record('alpha-two', 'Alpha two holds.')}

    def edit(self, changes):
        lines = list(CHAPTER)
        for old, new in changes.items():
            i = lines.index(old)
            if new is None:
                del lines[i]
            else:
                lines[i] = new
        self.repo.commit({CHAPTER_PATH: '\n'.join(lines) + '\n'})

    def test_a_changed_home_lists_the_live_lines_that_link_it(self):
        self.edit({'More about alpha.': 'More about alpha, revised.'})
        out = gate.restated('main')
        self.assertEqual(out['sections'], ['r-alpha'])
        self.assertEqual(list(out['restated_at']), ['r-alpha'])
        listed = out['restated_at']['r-alpha']
        self.assertIn(front('Alpha, as [01](chapters/01-ONE.md#r-alpha) says.'), listed)
        self.assertIn(front('The [record of alpha](results/records/alpha.md).'), listed)
        self.assertNotIn(f'{CHAPTER_PATH}:{CHAPTER.index(ALPHA_ANCHOR) + 1}', listed)  # the anchor line
        # No study, history, source or generated page is listed.
        self.assertEqual([x for x in listed if not x.startswith((FRONT_PATH + ':', CHAPTER_PATH + ':'))], [])

    def test_a_change_in_no_home_lists_nothing(self):
        self.edit({'Intro, in no home.': 'Intro, revised.',
                   'After the heading, in no home.': 'After the heading, revised.'})
        out = gate.restated('main')
        self.assertEqual((out['sections'], out['restated_at']), ([], {}))

    def test_a_deleted_line_touches_the_home_it_stood_in(self):
        self.edit({'More about alpha.': None})
        self.assertEqual(gate.restated('main')['sections'], ['r-alpha'])

    def test_a_record_whose_said_fields_changed_lists_its_restatements(self):
        self.repo.commit({RECORDS + 'alpha.json': record('alpha', 'Alpha holds, restated.')})
        out = gate.restated('main')
        self.assertEqual(out['sections'], ['r-alpha'])
        self.assertIn(front('Alpha, as [01](chapters/01-ONE.md#r-alpha) says.'), out['restated_at']['r-alpha'])
        self.assertIn(front('The [record of alpha](results/records/alpha.md).'), out['restated_at']['r-alpha'])

    def test_a_repoint_that_changes_only_hashes_lists_nothing(self):
        self.repo.commit({RECORDS + 'beta.json': record('beta', 'Beta holds.', digest='1' * 64)})
        out = gate.restated('main')
        self.assertEqual((out['sections'], out['restated_at']), ([], {}))

    def test_a_new_record_is_listed(self):
        self.repo.commit({RECORDS + 'gamma.json': record('gamma', 'Gamma holds.')})
        out = gate.restated('main')
        self.assertEqual(out['sections'], ['r-gamma'])
        self.assertEqual(out['restated_at']['r-gamma'], [front('Gamma, as [01](chapters/01-ONE.md#r-gamma) says.')])

    def test_anchors_stacked_over_one_home_are_all_touched(self):
        # Bug: restated() keeps one current anchor (gate.py lines 738-747), so of two anchors stacked over one home a
        # changed line touches only the last, and pages restating the first are not listed. The live chapters stack
        # them: 01-ROOT.md:158-159, 03-KNOWING.md:357-358, 07-SIGNIFICANCE.md:208-209, 331-332 and 543-544.
        self.edit({'**Theorem.** Gamma and delta hold together.': '**Theorem.** Gamma and delta hold, revised.'})
        self.assertEqual(gate.restated('main')['sections'], ['r-delta', 'r-gamma'])

    def test_two_anchors_on_one_line_are_both_touched(self):
        # Bug: ANCHOR.search (gate.py line 740) takes only the first anchor on a line; 04-LIFE.md:105 has two in
        # one table row (r-formed-contacts-change-copying-fidelity, r-formed-copying-registration).
        self.edit({'| <a id="r-eps"></a><a id="r-zeta"></a>Eps and zeta | they hold |':
                   '| <a id="r-eps"></a><a id="r-zeta"></a>Eps and zeta | they hold, revised |'})
        self.assertEqual(gate.restated('main')['sections'], ['r-eps', 'r-zeta'])

    def test_a_line_linking_a_longer_id_does_not_restate_a_shorter_one(self):
        # Bug: restated() matches an anchor as a substring (gate.py lines 750-760), so a change to alpha lists a line
        # that links only #r-alpha-two. Six pairs of record ids in the repository are such prefixes (census-balance
        # and census-balance-under-continuation, wisdom-root and wisdom-root-without-axiom, ...).
        self.edit({'More about alpha.': 'More about alpha, revised.'})
        self.assertNotIn(front('Alpha two, as [01](chapters/01-ONE.md#r-alpha-two) says.'),
                         gate.restated('main')['restated_at']['r-alpha'])


    def test_another_records_home_that_links_a_changed_one_is_listed(self):
        # A chapter row that is the home of one record and links another restates the one it links.
        other = 'theories/becoming/chapters/02-TWO.md'
        self.on_main({other: '# Two\n\n| Result | Says |\n|---|---|\n| <a id="r-other"></a>Other, by [alpha](01-ONE.md#r-alpha) | x |\n'})
        self.edit({'More about alpha.': 'More about alpha, revised.'})
        self.assertIn(f'{other}:5', gate.restated('main')['restated_at']['r-alpha'])

class PushTests(GateCase):
    """The push tier: the coordinator's screen, unchanged, from the remote's main to the tip; binaries and large files
    named in GATE_PUSH_ACK pass, as do core run receipts, every other finding fails."""

    def setUp(self):
        super().setUp()
        screen = (REPOSITORY / 'tools/research/push_screen.sh').read_text()
        self.on_main({'tools/research/push_screen.sh': screen})
        self.base = self.repo.head()

    def test_a_clean_fast_forward_passes(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        code, out = gate.push('HEAD', self.base)
        self.assertEqual(code, 0, out)
        self.assertTrue(any('push screen clean' in l for l in out['screen']))

    def test_a_binary_passes_only_when_named(self):
        (self.repo.root / 'figure.png').write_bytes(b'\x89PNG\x00\x01\x02')
        self.repo.commit({})
        code, out = gate.push('HEAD', self.base)
        self.assertEqual((code, out['binaries_to_look_at']), (1, ['figure.png']), out)
        with mock.patch.dict(os.environ, {'GATE_PUSH_ACK': 'figure.png: the figure, looked at'}):
            code, out = gate.push('HEAD', self.base)
        self.assertEqual((code, out['binaries_acknowledged']), (0, ['figure.png']), out)

    def receipt_at(self, stamp, utc):
        path = f'{gate.BECOMING}/becoming-checks/{stamp}/verification.json'
        return path, json.dumps({'utc': utc, 'status': 'passed', 'padding': 'x' * 2_100_000})

    def test_a_core_receipt_over_2_mb_passes(self):
        stamp = '20261104T201844.426739Z'
        path, text = self.receipt_at(stamp, stamp)
        self.repo.commit({path: text})
        code, out = gate.push('HEAD', self.base)
        self.assertEqual((code, out['core_receipts_passed'], out['large_to_look_at']), (0, [path], []), out)

    def test_a_receipt_naming_another_stamp_is_a_finding(self):
        path, text = self.receipt_at('20261104T201844.426739Z', '20261031T125855.282103Z')
        self.repo.commit({path: text})
        code, out = gate.push('HEAD', self.base)
        self.assertEqual((code, out['large_to_look_at']), (1, [path]), out)

    def test_a_large_file_elsewhere_passes_only_when_named(self):
        self.repo.commit({'drafts/big.txt': 'y' * 2_100_000 + '\n'})
        code, out = gate.push('HEAD', self.base)
        self.assertEqual((code, out['large_to_look_at']), (1, ['drafts/big.txt']), out)
        with mock.patch.dict(os.environ, {'GATE_PUSH_ACK': 'drafts/big.txt: the draft, looked at'}):
            code, out = gate.push('HEAD', self.base)
        self.assertEqual((code, out['large_acknowledged']), (0, ['drafts/big.txt']), out)

    def test_a_private_path_fails_whatever_is_acknowledged(self):
        self.repo.commit({'sources/12-private/chat.md': 'a chat\n'})
        with mock.patch.dict(os.environ, {'GATE_PUSH_ACK': 'sources/12-private/chat.md'}):
            code, out = gate.push('HEAD', self.base)
        self.assertEqual(code, 1, out)
        self.assertIn('private paths', out['other_findings'])

    def test_not_a_fast_forward_fails(self):
        self.repo.branch('elsewhere', self.base)
        self.repo.commit({'drafts/b.md': '# B, elsewhere\n'}, 'elsewhere')
        other = self.repo.head()
        self.repo.git('checkout', '-q', 'work')
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        code, out = gate.push('HEAD', other)
        self.assertEqual(code, 1, out)


class RuleTests(unittest.TestCase):
    """The real rule table, read without running any check or reading the tree."""

    def test_a_research_test_is_reached_by_the_live_files_it_asserts_on(self):
        # test_completion.py reads the live coverage file, the records and the core run's receipt (its lines 94 and
        # 110-112); its own check reads them, and a test file with no entry reads every path.
        completion = gate.BY_NAME['test:test_completion']
        for path in ('theories/becoming/results/completion/COVERAGE.json', 'theories/becoming/results/records/x.json',
                     gate.BECOMING + '/becoming-verification.json', 'tools/research/tests/test_completion.py'):
            with self.subTest(path):
                self.assertTrue(gate.reached(completion, [('M', path)]))
        self.assertFalse(gate.reached(completion, [('M', 'theories/becoming/ONE-PAGE.md')]))

    def test_a_change_to_the_gate_reaches_the_checks_it_runs(self):
        # Bug (as in SelectionTests.test_a_change_to_a_checks_own_script_selects_it): `board` and `frozen` run gate.py,
        # but a landing that changes only tools/research/gate.py selects neither (gate.py lines 226-229: their reads
        # are the board, and the freezes).
        self.assertTrue(gate.reached(gate.BY_NAME['board'], [('M', 'tools/research/gate.py')]))

    # The proof-uses check compares the print of the uses between proofs with the core receipt. Its own rule (its reads
    # and the receipt's sources outside the package's folder, here given by hand so that no live file is read) is
    # tested apart from the rule that a research tool reaches every check, which alone would let the tool's path pass.
    OUTSIDE = gate.LEAN + '/deeper/RelationalRenewal.lean'

    def proof_uses_rule(self):
        patcher = mock.patch.object(gate, 'proof_uses_sources', lambda: (self.OUTSIDE,))
        patcher.start()
        self.addCleanup(patcher.stop)
        check = gate.BY_NAME['proof-uses']
        return check, tuple(q.lstrip('?') for q in check.reads) + gate.proof_uses_sources()

    def test_the_proof_uses_check_is_reached_by_the_package_lean_the_receipt_the_toolchain_the_print_and_its_tool(self):
        check, own = self.proof_uses_rule()
        for path in (gate.BECOMING + '/Becoming/Viability.lean', gate.BECOMING + '/Becoming.lean', self.OUTSIDE,
                     gate.BECOMING + '/becoming-verification.json', gate.BECOMING + '/lean-toolchain',
                     gate.PROOF_USES + '/INDEX.json', gate.PROOF_USES + '/Becoming.Viability.jsonl', gate.PROOF_USES_TOOL):
            for status in ('M', 'A', 'D'):
                with self.subTest(path=path, status=status):
                    self.assertTrue(gate.reached(check, [(status, path)], patterns=own))  # by its own rule
                    self.assertTrue(gate.reached(check, [(status, path)]))

    def test_the_proof_uses_check_is_not_reached_by_text_the_board_the_atlas_entries_or_the_wider_lean_tree(self):
        check, _ = self.proof_uses_rule()
        for path in ('theories/becoming/ONE-PAGE.md', gate.BOARD, 'theories/becoming/results/atlas/entries/dynamics.json',
                     '_process/RESULT-WORKFLOW.md', 'Makefile', 'tools/research/tests/test_atlas.py',
                     gate.LEAN + '/README.md', gate.LEAN + '/physics/X.lean', gate.LEAN + '/deeper/Other.lean',
                     gate.LEAN + '/history/run/step.log', gate.LEAN + '/universal-ethics/generative-capacity/check.py',
                     gate.LEAN + '/inquiry-root/sufficiency-checks/20261008T000000.000000Z/verification.json',
                     gate.BECOMING + '/README.md', gate.BECOMING + '/check_becoming.py',
                     gate.BECOMING + '/fallible-inquiry-verification.json',
                     gate.BECOMING + '/fallible-inquiry-checks/20261104T202342.059457Z/verification.json',
                     gate.BECOMING + '/becoming-checks/20261104T201844.426739Z/verification.json',
                     'experiments/other/lean/becoming/Becoming/Viability.lean'):
            for status in ('M', 'A', 'D'):
                with self.subTest(path=path, status=status):
                    self.assertFalse(gate.reached(check, [(status, path)]))

    def test_a_research_tool_the_config_or_an_unplaced_path_reaches_the_proof_uses_check_as_it_reaches_every_check(self):
        check, own = self.proof_uses_rule()
        for path in ('tools/research/atlas.py', '_process/research-config.json', 'newtop/x'):
            with self.subTest(path):
                self.assertFalse(gate.matches(path, own))
                self.assertTrue(gate.reached(check, [('M', path)]))
                self.assertTrue(gate.reached(gate.BY_NAME['board'], [('M', path)]))

    def test_the_proof_uses_rule_names_nothing_the_tree_lacks(self):
        # The print and its tool are optional reads, so the rule does not stop the gate on a tree that lacks either;
        # the receipt, the root module, the folder and the toolchain file it names are there.
        self.assertEqual(gate.stale_rules((gate.BY_NAME['proof-uses'],)), [])

    def test_the_tools_tests_have_an_entry_so_they_do_not_read_every_path(self):
        self.assertEqual(gate.TESTS.get('test_proof_uses'), ())
        self.assertNotIn('**', gate.BY_NAME['test:test_proof_uses'].reads)

    def test_loading_the_gate_does_not_import_the_tool(self):
        probe = "import sys; from tools.research import gate; sys.exit(1 if 'tools.research.proof_uses' in sys.modules else 0)"
        self.assertEqual(subprocess.run([sys.executable, '-B', '-c', probe], cwd=REPOSITORY).returncode, 0)


class ResearchTestDependencyTests(unittest.TestCase):
    """AI-written regression tests for selecting research suites by their own Python inputs."""

    def checks(self, **files):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            directory = root / gate.TEST_DIR
            directory.mkdir(parents=True)
            for name, body in files.items():
                (directory / f'{name}.py').write_text(body, encoding='utf-8')
            mapped = {name: () for name in files if name.startswith('test_')}
            with mock.patch.object(gate, 'ROOT', root), mock.patch.object(gate, 'TESTS', mapped):
                return gate.test_checks()

    def affected(self, checks, path, status='M'):
        return {check.name for check in checks if gate.reached(check, [(status, path)])}

    def test_isolated_test_body_edit_selects_only_its_suite(self):
        checks = self.checks(test_a='import unittest\n', test_b='import json\n')
        self.assertEqual(self.affected(checks, f'{gate.TEST_DIR}/test_a.py'), {'test:test_a'})
        self.assertEqual(self.affected(checks, '_process/research-config.json'), {'test:test_a', 'test:test_b'})

    def test_bare_and_qualified_fixture_imports_are_transitive(self):
        checks = self.checks(test_a='from tools.research.tests import fixture as local\n',
                             test_b='import fixture\n', test_c='import json\n',
                             fixture='from tools.research.tests.test_shared import value\n', test_shared='value = 1\n')
        self.assertEqual(self.affected(checks, f'{gate.TEST_DIR}/test_shared.py'),
                         {'test:test_a', 'test:test_b', 'test:test_shared'})

    def test_unknown_syntax_or_dynamic_import_watches_the_test_tree(self):
        for body in ('from tools.research.tests import missing\n', 'import unknown_helper\n',
                     'from tools.research import unknown_helper\n', 'from importlib import import_module as load\n',
                     'from importlib.util import spec_from_file_location as load\n', 'def :\n'):
            with self.subTest(body=body):
                checks = self.checks(test_a='import fixture\n', test_b='import unittest\n', fixture=body)
                self.assertEqual(self.affected(checks, f'{gate.TEST_DIR}/test_b.py'), {'test:test_a', 'test:test_b'})

    def test_all_suites_watch_shared_python_fixtures_including_stdlib_shadows(self):
        checks = tuple(check for check in gate.CHECKS if check.name.startswith('test:'))
        self.assertIn('test:test_lean_catalogue_links', {check.name for check in checks})
        for name in ('json.py', 'suite/__init__.py', 'suite/test_nested.py'):
            for status in ('A', 'M', 'D'):
                with self.subTest(name=name, status=status):
                    self.assertEqual(self.affected(checks, f'{gate.TEST_DIR}/{name}', status),
                                     {check.name for check in checks})

    def test_reader_assertions_keep_their_suites_without_reaching_unrelated_lean_runs(self):
        checks = gate.CHECKS
        edits = [('M', f'{gate.TEST_DIR}/{name}.py') for name in ('test_chinese_fronts', 'test_featured_results')]
        affected = {check.name for check in checks if gate.reached(check, edits)}
        self.assertTrue({'test:test_chinese_fronts', 'test:test_featured_results', 'secrets', 'links'} <= affected)
        self.assertFalse({'strict', 'test:test_boundary', 'test:test_strict_fresh',
                          'test:test_universal_kernel_tampers'} & affected)


class ProofUsesTests(GateCase):
    """The proof-uses check, with the status function of tools/research/proof_uses.py stubbed (the check imports it
    only when it runs): no print yet and none added passes; an index that does not bind the receipt fails and names
    the modules behind; damaged files fail; a tool that is absent, does not import, raises or answers no mapping
    fails as the tool's failure; GATE_PROOF_USES='reason' passes any of these with the reason, in the check's output
    and in the run's summary. AI-written (Claude Opus, for board row DJ), 22 November 2026; mended by its review the
    same day (Claude Fable)."""
    INDEX = gate.PROOF_USES + '/INDEX.json'
    ROWS = gate.PROOF_USES + '/Becoming.A.jsonl'
    RECEIPT = gate.BECOMING + '/becoming-verification.json'
    COMMAND = f'python3 -B {gate.PROOF_USES_TOOL} after the core run and before the render, and commit the files it changes with the pages'

    def stub(self, bound, behind=(), problems=(), damage=(), kind=''):
        calls = []

        def status(root):
            calls.append(root)
            return {'present': True, 'bound': bound, 'problems': list(problems), 'modules_behind': list(behind),
                    'damage': list(damage), 'kind': kind or ('not bound' if not bound else 'damaged' if damage else 'bound')}
        self.patch(mock.patch.object(gate, 'proof_uses_status', lambda: status))
        return calls

    def answering(self, answer):
        self.patch(mock.patch.object(gate, 'proof_uses_status', lambda: (lambda root: answer)))

    def with_print(self):
        self.repo.commit({self.INDEX: '{}\n', self.ROWS: ''})

    def check(self, **env):
        with mock.patch.dict(os.environ, env):
            return gate.proof_uses_check('main')

    def assertFails(self, result, *fragments, first=None):
        self.assertTrue(result['errors'], result)
        if first:
            self.assertTrue(result['errors'][0].startswith(first + ': '), result)
        for fragment in fragments:
            self.assertTrue(any(fragment in e for e in result['errors']), (fragment, result))

    def assertToolFailed(self, result, *fragments):
        self.assertFails(result, *fragments, 'GATE_PROOF_USES with a stated reason lets the landing through on a day the tool is wrong',
                         'the reason goes into the landed clause', 'the pages will then say the print is behind',
                         first='the tool failed')
        self.assertEqual((result['kind'], result['bound']), ('tool failed', None))

    def assertEscapes(self, *fragments):
        """With a reason, whatever fails now passes, and says the reason and what would have failed."""
        result = self.check(GATE_PROOF_USES='the tool is wrong today; row DJ mends it')
        self.assertEqual((result['errors'], result['accepted_reason']), ([], 'the tool is wrong today; row DJ mends it'), result)
        self.assertTrue(result['would_fail'], result)
        for fragment in fragments:
            self.assertTrue(any(fragment in e for e in result['would_fail']), (fragment, result))

    def test_no_print_and_none_added_passes_saying_so(self):
        calls = self.stub(False, ['Becoming.A'])
        self.repo.commit({gate.BECOMING + '/Becoming/A.lean': 'theorem a : True := trivial\n'})
        result = self.check()
        self.assertEqual((result['errors'], result['bound'], result['kind'], calls), ([], None, 'no index', []))
        self.assertIn('no print', result['note'])

    def test_an_index_not_binding_the_receipt_fails_as_behind_with_the_command_and_names_the_modules(self):
        self.stub(False, ['Becoming.B', 'Becoming.A'], ['Becoming.A: the source hash differs'])
        self.with_print()
        result = self.check()
        self.assertFails(result, 'Becoming.A, Becoming.B', 'Becoming.A: the source hash differs', first='the print is behind the Lean')
        self.assertEqual(result['errors'][0], 'the print is behind the Lean: run ' + self.COMMAND)
        self.assertEqual((result['bound'], result['kind'], result['modules_behind']), (False, 'not bound', ['Becoming.A', 'Becoming.B']))
        # the step was left out: the first thing said is to run it; the escape is named only for where the tool
        # itself refuses or fails on that run
        self.assertNotIn('GATE_PROOF_USES', result['errors'][0], result)
        self.assertEqual([e for e in result['errors'] if 'GATE_PROOF_USES' in e],
                         [f'if the tool itself refuses or fails on that run: {gate.PROOF_USES_ESCAPE}'], result)

    def test_a_bound_that_is_not_true_is_not_bound(self):
        self.answering({'bound': 'false', 'problems': [], 'modules_behind': []})  # a string is not the answer yes
        self.with_print()
        result = self.check()
        self.assertFails(result, first='the print is behind the Lean')
        self.assertEqual((result['bound'], result['kind']), (False, 'not bound'))

    def test_an_index_binding_the_receipt_passes(self):
        calls = self.stub(True)
        self.with_print()
        result = self.check()
        self.assertEqual((result['errors'], result['bound'], result['kind'], calls), ([], True, 'bound', [gate.ROOT]))

    def test_a_receipt_that_changed_with_no_source_changed_selects_the_check_and_it_passes_with_no_reprint(self):
        receipt = lambda utc: json.dumps({'utc': utc, 'source_paths': {'Becoming.A': 'becoming/Becoming/A.lean'}})
        self.on_main({self.INDEX: '{}\n', self.ROWS: '', self.RECEIPT: receipt('T1')})
        calls = self.stub(True)
        self.repo.commit({self.RECEIPT: receipt('T2')})  # a core run again on the same sources
        self.assertEqual(gate.changes(gate.base_commit('main'), 'HEAD'), [('M', self.RECEIPT)])  # nothing of the print
        selected = gate.plan('main', checks=(gate.BY_NAME['proof-uses'],))['selected']
        self.assertEqual(selected['proof-uses']['paths'], [self.RECEIPT])
        result = self.check()
        self.assertEqual((result['errors'], result['bound'], result['accepted_reason'], calls), ([], True, None, [gate.ROOT]))

    def test_the_receipts_sources_outside_the_package_folder_select_the_check(self):
        listed, other = gate.LEAN + '/deeper/Renewal.lean', gate.LEAN + '/deeper/Other.lean'
        self.on_main({self.RECEIPT: json.dumps({'source_paths': {'Becoming': 'becoming/Becoming.lean', 'Renewal': 'deeper/Renewal.lean',
                                                                 'Becoming.A': 'becoming/Becoming/A.lean'}}),
                      listed: 'theorem r : True := trivial\n', other: 'theorem o : True := trivial\n'})
        self.assertEqual(gate.proof_uses_sources(), (listed,))
        for path, reached in ((listed, True), (other, False), (gate.LEAN + '/README.md', False)):
            with self.subTest(path):
                self.fresh()
                self.repo.commit({path: 'changed\n'})
                self.assertEqual(set(gate.plan('main', checks=(gate.BY_NAME['proof-uses'],))['selected']),
                                 {'proof-uses'} if reached else set())
        self.fresh()
        self.repo.commit({self.RECEIPT: 'not json\n'})  # an unreadable receipt gives no more paths; it selects the check itself
        self.assertEqual(gate.proof_uses_sources(), ())

    def test_the_plan_lists_the_print_between_the_shared_laws_and_the_render_where_the_check_is_selected(self):
        def steps():
            return [s['step'] for s in gate.plan('main', checks=(gate.BY_NAME['proof-uses'], strict()))['before_the_gate']]
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(steps(), ['render'])
        self.repo.commit({gate.BECOMING + '/Becoming/New.lean': 'theorem t : True := trivial\n'})
        self.assertEqual(steps(), ['core run', 'shared laws', 'proof uses', 'render'])
        self.fresh()
        self.repo.commit({gate.LEAN + '/physics/X.lean': 'theorem x : True := trivial\n'})  # Lean the print has no row of
        self.assertEqual(steps(), ['core run', 'shared laws', 'render'])
        step = next(s for s in gate.STEPS if s.name == 'proof uses')
        self.assertEqual(step.command, f'python3 -B tools/research/gate.py hold -- python3 -B {gate.PROOF_USES_TOOL}')

    def test_damaged_files_fail_as_damaged_with_the_command_though_the_index_binds(self):
        self.stub(True, damage=['the index names the module Becoming.B and it has no file'])
        self.with_print()
        result = self.check()
        self.assertFails(result, "the print's files: the index names the module Becoming.B and it has no file",
                         first='the print files are damaged')
        self.assertEqual(result['errors'][0], 'the print files are damaged: run ' + self.COMMAND)
        self.assertEqual((result['bound'], result['kind'], result['damage']),
                         (True, 'damaged', ['the index names the module Becoming.B and it has no file']))
        self.assertEscapes('Becoming.B')

    def test_damage_is_told_under_the_kind_the_tool_gives(self):
        self.stub(False, ['Becoming.A'], damage=['Becoming.A.jsonl is cut'], kind='not bound')
        self.with_print()
        self.assertFails(self.check(), 'Becoming.A.jsonl is cut', 'behind for 1 module(s): Becoming.A', first='the print is behind the Lean')
        self.stub(False, ['Becoming.A'], damage=['Becoming.A.jsonl is cut'], kind='damaged')
        self.assertFails(self.check(), 'Becoming.A.jsonl is cut', 'behind for 1 module(s): Becoming.A', first='the print files are damaged')
        self.answering({'bound': True, 'damage': ['Becoming.A.jsonl is cut']})  # no word from the tool: read off the two
        self.assertFails(self.check(), 'Becoming.A.jsonl is cut', first='the print files are damaged')

    def test_the_escape_passes_with_its_reason_and_the_modules_behind_in_the_output(self):
        self.stub(False, ['Becoming.A'])
        self.with_print()
        reason = 'the printer drops a private theorem; fixed in the next landing'
        result = self.check(GATE_PROOF_USES=reason)
        self.assertEqual((result['errors'], result['accepted_reason'], result['modules_behind']), ([], reason, ['Becoming.A']))
        self.assertTrue(any('Becoming.A' in e for e in result['would_fail']), result)
        out = io.StringIO()
        with mock.patch.dict(os.environ, {'GATE_PROOF_USES': reason}), mock.patch.object(sys, 'stdout', out):
            code = gate.main(['proof-uses'])
        printed = json.loads(out.getvalue())
        self.assertEqual((code, printed['accepted_reason'], printed['modules_behind']), (0, reason, ['Becoming.A']))

    def test_an_empty_escape_does_nothing(self):
        self.stub(False, ['Becoming.A'])
        self.with_print()
        for empty in ('', '  '):
            with self.subTest(repr(empty)):
                result = self.check(GATE_PROOF_USES=empty)
                self.assertFails(result, 'Becoming.A')
                self.assertEqual((result['accepted_reason'], result['would_fail']), (None, []))
        out = io.StringIO()
        with mock.patch.dict(os.environ, {'GATE_PROOF_USES': ''}), mock.patch.object(sys, 'stdout', out):
            self.assertEqual(gate.main(['proof-uses']), 1)

    def test_a_reason_given_when_nothing_failed_is_not_reported_as_accepted(self):
        self.stub(True)
        self.with_print()
        result = self.check(GATE_PROOF_USES='not needed today')
        self.assertEqual((result['errors'], result['accepted_reason'], result['would_fail'], result['bound']), ([], None, [], True))

    def test_an_index_this_landing_deletes_fails(self):
        self.stub(True)
        self.on_main({self.INDEX: '{}\n', self.ROWS: ''})
        self.repo.commit({self.INDEX: None})
        self.assertFails(self.check(), 'deletes it', self.COMMAND, first='the print files are damaged')
        self.assertEscapes('deletes it')

    def test_files_of_a_print_without_their_index_fail(self):
        self.stub(True)
        self.repo.commit({self.ROWS: ''})
        self.assertFails(self.check(), 'INDEX.json is missing', self.COMMAND, first='the print files are damaged')

    def test_an_index_without_the_tool_fails_as_the_tools_failure(self):
        self.patch(mock.patch.object(gate, 'proof_uses_status', lambda: None))
        self.with_print()
        self.assertToolFailed(self.check(), f'{gate.PROOF_USES_TOOL} or its status() is absent')
        self.assertEscapes('is absent')

    def test_a_status_that_raises_fails_as_the_tools_failure_and_the_escape_passes_it(self):
        def status(root):
            raise ValueError('the index does not parse')
        self.patch(mock.patch.object(gate, 'proof_uses_status', lambda: status))
        self.repo.commit({self.INDEX: 'not json\n'})
        self.assertToolFailed(self.check(), "status() failed: ValueError('the index does not parse')")
        self.assertEscapes('the index does not parse')

    def test_a_status_that_answers_no_mapping_with_bound_fails_as_the_tools_failure_and_the_escape_passes_it(self):
        self.with_print()
        for answer, name in ((None, 'NoneType'), ([], 'list'), ('bound', 'str'), ({'problems': []}, 'dict')):
            with self.subTest(name):
                self.answering(answer)
                self.assertToolFailed(self.check(), f'status() returned {name}, not a mapping with "bound"')
                self.assertEscapes(f'status() returned {name}')

    def test_a_kind_the_gate_does_not_know_or_no_index_beside_an_index_is_the_tools_failure(self):
        self.with_print()
        for kind in ('no index', 'fine'):
            with self.subTest(kind):
                self.answering({'bound': True, 'problems': [], 'modules_behind': [], 'damage': [], 'kind': kind})
                self.assertToolFailed(self.check(), repr(kind))

    def test_a_tool_that_does_not_import_fails_as_the_tools_failure_and_the_escape_passes_it(self):
        self.with_print()
        for error in (SyntaxError('invalid syntax in the printer'), ModuleNotFoundError("No module named 'missing_helper'", name='missing_helper'),
                      RuntimeError('raised at import')):
            with self.subTest(type(error).__name__), mock.patch.object(gate.importlib, 'import_module', side_effect=error):
                with self.assertRaises(type(error)):  # not read as an absent tool
                    gate.proof_uses_status()
                self.assertToolFailed(self.check(), f'{gate.PROOF_USES_TOOL} does not import: {error!r}')
                self.assertEscapes('does not import')

    def test_an_absent_tool_module_reads_as_none(self):
        with mock.patch.dict(sys.modules, {'tools.research.proof_uses': None}):
            self.assertIsNone(gate.proof_uses_status())

    def test_the_tools_own_answer_is_one_the_check_reads(self):
        # Not stubbed: the status() of tools/research/proof_uses.py on an index that binds nothing, with no receipt.
        # Its word for the kind is one of those the check knows, so the failure is the print's and not the tool's.
        self.repo.commit({self.INDEX: '{}\n'})
        result = self.check()
        self.assertIn(result['kind'], ('not bound', 'damaged'), result)
        self.assertFails(result, self.COMMAND,
                         first='the print is behind the Lean' if result['kind'] == 'not bound' else 'the print files are damaged')
        self.assertIs(result['bound'], False)

    # What gate.run does with the check's pass, on a check of its name whose command prints what the real one prints.

    def printing(self):
        note = self.tmp / 'ran-proof-uses'
        body = ("import json, os; open(%r, 'a').write('x'); r = os.environ.get('GATE_PROOF_USES', '').strip(); "
                "print(json.dumps({'errors': [], 'accepted_reason': r or None}))") % str(note)
        return (gate.Check('proof-uses', (sys.executable, '-c', body), ('drafts/**',)),)

    def test_the_escape_is_part_of_the_pass_key_of_this_check_alone(self):
        check, other = self.printing()[0], three()[0]
        with mock.patch.dict(os.environ, {'GATE_PROOF_USES': ' a reason '}):
            escaped, untouched = gate.environment(check), gate.environment(other)
        with mock.patch.dict(os.environ, {'GATE_PROOF_USES': '  '}):
            blank = gate.environment(check)
        plain = gate.environment(check)
        self.assertEqual((escaped['escape'], blank['escape'], plain['escape']), ('a reason', None, None))
        self.assertNotEqual(gate.key(check, escaped), gate.key(check, plain))
        self.assertEqual(gate.key(check, blank), gate.key(check, plain))
        self.assertNotIn('escape', untouched)

    def test_an_escaped_pass_says_its_reason_in_the_runs_summary_and_its_log_and_is_not_reused(self):
        checks = self.printing()
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        reason = 'the printer is wrong today; row DJ mends it'
        for run in (1, 2):  # the same variable again: the check runs again and says the reason again
            with self.subTest(run), mock.patch.dict(os.environ, {'GATE_PROOF_USES': reason}):
                code, out = gate.run('main', checks=checks)
                found = out['results']['proof-uses']
                self.assertEqual((code, found['status'], found['accepted_reason'], self.runs('proof-uses')), (0, 'passed', reason, run))
                self.assertEqual(json.loads(Path(found['log']).read_text())['accepted_reason'], reason)
                self.assertEqual(self.kept('proof-uses'), [])
        code, out = gate.run('main', checks=checks)  # without the variable: no pass made with it is reused
        found = out['results']['proof-uses']
        self.assertEqual((code, found['status'], found['accepted_reason'], self.runs('proof-uses')), (0, 'passed', None, 3))
        self.assertEqual([e['env']['escape'] for e in self.kept('proof-uses')], [None])
        self.assertEqual(self.status(gate.run('main', checks=checks)[1]), {'proof-uses': 'reused'})

    def test_a_pass_whose_log_cannot_be_read_takes_a_set_escape_as_used(self):
        noisy = (gate.Check('proof-uses', (sys.executable, '-c', 'print("a warning, then no JSON")'), ('drafts/**',)),)
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        with mock.patch.dict(os.environ, {'GATE_PROOF_USES': 'a reason'}):
            code, out = gate.run('main', checks=noisy)
        self.assertEqual((code, out['results']['proof-uses']['accepted_reason'], self.kept('proof-uses')), (0, 'a reason', []))


LEAN_DIR = gate.LEAN


class ReceiptTests(GateCase):
    """The receipt check: the core receipt binds the current bytes of every module it lists, and every module under
    Becoming/ is in some receipt; another checker's receipt fails only on its own sources this landing changes."""
    CORE = gate.BECOMING + '/becoming-verification.json'
    OTHER = gate.BECOMING + '/other-verification.json'
    A = gate.BECOMING + '/Becoming/A.lean'
    B = gate.BECOMING + '/Becoming/B.lean'
    OWN = gate.BECOMING + '/Becoming/Own.lean'

    def receipt(self, sources, status='passed'):
        return json.dumps({'status': status, 'utc': 'T', 'source_paths': {n: p[len(LEAN_DIR) + 1:] for n, (p, _) in sources.items()},
                           'source_sha256': {n: sha(text) for n, (_, text) in sources.items()}})

    def setUp(self):
        super().setUp()
        self.on_main({self.A: 'a\n', self.B: 'b\n', self.OWN: 'own\n',
                      self.CORE: self.receipt({'A': (self.A, 'a\n'), 'B': (self.B, 'b\n')}),
                      self.OTHER: self.receipt({'A': (self.A, 'a\n'), 'Own': (self.OWN, 'own\n')})})

    def test_a_current_receipt_passes(self):
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        result = gate.receipt_check('main')
        self.assertEqual((result['errors'], result['area_checks_to_rerun']), ([], []))

    def test_nested_periphery_receipt_checks_both_sources_and_ownership(self):
        receipt_path = gate.LEAN + '/example/receipt.json'
        second = gate.LEAN + '/example/Phase.lean'
        receipt = dict(schema_version=3, package='Example', status='passed', modules={
            'Core': dict(file='example/Core.lean', sha256=sha('core\n')),
            'Phase': dict(file='example/Phase.lean', sha256=sha('phase\n'))})
        self.on_main({gate.LEAN + '/example/Core.lean': 'core\n', second: 'phase\n',
                      receipt_path: json.dumps(receipt),
                      gate.LEAN + '/periphery-manifest.json': json.dumps(dict(modules=[dict(
                          module='Example', source='example/Core.lean', receipt='example/receipt.json')]))})
        self.assertEqual(gate.receipt_check('main')['errors'], [])
        self.repo.commit({second: 'changed phase\n'})
        self.assertTrue(any('Phase.lean' in e for e in gate.receipt_check('main')['errors']))
        receipt['package'] = 'WrongOwner'
        self.repo.commit({receipt_path: json.dumps(receipt)})
        self.assertTrue(any('package' in e for e in gate.receipt_check('main')['errors']))

    def test_lean_the_core_run_did_not_cover_fails(self):
        self.repo.commit({self.A: 'a, changed\n'})
        result = gate.receipt_check('main')
        self.assertTrue(any('becoming-verification.json' in e and 'A.lean' in e for e in result['errors']), result)
        self.assertEqual(result['area_checks_to_rerun'], [self.OTHER])  # its import moved on: an area check to rerun

    def test_another_checkers_own_source_fails_when_this_landing_changes_it(self):
        self.repo.commit({self.OWN: 'own, changed\n'})
        result = gate.receipt_check('main')
        self.assertTrue(any('other-verification.json' in e and 'Own.lean' in e for e in result['errors']), result)

    def test_a_module_no_receipt_lists_fails(self):
        self.repo.commit({gate.BECOMING + '/Becoming/New.lean': 'new\n'})
        self.assertTrue(any('New.lean' in e and 'no receipt lists' in e for e in gate.receipt_check('main')['errors']))

    def test_a_failed_core_receipt_fails(self):
        self.repo.commit({self.CORE: self.receipt({'A': (self.A, 'a\n'), 'B': (self.B, 'b\n')}, status='failed')})
        self.assertTrue(any('status' in e for e in gate.receipt_check('main')['errors']))

    def test_manifest_periphery_receipt_checks_own_source_and_core_deps(self):
        periph_src = gate.LEAN + '/warning/SlowingDown.lean'
        periph_rcpt = gate.LEAN + '/warning/slowing-down-verification.json'
        manifest = gate.LEAN + '/periphery-manifest.json'
        self.on_main({
            periph_src: 'slow\n',
            manifest: json.dumps({'version': 1, 'modules': [{'module': 'SlowingDown', 'source': 'warning/SlowingDown.lean', 'receipt': 'warning/slowing-down-verification.json'}]}),
            periph_rcpt: self.receipt({'A': (self.A, 'a\n'), 'SlowingDown': (periph_src, 'slow\n')}),
        })
        self.repo.commit({self.A: 'a, changed\n', self.CORE: self.receipt({'A': (self.A, 'a, changed\n'), 'B': (self.B, 'b\n')})})
        dep_stale = gate.receipt_check('main')
        self.assertEqual(dep_stale['errors'], [])
        self.assertIn(periph_rcpt, dep_stale['area_checks_to_rerun'])
        self.repo.commit({periph_src: 'slow, changed\n'})
        own_stale = gate.receipt_check('main')
        self.assertTrue(any(periph_rcpt in e and 'SlowingDown.lean' in e for e in own_stale['errors']), own_stale)


class StepTests(GateCase):
    """The shared-laws step follows a change to a record's laws, not to its other fields."""
    RECORD = 'theories/becoming/results/records/r.json'

    def test_the_shared_laws_follow_laws_not_other_fields(self):
        self.on_main({self.RECORD: json.dumps({'id': 'r', 'laws': ['L'], 'next_delta': 'x'})})
        steps = lambda: [s['step'] for s in gate.plan('main', checks=())['before_the_gate']]
        self.repo.commit({self.RECORD: json.dumps({'id': 'r', 'laws': ['L'], 'next_delta': 'y'})})
        self.assertNotIn('shared laws', steps())
        self.fresh()
        self.repo.commit({self.RECORD: json.dumps({'id': 'r', 'laws': ['L, narrowed'], 'next_delta': 'x'})})
        self.assertIn('shared laws', steps())

    def test_static_tool_deps_reuse_across_unrelated_research_tool_edits(self):
        self.on_main({
            'tools/research/__init__.py': '',
            'tools/research/used_tool.py': 'VAL = 1\n',
            'tools/research/unused_tool.py': 'OTHER = 1\n',
            'experiments/check_used.py': 'import sys; sys.path.insert(0, ".")\nfrom tools.research import used_tool\nprint(used_tool.VAL)\n',
        })
        check = gate.Check('used', (sys.executable, '-B', 'experiments/check_used.py'), ('drafts/**',))
        self.repo.commit({'drafts/a.md': '# A, changed\n'})
        self.assertEqual(self.status(self.gate_run(checks=(check,))[1]), {'used': 'passed'})
        self.repo.commit({'tools/research/unused_tool.py': 'OTHER = 2\n'})
        self.assertEqual(self.status(self.gate_run(checks=(check,))[1]), {'used': 'reused'})
        self.repo.commit({'tools/research/used_tool.py': 'VAL = 2\n'})
        self.assertEqual(self.status(self.gate_run(checks=(check,))[1]), {'used': 'passed'})


class RepoRulesTests(unittest.TestCase):
    def test_live_repo_has_no_stale_rules_unmapped_tests_or_unplaced_top_dirs(self):
        clear_caches()
        self.assertEqual(gate.stale_rules(), [])
        test_stems = {p.stem for p in (REPOSITORY / gate.TEST_DIR).glob('test_*.py')}
        self.assertEqual(sorted(test_stems - set(gate.TESTS)), [])
        for top in ('daoli-wasm', 'tmp', 'work'):
            self.assertTrue(gate.placed(f'{top}/probe.txt'), top)


if __name__ == '__main__':
    unittest.main()
