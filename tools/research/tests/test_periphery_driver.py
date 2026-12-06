"""The periphery driver (check_periphery.py) against what it promises, on a made-up manifest in a temporary folder:
checkers run side by side, each after the ones whose changed files its last receipt reads; a circle fails fast
with a cyclic dependency error; failures are reported directly without retrying; a tamper suite is run wherever
the receipt being replaced says it ran, and a refresh that drops that evidence fails unless it was asked to.
No Lean runs here."""
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

REPOSITORY = Path(__file__).resolve().parents[3]
DRIVER = REPOSITORY / 'experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py'
TOOLCHAIN = 'leanprover/lean4:v4.30.0-rc2'

# A checker of the made-up manifest. Beside it, `<name>.json` says how it behaves: `reads` (the sources its receipt
# binds), `meets` (a checker that must start while it runs), `fail_first`, `drops` (it ignores --with-tampers). The
# script names the flag only in the line a package that offers a suite appends, which is how the driver tells.
OFFERS = "\n# takes --with-tampers\n"
CHECKER = r'''
import hashlib, json, sys, time
from pathlib import Path
here = Path(__file__).resolve()
root, name = here.parents[1], here.stem[len('check_'):]
how = json.loads(here.with_name(name + '.json').read_text())
log = root / 'log'
def note(word):
    with log.open('a') as out:
        out.write(f'{word} {name} {" ".join(sys.argv[1:])}\n')
note('start')
if how.get('meets'):
    end = time.monotonic() + 30
    while f'start {how["meets"]} ' not in log.read_text():
        if time.monotonic() > end:
            note('alone')
            sys.exit(3)
        time.sleep(0.02)
ran = root / f'ran-{name}'
first = not ran.exists()
ran.touch()
if how.get('fail_first') and first:
    note('end')
    sys.exit(1)
paths = {Path(p).stem: p for p in how['reads']}
receipt = {'status': 'passed', 'toolchain': how['toolchain'], 'utc': 'now', 'source_paths': paths,
           'source_sha256': {m: hashlib.sha256((root / p).read_bytes()).hexdigest() for m, p in paths.items()}}
if how.get('offers'):
    receipt['tampers_checked'] = ('--with' + '-tampers') in sys.argv and not how.get('drops')
(root / name / 'receipt.json').write_text(json.dumps(receipt))
note('end')
print(json.dumps({'status': 'passed'}))
'''


class Case(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        spec = importlib.util.spec_from_file_location('check_periphery_under_test', DRIVER)
        self.driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.driver)
        for name, value in (('LEAN_ROOT', self.root), ('MANIFEST', self.root / 'periphery-manifest.json'),
                            ('TOOLCHAIN_FILE', self.root / 'lean-toolchain')):
            patcher = mock.patch.object(self.driver, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        self.entries = []

    def package(self, name, reads=(), receipt=True, tampers=None, mathlib=True, **how):
        """A package `name/` with one source and a checker; its receipt binds its own source and `reads`."""
        folder = self.root / name
        folder.mkdir()
        source = f'{name}/{name.title()}.lean'
        (self.root / source).write_text(f'-- {name}\n')
        paths = [source, *reads]
        how = {'reads': paths, 'toolchain': TOOLCHAIN, 'offers': tampers is not None, **how}
        (folder / f'{name}.json').write_text(json.dumps(how))
        (folder / f'check_{name}.py').write_text(CHECKER + (OFFERS if tampers is not None else ''))
        if receipt:
            named = {Path(p).stem: p for p in paths}
            data = {'status': 'passed', 'toolchain': TOOLCHAIN, 'source_paths': named,
                    'source_sha256': {m: hashlib.sha256((self.root / p).read_bytes()).hexdigest() for m, p in named.items()}}
            if tampers is not None:
                data['tampers_checked'] = tampers
            (folder / 'receipt.json').write_text(json.dumps(data))
        entry = {'module': name, 'layer': 'L2-continuous', 'toolchain': TOOLCHAIN, 'source': source,
                 'receipt': f'{name}/receipt.json', 'checker': f'{name}/check_{name}.py'}
        if mathlib is not True:
            entry['mathlib'] = mathlib
        self.entries.append(entry)
        return source

    def run_driver(self, *arguments):
        (self.root / 'periphery-manifest.json').write_text(json.dumps({'toolchain': TOOLCHAIN, 'modules': self.entries}))
        said, errors = io.StringIO(), io.StringIO()
        with mock.patch.object(sys, 'argv', ['check_periphery.py', *arguments]), \
                contextlib.redirect_stdout(said), contextlib.redirect_stderr(errors):
            code = self.driver.main()
        return code, json.loads(said.getvalue())

    def log(self):
        path = self.root / 'log'
        return [tuple(line.split()[:2]) for line in path.read_text().splitlines()] if path.exists() else []

    def receipt(self, name):
        return json.loads((self.root / name / 'receipt.json').read_text())


class OrderTests(Case):
    def test_a_checker_starts_after_the_ones_whose_changed_files_its_receipt_reads(self):
        a = self.package('a')
        b = self.package('b', reads=[a])
        self.package('c', reads=[a, b])
        for source in (a, b):
            (self.root / source).write_text('-- changed\n')
        self.entries.reverse()  # the manifest's order is not the order of reading
        code, out = self.run_driver('--stale-only', '--jobs', '3')
        self.assertEqual((code, out['failed'], out['jobs']), (0, [], 3))
        self.assertEqual(self.log(), [('start', 'a'), ('end', 'a'), ('start', 'b'), ('end', 'b'), ('start', 'c'), ('end', 'c')])

    def test_a_file_in_another_packages_folder_counts_as_reading_it(self):
        self.package('a')
        (self.root / 'a/Part.lean').write_text('-- a part\n')
        self.package('b', reads=['a/Part.lean'])
        self.entries.reverse()
        self.assertEqual(self.driver.read_before(self.entries), {'b': set(), 'a': set()})
        (self.root / 'a/Part.lean').write_text('-- a part, changed\n')
        self.assertEqual(self.driver.read_before(self.entries), {'b': {'a'}, 'a': set()})

    def test_a_checker_does_not_wait_for_one_whose_files_have_not_changed(self):
        a = self.package('a', meets='b')
        self.package('b', reads=[a], meets='a')
        code, out = self.run_driver('--all', '--jobs', '2')
        self.assertEqual((code, out['failed']), (0, []))
        self.assertNotIn(('alone', 'a'), self.log())

    def test_checkers_that_read_nothing_of_each_other_run_at_the_same_time(self):
        self.package('a', meets='b')
        self.package('b', meets='a')
        code, out = self.run_driver('--all', '--jobs', '2')
        self.assertEqual((code, out['failed']), (0, []))
        self.assertNotIn(('alone', 'a'), self.log())

    def test_one_job_runs_them_one_after_another_in_the_manifests_order(self):
        for name in ('a', 'b', 'c'):
            self.package(name)
        code, out = self.run_driver('--all', '--jobs', '1')
        self.assertEqual(code, 0)
        self.assertEqual(self.log(), [(word, name) for name in ('a', 'b', 'c') for word in ('start', 'end')])

    def test_a_circle_raises_cyclic_dependency_error(self):
        self.package('a', reads=['b/Part.lean'], receipt=False)
        self.package('b', reads=['a/Part.lean'], receipt=False)
        for name in ('a', 'b'):
            (self.root / name / 'Part.lean').write_text('-- part\n')
            how = json.loads((self.root / name / f'{name}.json').read_text())
            named = {Path(p).stem + name: p for p in how['reads']}
            (self.root / name / 'receipt.json').write_text(json.dumps({
                'status': 'passed', 'toolchain': TOOLCHAIN, 'source_paths': named,
                'source_sha256': {m: 'old' for m in named}}))
        self.assertEqual(self.driver.read_before(self.entries), {'a': {'b'}, 'b': {'a'}})
        with self.assertRaisesRegex(ValueError, 'Cyclic read_before dependency'):
            self.run_driver('--stale-only', '--jobs', '2')

    def test_a_checker_that_failed_does_not_retry(self):
        self.package('a', fail_first=True)
        self.package('b')
        code, out = self.run_driver('--all', '--jobs', '2')
        self.assertEqual((code, out['failed'], out['failed_first_then_passed']), (1, ['a'], []))
        self.assertEqual(out['first_failures'], [])
        self.assertEqual(self.log().count(('start', 'a')), 1)

    def test_a_single_checker_that_fails_is_not_run_again(self):
        self.package('a', fail_first=True)
        code, out = self.run_driver('--module', 'a')
        self.assertEqual((code, out['failed']), (1, ['a']))
        self.assertEqual(self.log().count(('start', 'a')), 1)


class TamperTests(Case):
    def arguments(self, name):
        return [line.split()[2:] for line in (self.root / 'log').read_text().splitlines() if line.startswith(f'start {name}')]

    def test_a_suite_runs_where_the_receipt_being_replaced_says_it_ran(self):
        self.package('ran', tampers=True)
        self.package('never', tampers=False)
        self.package('plain')
        code, out = self.run_driver('--all')
        self.assertEqual((code, out['ran_with_tampers'], out['tamper_evidence_dropped'], out['tampers_owed']), (0, ['ran'], [], ['never']))
        self.assertEqual((self.arguments('ran'), self.arguments('never'), self.arguments('plain')), ([['--with-tampers']], [[]], [[]]))
        self.assertIs(self.receipt('ran')['tampers_checked'], True)

    def test_all_runs_every_suite_a_checker_offers_and_no_other(self):
        self.package('never', tampers=False)
        self.package('plain')
        code, out = self.run_driver('--all', '--tampers', 'all')
        self.assertEqual((code, out['ran_with_tampers'], out['tampers_owed']), (0, ['never'], []))
        self.assertEqual(self.arguments('plain'), [[]])

    def test_none_runs_no_suite_and_says_what_it_dropped(self):
        self.package('ran', tampers=True)
        code, out = self.run_driver('--all', '--tampers', 'none')
        self.assertEqual((code, out['ran_with_tampers'], out['tamper_evidence_dropped'], out['tampers_owed']), (0, [], ['ran'], ['ran']))

    def test_a_refresh_that_drops_the_evidence_unasked_fails(self):
        self.package('ran', tampers=True, drops=True)
        code, out = self.run_driver('--all')
        self.assertEqual((code, out['failed'], out['tamper_evidence_dropped']), (1, [], ['ran']))

    def test_the_tamper_audit_fails_only_where_a_suite_is_owed(self):
        self.package('ran', tampers=True)
        self.package('plain')
        code, out = self.run_driver('--check-tampers')
        self.assertEqual((code, out['offer_a_tamper_suite'], out['tampers_owed']), (0, ['ran'], []))
        self.package('never', tampers=False)
        self.package('new', tampers=True, receipt=False)
        code, out = self.run_driver('--check-tampers')
        self.assertEqual((code, out['tampers_owed'], len(out['errors'])), (1, ['never', 'new'], 2))
        self.assertEqual(self.log(), [], 'the audit ran a checker')

    def test_the_stale_audit_names_what_is_owed_without_failing_on_it(self):
        self.package('never', tampers=False)
        code, out = self.run_driver('--check-stale')
        self.assertEqual((code, out['stale'], out['tampers_owed']), (0, [], ['never']))


class TransitiveArtifactTests(Case):
    def test_stale_and_read_before_detect_transitive_import_artifact_changes(self):
        dep_source = self.package('dep')
        extra_dep = 'dep/Extra.lean'
        (self.root / extra_dep).write_text('-- extra\n')
        consumer_source = self.package('consumer')
        extra_sha = hashlib.sha256((self.root / extra_dep).read_bytes()).hexdigest()
        consumer_sha = hashlib.sha256((self.root / consumer_source).read_bytes()).hexdigest()
        (self.root / 'consumer/receipt.json').write_text(json.dumps({
            'status': 'passed',
            'toolchain': TOOLCHAIN,
            'source_paths': {'Consumer': consumer_source},
            'source_sha256': {'Consumer': consumer_sha},
            'transitive_import_artifact_paths': {'DepExtra': extra_dep},
            'transitive_import_artifact_sha256': {'DepExtra': extra_sha},
        }))

        code, out = self.run_driver('--check-stale')
        self.assertEqual((code, out['stale']), (0, []))
        self.assertEqual(self.driver.read_before(self.entries), {'dep': set(), 'consumer': set()})

        (self.root / extra_dep).write_text('-- modified transitive import\n')
        self.assertEqual(self.driver.read_before(self.entries), {'dep': set(), 'consumer': {'dep'}})

        code, out = self.run_driver('--check-stale')
        self.assertEqual((code, out['stale']), (1, ['consumer']))
        consumer_audit = next(m for m in out['modules'] if m['module'] == 'consumer')
        self.assertIn(f'stale transitive-dependency: {extra_dep}', consumer_audit['problems'])

        (self.root / dep_source).write_text('-- modified dep\n')
        code, out = self.run_driver('--stale-only', '--jobs', '2')
        self.assertEqual((code, out['ran']), (0, ['dep', 'consumer']))


class TwoLaneTests(Case):
    def test_two_lane_light_packages_run_concurrently_under_solo_heavy_jobs(self):
        self.package('heavy1', mathlib=True, meets='light1')
        self.package('heavy2', mathlib=True)
        self.package('light1', mathlib=False, meets='light2')
        self.package('light2', mathlib=False, meets='light1')
        code, out = self.run_driver('--all', '--jobs', '1', '--light-jobs', '2')
        self.assertEqual((code, out['failed'], out['jobs'], out['light_jobs']), (0, [], 1, 2))
        log = self.log()
        self.assertNotIn(('alone', 'heavy1'), log)
        self.assertNotIn(('alone', 'light1'), log)
        self.assertNotIn(('alone', 'light2'), log)
        # Heavy lane stays strictly serialized at --jobs 1 while light lane runs alongside it
        self.assertLess(log.index(('end', 'heavy1')), log.index(('start', 'heavy2')))


if __name__ == '__main__':
    unittest.main()
