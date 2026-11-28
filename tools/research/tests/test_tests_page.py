"""The tests page (tests_page.py) against what it promises: every row quotes its folder word for word or the render
stops; an unknown class, a bad date or a thesis outside T1 to T8 is an error; the failures come first; and the
repository's own data passes."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import tests_page  # noqa: E402

ROW = {'id': 'X1', 'name': 'a test', 'thesis': 'T1', 'folder': 'experiments/x/README.md', 'frozen': '2026-10-20',
       'run': '2026-10-21', 'outcome': 'failed', 'quote': 'every frozen rule failed', 'quote_path': 'experiments/x/README.md',
       'gloss': 'Its rules failed.'}


class TestsPageTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        (self.root / 'experiments/x').mkdir(parents=True)
        (self.root / 'experiments/x/README.md').write_text('# X\n\nIn VD1 every frozen\nrule failed.\n')

    def check(self, **change):
        return tests_page.validate({'as_of': '2026-11-08', 'tests': [dict(ROW, **change)]}, self.root)

    def test_a_quote_its_folder_holds_passes_across_line_breaks(self):
        self.assertEqual(self.check(), [])

    def test_a_quote_its_folder_no_longer_holds_is_an_error(self):
        self.assertRegex(' '.join(self.check(quote='every frozen rule passed')), 'no longer says, word for word')

    def test_malformed_rows_are_errors(self):
        self.assertRegex(' '.join(self.check(outcome='nearly passed')), 'unknown outcome')
        self.assertRegex(' '.join(self.check(frozen='20 Oct')), 'frozen is not a date')
        self.assertRegex(' '.join(self.check(thesis='T9')), 'thesis is not T1 to T8')
        self.assertRegex(' '.join(self.check(folder='experiments/y/README.md')), "folder's page is missing")
        self.assertRegex(' '.join(tests_page.validate({'as_of': '2026-11-08', 'tests': [ROW, ROW]}, self.root)), 'a second row')

    def test_dates_must_fit_the_class(self):
        self.assertRegex(' '.join(self.check(outcome='not-run')), 'do not fit the class not-run')
        self.assertRegex(' '.join(self.check(outcome='held')), 'do not fit the class held')
        self.assertRegex(' '.join(self.check(frozen='2026-10-22')), 'do not fit the class failed')  # frozen after the run
        self.assertEqual(self.check(outcome='not-run', run=''), [])

    def test_paths_must_be_public_and_inside(self):
        self.assertRegex(' '.join(self.check(quote_path='../x/README.md')), 'not a public path')
        self.assertRegex(' '.join(self.check(folder='tmp/x/README.md')), 'not a public path')

    def test_as_of_and_method_quotes_are_checked(self):
        errors = tests_page.validate({'as_of': 'today', 'tests': [ROW], 'method_quotes': [{'text': 'no such sentence'}]}, self.root)
        self.assertRegex(' '.join(errors), 'as_of is not a date')
        self.assertRegex(' '.join(errors), 'method §9 no longer says')

    def test_the_failures_come_first(self):
        rows = [dict(ROW, id='P', outcome='passed'), dict(ROW, id='F', outcome='failed'), dict(ROW, id='M', outcome='mixed')]
        page = tests_page.render_page({'as_of': '2026-11-08', 'tests': rows})
        self.assertLess(page.index('## Failed'), page.index('## Mixed'))
        self.assertLess(page.index('## Mixed'), page.index('## Passed'))
        self.assertIn('3 in all (1 failed; 1 mixed; 1 passed)', page)
        self.assertIn("Plain-language interpretation | In its folder's words", page)


    def test_results_are_said_to_be_by_setting_above_the_summary(self):
        page = tests_page.render_page({'as_of': '2026-11-08', 'tests': [ROW]})
        self.assertLess(page.index('Results here are by test'), page.index('## By thesis'))
        self.assertIn("class is read by the rule stated under that class's heading", page)
        # a row can hold more than one setting: MQ1 (simulation) two organisms, IN1's rounds two models each
        self.assertIn('each row is one test in the setting or settings it names', page)
        self.assertNotIn('one test in one setting', page)

    def test_thesis_counts_are_of_the_rows_naming_a_thesis(self):
        rows = [dict(ROW, id='A'), dict(ROW, id='B', thesis='T1, T2', outcome='mixed'), dict(ROW, id='C', thesis='', outcome='failed')]
        (self.root / 'theories/becoming/results/data').mkdir(parents=True)
        (self.root / tests_page.DATA).write_text(json.dumps({'tests': rows}))
        self.assertEqual(tests_page.thesis_counts(self.root), {'total': 2, 'failed': 1, 'mixed': 1})


class RepositoryDataTests(unittest.TestCase):
    def test_the_rows_counted_as_never_run_have_no_run_date(self):
        rows = json.loads((ROOT / tests_page.DATA).read_text())['tests']
        self.assertTrue(set(tests_page.NEVER_RAN) <= set(tests_page.CLASS_KEYS))
        never = [r for r in rows if r['outcome'] in tests_page.NEVER_RAN]
        self.assertTrue(never)
        self.assertEqual([r['id'] for r in never if r['run']], [])

    def test_the_counts_add_up_to_the_rows_naming_a_thesis(self):
        tallied = tests_page.thesis_counts()
        self.assertEqual(sum(n for k, n in tallied.items() if k != 'total'), tallied['total'])

    def test_the_repository_tests_quote_their_folders(self):
        p = ROOT / tests_page.DATA
        if not p.is_file():
            self.skipTest('no tests data yet')
        data = json.loads(p.read_text())
        self.assertEqual(tests_page.validate(data), [])
        by_id = {r['id']: r for r in data['tests']}
        expected_outcomes = {
            'NASL-B1': 'no-verdict', 'NASL-B2': 'no-verdict', 'NASL-B3': 'no-verdict', 'NASL-B4': 'no-verdict',
            'NASL-B5': 'mixed', 'WL-B123': 'mixed', 'W4-B3': 'passed', 'ER-8SLOT': 'no-verdict',
        }
        for tid, outcome in expected_outcomes.items():
            self.assertIn(tid, by_id)
            self.assertEqual(by_id[tid]['outcome'], outcome, tid)
        self.assertTrue(by_id['NASL-B4']['gloss'].startswith('Collapsed 25–50%'))
        self.assertTrue(by_id['NASL-B5']['gloss'].startswith('Four of eleven'))
        self.assertTrue(by_id['WL-B123']['gloss'].startswith('Two pre-registered checks failed'))


if __name__ == '__main__':
    unittest.main()
