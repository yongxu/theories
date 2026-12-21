import json
from pathlib import Path
import unittest

from returning import read_table, replacements, summarize


class ReturningTest(unittest.TestCase):
    def test_sparse_unordered_and_same_prompt(self):
        result = summarize([
            ('a', 10, 'Yes'), ('a', 3, 'No'), ('a', 7, 'No'),
            ('b', 3, 'No'), ('b', 3, 'Yes'), ('b', 9, 'No'),
            ('c', 1, 'No'), ('d', 6, 'No'), ('d', 7, 'No')])
        self.assertEqual((result['repeated_cells'], result['mixed_cells']), (1, 1))
        self.assertEqual(result['no_repeated_cells']['sources'], 3)
        whole = result['all_sources']
        self.assertEqual(whole['first_no'], dict(total=3, once=1, continued_same=1, later_other=1))
        self.assertEqual(whole['first_yes']['later_other'], 1)
        self.assertEqual(whole['no_before_first_yes'], {'2': 1, 'none': 2})
        self.assertEqual([r['hidden'] for r in whole['filters']], [3, 1, 0])
        self.assertEqual([r['usable_lost'] for r in whole['filters']], [1, 1, 0])

    def test_public_totals_conserve_sources(self):
        data = json.loads(Path(__file__).with_name('counts.json').read_text())
        for cohort in [data['all_sources'], data['no_repeated_cells']]:
            first = cohort['first_no']
            self.assertEqual(cohort['sources'], first['total'] + cohort['first_yes']['total'])
            for group in [first, cohort['first_yes']]:
                self.assertEqual(group['total'], group['once'] + group['continued_same'] + group['later_other'])
            dist = cohort['no_before_first_yes']
            self.assertEqual(sum(dist.values()), first['total'])
            for f in cohort['filters']:
                lost = sum(n for k, n in dist.items() if k != 'none' and int(k) >= f['k'])
                self.assertEqual(f['sources_lost'], lost)
                self.assertLessEqual(lost, f['usable_lost'])
                self.assertLessEqual(f['usable_lost'], f['hidden'])

    def test_unexpected_input_is_not_a_negative_report(self):
        with self.assertRaises(ValueError):
            list(read_table(b'unknown version'))
        for row in [('', 2, 'Yes'), ('a', 16, 'Yes'), ('a', 15, '')]:
            with self.assertRaises(ValueError):
                summarize([row])
        with self.assertRaises(ValueError):
            replacements('no areas')
        self.assertEqual(replacements('o.s.r <- c("a","b","c")'), {'a', 'b', 'c'})
