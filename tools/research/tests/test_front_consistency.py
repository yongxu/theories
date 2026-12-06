"""AI-written drift checks for the authored fronts, without rendering them."""
import json
import unittest

from tools.research import live_metrics, navigation


class FrontConsistencyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = live_metrics.ROOT
        cls.metrics = live_metrics.snapshot()
        cls.receipt = json.loads((root / live_metrics.BECOMING_RECEIPT).read_text(encoding='utf-8'))
        cls.pages = {name: (root / 'theories/becoming' / name).read_text(encoding='utf-8')
                     for name in ('topics/CANONICAL-MAP.md', 'topics/CANONICAL-MAP.zh.md',
                                  'results/KERNEL-INDEX.md',
                                  'ONE-PAGE.md', 'ONE-PAGE.zh.md',
                                  'ALIGNMENT-FOUNDATION.md',
                                  'topics/HUMAN-AUDIT-GUIDE.md', 'chapters/08-METHOD.md')}
        cls.map_md = (root / 'MAP.md').read_text(encoding='utf-8')

    def check_line(self, text, prefix, *fields):
        lines = [line for line in text.splitlines() if line.startswith(prefix)]
        self.assertEqual(len(lines), 1, prefix)
        for field in fields:
            self.assertIn(field, lines[0], prefix)

    def test_core_ledger(self):
        lean = live_metrics.lean_metrics()
        self.assertEqual(lean, self.metrics['lean'])
        receipt = self.receipt
        modules = receipt['modules']
        core_names = set(receipt['core_modules'])
        core_theorems = sum(module['theorems'] for module in modules if module['module'] in core_names)
        run = receipt['retained_run']
        utc = receipt['utc']
        self.assertEqual(lean['receipt'], utc)
        self.assertEqual(utc, run.rsplit('/', 1)[-1])
        self.assertEqual(lean['closure_modules'], str(len(receipt['core_closure'])))
        self.assertEqual(lean['core_modules'], str(len(core_names)))
        self.assertEqual(lean['theorems'], f"{sum(module['theorems'] for module in modules):,}")
        self.assertEqual(lean['declarations'], f"{sum(len(module['declarations']) for module in modules):,}")
        closure, core = lean['closure_modules'], lean['core_modules']
        thms, decls = lean['theorems'], lean['declarations']
        canonical = self.pages['topics/CANONICAL-MAP.md']
        self.assertIn('KERNEL-INDEX.md', canonical)
        self.assertIn('CANONICAL-MAP-2026-12-07.md', canonical)
        core_layers = json.loads((live_metrics.ROOT / 'theories/becoming/results/data/core-layers.json').read_text(encoding='utf-8'))
        total_becoming = core_layers['core_summary']['total_becoming_modules']
        kernel_index = self.pages['results/KERNEL-INDEX.md']
        self.check_line(kernel_index, '- **Receipt UTC:**', f'`{utc}`')
        self.check_line(kernel_index, '- **Total `Becoming.*` files:**', f'`{total_becoming}`')
        self.check_line(self.pages['ALIGNMENT-FOUNDATION.md'], '- **`0`-Axiom Core Spine', f'`{utc}`',
                        f'`{closure}` closure modules', f'`{core}` core', f'`{thms}` theorems',
                        f'`{decls}` authored declarations')
        guide = self.pages['topics/HUMAN-AUDIT-GUIDE.md']
        self.check_line(guide, '| [Step 1]', f'`{closure}` closure', f'`{core}` core',
                        f'`{decls}` decls', f'`{thms}` thms')
        self.check_line(guide, '- `status=', f'`receipt_utc= {utc}`')
        self.check_line(guide, '- `closure=', f'`closure= {closure}`', f'`core= {core}`',
                        f"`decls= {lean['declarations_raw']}`", f"`thms= {lean['theorems_raw']}`")
        method = self.pages['chapters/08-METHOD.md'].partition('\n## 3. ')[2].partition('\n## ')[0]
        self.check_line(method, 'At core receipt ', f"[`{lean['receipt']}`](../../../{live_metrics.BECOMING_RECEIPT})",
                        f'held {closure} modules', f' {core} core,', f' {thms} theorems;',
                        f'the {core} core modules held {core_theorems:,} of them', f' {decls} declarations')

    def test_periphery_ledger(self):
        periphery = live_metrics.periphery_metrics()
        self.assertEqual(periphery, self.metrics['periphery'])
        total = periphery['total']
        for name, prefix, total_field in (
            ('results/KERNEL-INDEX.md', '- **Total active modules:**', f'`{total}`'),
            ('ALIGNMENT-FOUNDATION.md', '- **Extended Domains', f'`{total}/{total}` modules'),
            ('topics/HUMAN-AUDIT-GUIDE.md', '- `check_periphery.py --check-stale`', f'"total": {total},'),
        ):
            with self.subTest(page=name):
                self.check_line(self.pages[name], prefix, total_field, f"`{periphery['mathlib']}` Mathlib",
                                f"`{periphery['non_mathlib']}` non-Mathlib")

    def test_no_stale_counts(self):
        for name, text in self.pages.items():
            with self.subTest(page=name):
                self.assertNotRegex(text, r'\b(?:22,388|31,746|22,334|31,655)\b')
        for name in ('topics/CANONICAL-MAP.md', 'topics/CANONICAL-MAP.zh.md'):
            with self.subTest(l0_kernel=name):
                self.assertNotRegex(self.pages[name], r'11`?[- ]?(?:module|模块)[^.\n]*L0-kernel')
        self.assertNotRegex(self.map_md, r'11`?[- ]?module\s+L0-kernel')
        self.assertIn(f"`{self.metrics['periphery']['total']}`-module Extended Domains", self.map_md)
        self.assertIn(f"all {self.metrics['periphery']['total']} verified Extended Domain modules", self.map_md)
        for name in ('ONE-PAGE.md', 'ONE-PAGE.zh.md'):
            for pkg in ('OperationalSpace', 'ConstructiveSynthesis', 'OpenConcern'):
                with self.subTest(page=name, pkg=pkg):
                    self.assertIn(pkg, self.pages[name])
        zh_canon = self.pages['topics/CANONICAL-MAP.zh.md']
        self.assertIn('KERNEL-INDEX.md', zh_canon)
        self.assertIn('CANONICAL-MAP-2026-12-07.zh.md', zh_canon)
        self.assertIn(f"`{self.metrics['periphery']['total']}`", self.pages['results/KERNEL-INDEX.md'])

    def test_repository_runtime_count_is_live(self):
        prefix = '- `(cd experiments/guarded-alignment-runtime'
        filled = f"(`{self.metrics['runtime']['tests']}` tests)"
        text = (live_metrics.ROOT / '_process/navigation/REPOSITORY.md').read_text(encoding='utf-8')
        self.check_line(text, prefix, '(`{{runtime:tests}}` tests)')
        self.assertNotRegex(text, r'\b39\b`?\s+tests\b')
        # The section as the render places it: the field filled, the template left as it is.
        rendered = navigation.readme_repository([], 'README.md')
        self.check_line(rendered, prefix, filled)
        self.assertNotIn('{{', rendered)
        # The rendered fronts (as of the last research-render).
        for name in ('README.md', '_process/BRIEF.md'):
            with self.subTest(page=name):
                page = (live_metrics.ROOT / name).read_text(encoding='utf-8')
                self.assertNotIn('{{runtime:tests}}', page)
                self.check_line(page, prefix, filled)
