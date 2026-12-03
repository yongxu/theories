"""Nested receipts retain strict ownership and freshness in both shared verifiers."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from tools.research import check_foundation_freeze as freeze
from tools.research.lean_receipts import normalize_sources

ROOT = Path(__file__).resolve().parents[3]
DRIVER = ROOT / 'experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py'


class NestedReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        spec = importlib.util.spec_from_file_location('periphery_nested_test', DRIVER)
        self.driver = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.driver)
        patcher = mock.patch.object(self.driver, 'LEAN_ROOT', self.root)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.entry = dict(module='Example', source='core.lean', receipt='receipt.json',
                          mathlib=True, layer='L1-L3-constructive', toolchain='test-toolchain')
        self.receipt = dict(schema_version=3, package='Example', status='passed',
                            toolchain='test-toolchain', modules={})
        for name, path in [('Core', 'core.lean'), ('Phase', 'phase.lean')]:
            raw = f'-- {name}\n'.encode()
            (self.root / path).write_bytes(raw)
            self.receipt['modules'][name] = dict(file=path, sha256=hashlib.sha256(raw).hexdigest())
        (self.root / 'manifest.json').write_text(json.dumps(dict(modules=[self.entry])))
        self.spec = dict(paths=dict(periphery_manifest='manifest.json'), freeze_bar=[dict(
            id='bar_3_three_tier_contracts', tier_b=dict(expected_entries=1,
            expected_mathlib_entries=1, expected_non_mathlib_entries=0))])

    def audit(self, receipt, passed):
        path = self.root / 'receipt.json'
        raw = json.dumps(receipt).encode()
        path.write_bytes(raw)
        driver = self.driver.audit_entry(self.entry, 'test-toolchain')
        errors = []
        report = freeze.check_tier_b_periphery(self.root, self.spec, errors)
        self.assertEqual(not driver['stale'], passed, driver)
        self.assertEqual(report['stale_count'] == 0, passed, (report, errors))
        self.assertEqual(path.read_bytes(), raw)

    def test_nested_receipt_is_validated_without_mutation(self):
        before = copy.deepcopy(self.receipt)
        normalized = normalize_sources(self.receipt, 'Example', 'core.lean')
        self.assertEqual(normalized['source_paths'],
                         dict(Core='core.lean', Phase='phase.lean', Example='core.lean'))
        self.assertEqual(self.receipt, before)
        self.audit(self.receipt, True)

    def test_both_module_hashes_are_checked(self):
        for name in ('Core', 'Phase'):
            with self.subTest(module=name):
                receipt = copy.deepcopy(self.receipt)
                receipt['modules'][name]['sha256'] = '0' * 64
                self.audit(receipt, False)

    def test_schema_four_binds_both_workspace_relative_sources(self):
        self.receipt['schema_version'] = 4
        self.audit(self.receipt, True)
        for entry in self.receipt['modules'].values():
            path = self.root / entry['file']
            with self.subTest(source=path.name):
                original = path.read_bytes()
                path.write_bytes(original + b'-- changed\n')
                self.audit(self.receipt, False)
                path.write_bytes(original)
        self.audit(dict(self.receipt, schema_version=5), False)

    def test_unversioned_package_relative_receipt_is_strict_and_unchanged(self):
        self.entry['source'] = 'example/Example.lean'
        (self.root / 'example/Example').mkdir(parents=True)
        receipt = dict(package='Example', status='passed', toolchain='test-toolchain', modules={})
        for name, path in [('Example', 'Example.lean'), ('Example.Phase', 'Example/Phase.lean')]:
            raw = f'-- {name}\n'.encode()
            (self.root / 'example' / path).write_bytes(raw)
            receipt['modules'][name] = dict(file=path, sha256=hashlib.sha256(raw).hexdigest())
        (self.root / 'manifest.json').write_text(json.dumps(dict(modules=[self.entry])))
        before = copy.deepcopy(receipt)
        normalized = normalize_sources(receipt, 'Example', self.entry['source'])
        self.assertEqual(normalized['source_paths'],
                         {'Example': 'example/Example.lean', 'Example.Phase': 'example/Example/Phase.lean'})
        self.assertEqual(receipt, before)
        self.audit(receipt, True)
        for name in receipt['modules']:
            changed = copy.deepcopy(receipt)
            changed['modules'][name]['sha256'] = '0' * 64
            self.audit(changed, False)
        for path in ('../Example.lean', '/Example.lean', './Example.lean',
                     'example/Example.lean', 'Example/Phase.lean'):
            changed = copy.deepcopy(receipt)
            changed['modules']['Example']['file'] = path
            self.audit(changed, False)
        for change in (dict(package='Other'), dict(schema_version=2),
                       dict(schema_version=None), dict(source_paths=None),
                       dict(modules={'Other': receipt['modules']['Example']})):
            self.audit(dict(receipt, **change), False)

    def test_invalid_nested_ownership_and_bindings_are_rejected(self):
        changes = [dict(package='Other'), dict(schema_version=2), dict(modules={})]
        for field, value in [('file', '../core.lean'), ('file', '/core.lean'),
                             ('file', './core.lean'), ('file', 'missing.lean'),
                             ('file', 'phase.lean'), ('sha256', None), ('sha256', 'bad')]:
            receipt = copy.deepcopy(self.receipt)
            receipt['modules']['Core'][field] = value
            changes.append(receipt)
        changes.extend([dict(modules={'Core': None}), dict(modules={'Core': {}})])
        for change in changes:
            with self.subTest(change=change):
                self.audit(dict(self.receipt, **change), False)

    def test_partial_legacy_fields_never_fall_back_to_nested_bindings(self):
        for key in ('bridge_module', 'source_paths', 'source_sha256'):
            with self.subTest(field=key):
                receipt = dict(self.receipt, **{key: None})
                self.assertIs(normalize_sources(receipt, 'Example', 'core.lean'), receipt)
                self.audit(receipt, False)

    def test_nested_dependencies_order_refreshes_using_recorded_hashes(self):
        self.receipt['modules']['Other'] = dict(file='other.lean', sha256='0' * 64)
        (self.root / 'other.lean').write_text('-- changed\n')
        (self.root / 'receipt.json').write_text(json.dumps(self.receipt))
        other = dict(module='Other', source='other.lean', receipt='absent.json')
        self.assertEqual(self.driver.read_before([self.entry, other]),
                         {'Example': {'Other'}, 'Other': set()})


class CognitiveRegistrationTests(unittest.TestCase):
    def test_only_the_exact_additive_registration_is_allowed(self):
        path = DRIVER.parent / 'cognitive-attractors/check_cognitive_attractors.py'
        spec = importlib.util.spec_from_file_location('cognitive_registration_test', path)
        checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(checker)
        before = b'[[lean_lib]]\nname = "Other"\n\n'
        block = (b'[[lean_lib]]\nname = "CognitiveAttractors"\n'
                 b'srcDir = "cognitive-attractors"\n'
                 b'roots = ["CognitiveAttractorsCore", "CognitiveAttractorsPhaseTransitions"]\n\n')
        self.assertTrue(checker.is_additive_registration(before, before + block))
        for after in (before, before + block * 2, before + block + b'# unrelated\n',
                      before.replace(b'Other', b'Changed') + block,
                      before + block.replace(b'CognitiveAttractorsCore', b'WrongRoot')):
            self.assertFalse(checker.is_additive_registration(before, after))


if __name__ == '__main__':
    unittest.main()
