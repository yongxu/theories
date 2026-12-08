"""Unit tests for navigation.tiered_spine_lines tier classification."""
import unittest

from tools.research import navigation, registry


def _rec(ident, deps=(), proof_bindings=(), references=(), counterexamples=()):
    return {
        'id': ident,
        'status': 'recorded-checked',
        'kind': 'theorem',
        'family': 'F01',
        'title': {'en': f'{ident} title'},
        'canonical_source': f'theories/{ident}.md',
        '_record_path': f'theories/results/records/{ident}.json',
        'dependencies': [{'id': d, 'relation': 'uses'} for d in deps],
        'proof_bindings': list(proof_bindings),
        'references': list(references),
        'counterexamples': list(counterexamples),
    }


class TieredSpineLinesTests(unittest.TestCase):
    def test_synthetic_in_degree_and_bindings_populate_tiers(self):
        # high-deg-law has 15 dependents -> Tier 0
        # tier1-cex has 8 dependents and 1 counterexample -> Tier 1
        # pb-kernel has 0 dependents but proof_bindings source in Becoming/Kernel/ -> Tier 0
        # ref-opspace has 0 dependents but references path in OperationalSpace -> Tier 0
        # leaf is Tier 2
        records = [
            _rec('high-deg-law'),
            _rec('tier1-cex', counterexamples=['cex-1']),
            _rec(
                'pb-kernel',
                proof_bindings=[
                    {
                        'source': 'experiments/lean/Becoming/Kernel/Modal.lean',
                        'receipt': 'experiments/lean/becoming-verification.json',
                    }
                ],
            ),
            _rec(
                'ref-opspace',
                references=[
                    {
                        'path': 'experiments/lean/OperationalSpace/Base.lean',
                        'role': 'proof',
                        'declarations': ['OperationalSpace.Base.law'],
                    }
                ],
            ),
        ]
        for i in range(15):
            deps = ['high-deg-law'] + (['tier1-cex'] if i < 8 else [])
            records.append(_rec(f'leaf-{i}', deps=deps))

        text = registry.finish(navigation.tiered_spine_lines(records, 'RESULTS.md'))
        self.assertIn('**Tier 0 Mother Laws (`3`)**', text)
        self.assertIn('**Tier 1 Core Counterexamples & Pillars (`1`)**', text)
        self.assertIn('**Tier 2 Leaf Corollaries & Domain Instances (`15`)**', text)
        self.assertIn('| `high-deg-law` |', text)
        self.assertIn('| `pb-kernel` |', text)
        self.assertIn('| `ref-opspace` |', text)
        self.assertIn('| `tier1-cex` |', text)

    def test_live_records_populate_tier0_and_tier1(self):
        records, errors = registry.load_records()
        self.assertEqual(errors, [])
        text = registry.finish(navigation.tiered_spine_lines(records, 'RESULTS.md'))
        self.assertNotIn('**Tier 0 Mother Laws (`0`)**', text)
        self.assertNotIn('**Tier 1 Core Counterexamples & Pillars (`0`)**', text)
        self.assertIn('### Tier 0 — Core Mother Laws (', text)
        self.assertIn('### Tier 1 — Core Counterexamples & Constructive Pillars (', text)


if __name__ == '__main__':
    unittest.main()
