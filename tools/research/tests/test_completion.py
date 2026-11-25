import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import completion  # noqa: E402

LEAN = """namespace Becoming

variable {F : Type} (W : Web F)

/-- doc -/
theorem Web.base (h : W.Balances) : True := trivial

theorem Web.next (d : Decidable True) : True :=
  W.base trivial

namespace Inner
theorem deeper : True := Web.next (W := W) (isTrue trivial)
end Inner

end Becoming
"""


class ParserTests(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        path = Path(self.dir.name) / 'M.lean'
        path.write_text(LEAN)
        self.decls = {d['full']: d for d in completion.parse_module(path)}

    def tearDown(self):
        self.dir.cleanup()

    def test_full_names_statements_and_proofs(self):
        self.assertEqual(set(self.decls), {'Becoming.Web.base', 'Becoming.Web.next', 'Becoming.Inner.deeper'})
        self.assertIn('W.Balances', self.decls['Becoming.Web.base']['statement'])
        self.assertIn('W.base', self.decls['Becoming.Web.next']['proof'])

    def test_reading_takes_namespace_and_used_variables(self):
        text = completion.reading(self.decls['Becoming.Web.base'])
        self.assertIn('Web', text)
        self.assertIn('W : Web F', text)

    def test_references_resolve_by_namespace_and_field_notation(self):
        refs = completion._references(self.decls)
        self.assertEqual(refs('Becoming.Web.next'), frozenset({'Becoming.Web.base'}))
        self.assertEqual(refs('Becoming.Inner.deeper'), frozenset({'Becoming.Web.next'}))
        self.assertTrue(completion.reaches(self.decls, 'Becoming.Inner.deeper', 'Becoming.Web.base'))
        self.assertFalse(completion.reaches(self.decls, 'Becoming.Web.base', 'Becoming.Web.next'))

    def test_references_resolve_in_opened_namespaces(self):
        decls = {'Becoming.Other.law': {'proof': 'rfl'},
                 'Becoming.Flow.uses': {'proof': 'law held', 'opens': ['Other']}}
        self.assertEqual(completion._references(decls)('Becoming.Flow.uses'), frozenset({'Becoming.Other.law'}))

    def test_references_drop_projections_after_a_qualified_name(self):
        decls = {'Becoming.Web.base_iff': {'proof': 'Iff.rfl'},
                 'Becoming.Other.uses': {'proof': 'Web.base_iff.mpr held'}}
        self.assertEqual(completion._references(decls)('Becoming.Other.uses'), frozenset({'Becoming.Web.base_iff'}))


class RegisterTests(unittest.TestCase):
    def cov(self):
        return {'rows': [{'id': 'r', 'open_items': [1]}], 'open_register': {'classes': ['further proof', 'philosophical warrant']}}

    def test_logical_premise_needs_meets_unrefuted_and_calibration(self):
        cov = {'rows': [{'id': 'r', 'declarations': ['Becoming.X.a']}],
               'premises': {'items': [{'name': 'decided', 'pattern': r'\bDecidable\b', 'kind': 'logical', 'witnesses': [],
                                       'meets': ['m'], 'unrefuted': [], 'calibration': ['c']}]}}
        decls = {'Becoming.X.a': {'full': 'Becoming.X.a', 'statement': '[Decidable p] : p'}}
        findings, used = completion.k3(cov, decls)
        self.assertEqual(used, {'decided': ['Becoming.X.a']})
        self.assertEqual(len(findings), 1)
        self.assertIn('without unrefuted', findings[0])
        cov['premises']['items'][0]['unrefuted'] = ['u']
        self.assertEqual(completion.k3(cov, decls)[0], [])

    def test_open_register_classes_and_open_parts(self):
        chapter = ('### 8.1 Open items, ranked\n\n1. **A** (further proof; a remark). *Open:* x.\n'
                   '2. **B** (philosophical warrant, §8.5). No formal work.\n3. **A** (guess). x\n\n### 8.2 Next\n')
        findings, items = completion.k7(self.cov(), chapter)
        self.assertEqual([i['class'] for i in items], ['further proof', 'philosophical warrant', 'guess'])
        self.assertTrue(any('class "guess"' in f for f in findings))
        self.assertTrue(any('item 3 (A): no open part' in f for f in findings))
        self.assertTrue(any('"A" listed 2 times' in f for f in findings))

    def test_validation_reports_unknown_names_and_records(self):
        cov = json.loads((ROOT / completion.COVERAGE).read_text())
        cov['rows'][0]['declarations'] = cov['rows'][0]['declarations'] + ['Becoming.no_such_law']
        cov['rows'][0]['records'] = cov['rows'][0]['records'] + ['no-such-record']
        decls = {n: {} for r in cov['rows'] for n in r['declarations'] if n != 'Becoming.no_such_law'}
        decls.update({w: {} for p in cov['premises']['items'] for w in p['witnesses']})
        decls.update({w: {} for p in cov['premises']['items'] for k in ('meets', 'unrefuted', 'calibration') for w in p.get(k, [])})
        decls.update({i: {} for r in cov['rows'] for v in r.get('instances', {}).values() for i in v})
        decls.update({x: {} for c in cov.get('unity', {}).get('constructions', []) for x in c['declarations']})
        decls.update({n: {} for n in cov['ethics_chain']['steps']})
        decls.update({x[k]: {} for x in cov['representation']['natural_number_laws'] for k in ('law', 'dense') if x.get(k)})
        decls.update({a: {} for law in cov.get('shared_laws', []) for a in law['anchors']})
        decls.update({n: {} for n in cov.get('extension_declarations', [])})
        decls.update({n: {} for k, vs in cov.get('extension_instances', {}).items() for n in [k, *vs]})
        records = {r for row in cov['rows'] for r in row['records']} - {'no-such-record'}
        errors = completion.validate(cov, decls, records)
        self.assertEqual(len(errors), 2, errors)

    def test_validation_reports_unknown_and_duplicate_extension_declarations(self):
        cov = json.loads((ROOT / completion.COVERAGE).read_text())
        decls = completion.sources()
        records = {p.stem for p in (ROOT / completion.RECORDS).glob('*.json')}
        existing = cov['extension_declarations'][0]
        cov['extension_declarations'] = cov['extension_declarations'] + ['Becoming.no_such_extension', existing]
        cov['extension_instances'] = {
            cov['rows'][0]['declarations'][0]: [existing],  # not in extension_declarations
            existing: 'not-a-list',
        }
        errors = completion.validate(cov, decls, records)
        self.assertEqual(len(errors), 4, errors)
        self.assertTrue(any('Becoming.no_such_extension' in e for e in errors), errors)
        self.assertTrue(any(f'{existing} listed twice' in e for e in errors), errors)
        self.assertTrue(any('not listed in extension_declarations' in e for e in errors), errors)
        self.assertTrue(any('must be a list of declaration names' in e for e in errors), errors)
        cov['extension_declarations'] = []
        cov.pop('extension_instances', None)
        self.assertTrue(any('non-empty list' in e for e in completion.validate(cov, decls, records)))

    def test_validation_reports_unknown_shared_law_anchors(self):
        cov = json.loads((ROOT / completion.COVERAGE).read_text())
        decls = completion.sources()
        records = {p.stem for p in (ROOT / completion.RECORDS).glob('*.json')}
        cov['shared_laws'] = cov['shared_laws'] + [{'id': 'none', 'name': 'None', 'statement': '', 'anchors': ['Becoming.no_such_anchor']}]
        errors = completion.validate(cov, decls, records)
        self.assertEqual(errors, ['coverage: shared law none: anchor Becoming.no_such_anchor is not a declaration of the core'])


class RepositoryTests(unittest.TestCase):
    def test_the_coverage_file_validates_against_the_core(self):
        result = completion.evaluate()
        self.assertEqual(result['errors'], [])
        self.assertEqual(set(result['met']), {'K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7'})
        self.assertTrue(all(result['met'].values()), result['findings'])
        ext = result.get('extension_audit')
        self.assertIsNotNone(ext)
        self.assertGreaterEqual(len(ext['modules']), 27)
        self.assertGreaterEqual(ext['total'], 59)
        self.assertEqual(ext['passing'] + ext['failing'], ext['total'])
        for k in ('K1', 'K2', 'K3', 'K4', 'K5'):
            self.assertEqual(ext['met'][k], not ext['findings'][k])
        report = completion.render_report(result)
        self.assertIn('## Alignment Spine Extension Audit (Nov 23–25 Core Modules)', report)
        self.assertIn('natural_number_laws', report)


class ExchangeFormTests(unittest.TestCase):
    """K3's tying premises: a central statement whose binders take one needs a form over the exchange."""

    def cov(self, forms):
        return {'rows': [{'id': 'r', 'declarations': ['Becoming.law', 'Becoming.about']}],
                'premises': {'items': [{'name': 'balance', 'pattern': r'\bBalances\b|\.Balanced\b'},
                                       {'name': 'dissipation', 'pattern': r'\bDissipative\b'}],
                             'tying': ['balance'], 'exchange_forms': forms}}

    def decls(self):
        return {
            'Becoming.law': {'statement': 'theorem law (balances : L.Balances W) (d : L.Dissipative) : True',
                             'proof': 'trivial'},
            'Becoming.about': {'statement': 'theorem about : w.Balanced ↔ True', 'proof': 'Iff.rfl'},
            'Becoming.form': {'statement': 'theorem form (d : w.withRest.flow.Dissipative) : True',
                              'proof': 'law withRest_balanced d'},
            'Becoming.bad': {'statement': 'theorem bad (b : w.Balanced) : True', 'proof': 'law b'},
            'Becoming.unrelated': {'statement': 'theorem unrelated : True', 'proof': 'trivial'},
        }

    def test_binders_stop_at_the_type(self):
        self.assertEqual(completion._binders('theorem t (a : A) {b : B} : C a := x').strip(), '(a : A) {b : B}')

    def test_a_form_is_checked_and_its_kept_states_reported(self):
        findings, found, kept = completion.exchange_forms(self.cov({'Becoming.law': 'Becoming.form'}), self.decls())
        self.assertEqual(findings, [])
        self.assertEqual(found, {'Becoming.law': 'Becoming.form'})
        self.assertEqual(kept, {'dissipation': ['Becoming.form']})

    def test_a_statement_about_a_premise_needs_no_form(self):
        _, found, _ = completion.exchange_forms(self.cov({'Becoming.law': 'Becoming.form'}), self.decls())
        self.assertNotIn('Becoming.about', found)

    def test_missing_premise_taking_and_unused_forms_are_found(self):
        for forms, words in (({}, 'lists no form'), ({'Becoming.law': 'Becoming.bad'}, 'still takes balance'),
                             ({'Becoming.law': 'Becoming.unrelated'}, 'does not use it'),
                             ({'Becoming.law': 'Becoming.absent'}, 'not a declaration')):
            findings, _, _ = completion.exchange_forms(self.cov(forms), self.decls())
            self.assertEqual(len(findings), 1, findings)
            self.assertIn(words, findings[0])


class ConnectivityHardeningTests(unittest.TestCase):
    """K1 and K2 must never silently skip missing declarations or pass on stale connectivity data."""

    def base_inputs(self):
        cov = {
            'rows': [{'id': 'r', 'declarations': ['Becoming.X.law'], 'status': 'proved'}],
            'unity': {'definitional': [], 'constructions': []},
        }
        decls = {'Becoming.X.law': {'full': 'Becoming.X.law', 'layer': 'core', 'kind': 'theorem'}}
        conn = {
            'core_receipt_at_commit': '20261125T073030.514409Z',
            'tracked_modules': 2,
            'sources_match_commit': True,
            'theorems': {'Becoming.X.law': 'statement on Process/Frame/Run/Trace'},
            'components': {'theorems_outside_the_main_component': []},
            'families_reach_each_other': {},
        }
        receipt = {
            'utc': '20261125T073030.514409Z',
            'modules': [{'module': 'Becoming.A'}, {'module': 'Becoming.B'}],
        }
        return cov, decls, conn, receipt

    def test_fresh_connectivity_and_present_declaration_pass(self):
        cov, decls, conn, receipt = self.base_inputs()
        self.assertEqual(completion.k1(cov, decls, conn, receipt), [])
        self.assertEqual(completion.k2(cov, decls, conn, receipt), [])

    def test_missing_declaration_from_connectivity_is_reported_in_k1_and_k2(self):
        cov, decls, conn, receipt = self.base_inputs()
        conn['theorems'] = {}
        f1 = completion.k1(cov, decls, conn, receipt)
        f2 = completion.k2(cov, decls, conn, receipt)
        self.assertEqual(len(f1), 1, f1)
        self.assertIn('missing from THEOREM-CONNECTIVITY.json', f1[0])
        self.assertEqual(len(f2), 1, f2)
        self.assertIn('missing from THEOREM-CONNECTIVITY.json', f2[0])

    def test_stale_connectivity_receipt_and_module_count_are_reported(self):
        cov, decls, conn, receipt = self.base_inputs()
        conn['core_receipt_at_commit'] = '20261106T135137.430317Z'
        conn['tracked_modules'] = 1
        conn['sources_match_commit'] = False
        f1 = completion.k1(cov, decls, conn, receipt)
        f2 = completion.k2(cov, decls, conn, receipt)
        for findings in (f1, f2):
            joined = '\n'.join(findings)
            self.assertIn('connectivity measure is stale', joined)
            self.assertIn('module count mismatch', joined)
            self.assertIn('sources_match_commit=False', joined)

    def test_empty_receipt_missing_sources_match_and_missing_components_fail_closed(self):
        cov, decls, conn, receipt = self.base_inputs()
        self.assertTrue(any('missing utc or modules' in f for f in completion.connectivity_freshness(conn, {})))
        conn_no_flag = dict(conn)
        conn_no_flag.pop('sources_match_commit')
        self.assertTrue(any('sources_match_commit=None' in f for f in completion.connectivity_freshness(conn_no_flag, receipt)))
        conn_no_comp = dict(conn)
        conn_no_comp.pop('components')
        f2 = completion.k2(cov, decls, conn_no_comp, receipt)
        self.assertTrue(any('missing components.theorems_outside_the_main_component' in f for f in f2), f2)

    def test_extension_audit_exposes_apart_missing_and_unwrapped_findings(self):
        cov, decls, conn, receipt = self.base_inputs()
        cov.update({
            'premises': {
                'items': [{'name': 'balance', 'pattern': r'\bBalances\b', 'witnesses': ['Becoming.W.wit']}],
                'tying': ['balance'],
                'exchange_forms': {},
            },
            'representation': {'choices': [], 'natural_number_laws': []},
            'enclosure': {'parameters': []},
            'extension_declarations': [
                'Becoming.Ext.clean',
                'Becoming.Ext.apart_law',
                'Becoming.Ext.missing_conn',
                'Becoming.Ext.unwrapped',
            ],
        })
        decls.update({
            'Becoming.Ext.clean': {'full': 'Becoming.Ext.clean', 'module': 'Becoming.Ext', 'layer': 'core', 'statement': 'theorem clean : True', 'proof': 'trivial'},
            'Becoming.Ext.apart_law': {'full': 'Becoming.Ext.apart_law', 'module': 'Becoming.Ext', 'layer': 'core', 'statement': 'theorem apart_law : True', 'proof': 'trivial'},
            'Becoming.Ext.missing_conn': {'full': 'Becoming.Ext.missing_conn', 'module': 'Becoming.Ext', 'layer': 'core', 'statement': 'theorem missing_conn : True', 'proof': 'trivial'},
            'Becoming.Ext.unwrapped': {'full': 'Becoming.Ext.unwrapped', 'module': 'Becoming.Ext', 'layer': 'core', 'statement': 'theorem unwrapped (h : L.Balances W) : True', 'proof': 'trivial'},
        })
        conn['theorems'].update({
            'Becoming.Ext.clean': 'statement on Process/Frame/Run/Trace',
            'Becoming.Ext.apart_law': 'apart: own vocabulary',
            'Becoming.Ext.unwrapped': 'statement on World/Flow/Web',
        })
        audit = completion.extension_audit(cov, decls, conn, '', receipt)
        self.assertEqual(audit['total'], 4)
        self.assertEqual(audit['passing'], 1)
        self.assertEqual(audit['failing'], 3)
        self.assertEqual(audit['passing_declarations'], ['Becoming.Ext.clean'])
        self.assertEqual(
            audit['failing_declarations'],
            ['Becoming.Ext.apart_law', 'Becoming.Ext.missing_conn', 'Becoming.Ext.unwrapped'],
        )
        self.assertFalse(audit['met']['K1'])
        self.assertFalse(audit['met']['K2'])
        self.assertFalse(audit['met']['K3'])
        self.assertTrue(any('apart_law' in f and 'apart' in f for f in audit['findings']['K1']))
        self.assertTrue(any('missing_conn' in f and 'missing from THEOREM-CONNECTIVITY.json' in f for f in audit['findings']['K1']))
        self.assertTrue(any('missing_conn' in f and 'missing from THEOREM-CONNECTIVITY.json' in f for f in audit['findings']['K2']))
        self.assertTrue(any('unwrapped' in f and 'takes balance' in f for f in audit['findings']['K3']))

        # Stale connectivity must invalidate individual passes as well
        stale_conn = dict(conn, core_receipt_at_commit='20261106T135137.430317Z')
        stale_audit = completion.extension_audit(cov, decls, stale_conn, '', receipt)
        self.assertEqual(stale_audit['passing'], 0)
        self.assertFalse(stale_audit['per_declaration']['Becoming.Ext.clean']['passed'])

    def _ext_inputs(self, cov, decls):
        ext_cov = dict(cov)
        ext_cov.update({
            'premises': {'items': [], 'tying': [], 'exchange_forms': {}},
            'representation': {'choices': [], 'natural_number_laws': []},
            'enclosure': {'parameters': []},
            'extension_declarations': ['Becoming.X.law'],
        })
        ext_decls = dict(decls)
        ext_decls['Becoming.X.law'] = dict(
            decls['Becoming.X.law'],
            module='Becoming.X',
            statement='theorem law : True',
            proof='trivial',
        )
        return ext_cov, ext_decls

    def test_changed_lean_source_sha256_fails_freshness(self):
        cov, decls, conn, receipt = self.base_inputs()
        ext_cov, ext_decls = self._ext_inputs(cov, decls)
        with tempfile.TemporaryDirectory() as tmp:
            lean_file = Path(tmp) / completion.LEAN_ROOT / 'Becoming' / 'A.lean'
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            original = b'-- original source\n'
            lean_file.write_bytes(original)
            receipt['source_paths'] = {'Becoming.A': 'Becoming/A.lean'}
            receipt['source_sha256'] = {'Becoming.A': hashlib.sha256(original).hexdigest()}
            with mock.patch.object(completion, 'ROOT', Path(tmp)):
                self.assertEqual(completion.connectivity_freshness(conn, receipt), [])
                self.assertEqual(completion.k1(cov, decls, conn, receipt), [])
                self.assertEqual(completion.k2(cov, decls, conn, receipt), [])
                self.assertEqual(completion.extension_audit(ext_cov, ext_decls, conn, '', receipt)['passing'], 1)
                lean_file.write_bytes(b'-- modified source\n')
                fresh = completion.connectivity_freshness(conn, receipt)
                self.assertEqual(len(fresh), 1, fresh)
                self.assertIn('Lean source file(s) changed', fresh[0])
                self.assertTrue(any('Lean source file(s) changed' in f for f in completion.k1(cov, decls, conn, receipt)))
                self.assertTrue(any('Lean source file(s) changed' in f for f in completion.k2(cov, decls, conn, receipt)))
                audit = completion.extension_audit(ext_cov, ext_decls, conn, '', receipt)
                self.assertEqual(audit['passing'], 0)
                self.assertFalse(audit['per_declaration']['Becoming.X.law']['passed'])

    def test_family_direction_missing_or_false_fails_k2_and_extension_audit(self):
        for reach_map, expected_word in (
            ({}, 'is missing'),
            ({'World reaches Process family': False}, 'is false'),
        ):
            cov, decls, conn, receipt = self.base_inputs()
            cov['unity'] = {'definitional': ['World reaches Process family'], 'constructions': []}
            ext_cov, ext_decls = self._ext_inputs(cov, decls)
            conn['families_reach_each_other'] = reach_map
            f2 = completion.k2(cov, decls, conn, receipt)
            self.assertTrue(any('World reaches Process family' in f and expected_word in f for f in f2), f2)
            audit = completion.extension_audit(ext_cov, ext_decls, conn, '', receipt)
            self.assertFalse(audit['met']['K2'])
            self.assertEqual(audit['passing'], 0)
            self.assertFalse(audit['per_declaration']['Becoming.X.law']['passed'])
            self.assertTrue(any('World reaches Process family' in f and expected_word in f for f in audit['findings']['K2']))

    def test_periphery_outside_main_component_fails_k2_and_extension_audit(self):
        cov, decls, conn, receipt = self.base_inputs()
        ext_cov, ext_decls = self._ext_inputs(cov, decls)
        conn['periphery'] = {'theorems_outside_the_main_component': ['Becoming.X.law']}
        f2 = completion.k2(cov, decls, conn, receipt)
        self.assertTrue(any('lies outside the main dependency component' in f for f in f2), f2)
        audit = completion.extension_audit(ext_cov, ext_decls, conn, '', receipt)
        self.assertFalse(audit['met']['K2'])
        self.assertEqual(audit['passing'], 0)
        self.assertFalse(audit['per_declaration']['Becoming.X.law']['passed'])
        self.assertTrue(any('lies outside the main dependency component' in f for f in audit['findings']['K2']))


if __name__ == '__main__':
    unittest.main()
