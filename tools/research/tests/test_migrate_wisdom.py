"""WS Stage 4B: exercise the inverse, the actual renderers, and every failure wall."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools.research import atlas, lineage, live_metrics, migrate_wisdom as migration, wisdom, wisdom_ir


class Stage4RoundTrip(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle = migration.load_live_bundle() if migration.live_cutover_ready() else migration.migrate()
        cls.original, _ = migration.snapshot(migration.ROOT)
        cls.system = next(migration.systems(cls.bundle))
        cls.folder = cls.system['pass']

    def assert_all_five(self, checks):
        self.assertEqual(set(checks), {'bijection', 'absent_lists', 'paradigm_strings',
                                       'crests_and_firewall_2', 'byte_for_byte_pages'})
        self.assertTrue(all(result['passed'] for result in checks.values()), checks)

    def assert_rejected(self, bundle, check):
        checks = migration.verify(bundle=bundle)
        self.assertFalse(checks[check]['passed'], checks)
        self.assertTrue(checks[check]['error'])

    def test_inverse_needs_no_files(self):
        archive_group_ids = {g['id'] for g in self.original['groups']}
        with patch.object(Path, 'open', side_effect=AssertionError('inverse attempted file I/O')):
            restored = migration.reconstruct(self.bundle)
        filtered = {
            **restored,
            'groups': [g for g in restored['groups'] if g['id'] in archive_group_ids],
            'correspondences': [e for e in restored['correspondences'] if e['group'] in archive_group_ids],
        }
        self.assertEqual(filtered, self.original)

    def test_report_covers_exact_gaps_source_hashes_and_all_five(self):
        checks = migration.verify()
        self.assert_all_five(checks)
        report = migration.report(self.bundle, checks)
        counts = report['counts']
        self.assertGreaterEqual(counts['groups'], 28)
        self.assertGreaterEqual(counts['crosswalk_sayings'], 1187)
        self.assertEqual(counts['crosswalk_sayings'], counts['crosswalk_links'])
        self.assertEqual((counts['bilingual_paradigms'], counts['localized_paradigm_strings']), (48, 96))
        self.assertEqual(counts['paradigm_sayings'], 202)
        self.assertEqual(set(migration.SOURCES), {'correspondences', 'ir'})
        expected_hashes = {
            path.name: hashlib.sha256(
                (migration.ROOT / (path if (migration.ROOT / path).is_file() else migration.HISTORY / path.name)).read_bytes()
            ).hexdigest()
            for path in migration.SOURCES.values()
        }
        self.assertEqual(report['source_sha256'], expected_hashes)
        gaps = report['schema_gaps']
        for field in ('targets[].anchor', 'targets[].part', 'targets[].role', 'targets[].says.en', 'same_as', 'absence.searched'):
            self.assertIn(field, gaps['crosswalk_link'])
        self.assertIn('coverage.present[].where', gaps['crosswalk_read'])
        self.assertTrue(all(row.get('lean_anchors') == [] for row in self.original['ir']['normative_commitments']))

    def test_deleting_a_claim_and_its_link_fails_bijection(self):
        broken = copy.deepcopy(self.bundle)
        row = broken[self.folder + '/sayings.jsonl'].pop()
        broken[self.folder + '/links.jsonl'].pop()
        broken[migration.MANIFEST]['crosswalk_order'].remove(row['id'][2:])
        self.assert_rejected(broken, 'bijection')

    def test_duplicate_link_does_not_hide_a_missing_link(self):
        broken = copy.deepcopy(self.bundle)
        links = broken[self.folder + '/links.jsonl']
        links[0] = links[1]
        self.assert_rejected(broken, 'bijection')

    def test_present_and_absent_quotes_are_distinct_from_sense(self):
        rows = [row for path, values in self.bundle.items() if path.endswith('/sayings.jsonl') for row in values]
        sayings = {row['id']: row for row in rows}
        for entry in self.original['correspondences']:
            saying = sayings['s-' + entry['id']]
            self.assertEqual((saying['text'], saying['sense']), (entry['quote'] or '', entry['sense']))

    def test_absent_line_in_one_pass_fails(self):
        broken = copy.deepcopy(self.bundle)
        broken[self.folder + '/read.json']['absent'][0]['why'] += ' changed'
        self.assert_rejected(broken, 'absent_lists')

    def test_fragments_keep_separators_and_do_not_split_parenthetical_or_quoted_clauses(self):
        for text, pieces in [('one (a; b);  two', ['one (a; b);  ', 'two']),
                             ('甲「內；文」；乙、丙', ['甲「內；文」；', '乙、丙'])]:
            self.assertEqual(list(migration.fragments(text)), pieces)
        self.assertEqual(list(migration.fragments('DPI, quantum (A, B)', list_style=True)), ['DPI, ', 'quantum (A, B)'])

    def test_each_string_is_recovered_only_from_its_linked_glosses(self):
        broken = copy.deepcopy(self.bundle)
        row = broken[migration.ROSETTA_PASS + '/sayings.jsonl'][0]
        lang, = row['sense']
        row['sense'][lang] = row['sense'][lang][:-1]
        inv = migration.restore_rosetta(broken)['invariants'][0]
        paradigm = broken[migration.ROSETTA_PASS + '/links.jsonl'][0]['paradigm']
        self.assertEqual(len(inv['paradigms'][paradigm][lang]) + 1,
                         len(self.original['rosetta']['invariants'][0]['paradigms'][paradigm][lang]))
        self.assert_rejected(broken, 'paradigm_strings')

    def test_fragment_order_is_explicit_and_rejects_duplicate_positions(self):
        broken = copy.deepcopy(self.bundle)
        links = broken[migration.ROSETTA_PASS + '/links.jsonl']
        links.reverse()
        self.assertEqual(migration.restore_rosetta(broken), self.original['rosetta'])
        fragment = next(row for row in links if row['position'] == 1)
        fragment['position'] = 0
        self.assert_rejected(broken, 'paradigm_strings')

    def test_crest_injected_as_text_or_rendering_is_not_a_saying(self):
        for example, field in [(self.original['rosetta']['invariants'][0]['classical_zh'], 'text'),
                               (self.original['ir']['firewalls'][0]['crest']['text'], 'renderings')]:
            with self.subTest(field=field):
                broken = copy.deepcopy(self.bundle)
                row = broken[self.folder + '/sayings.jsonl'][0]
                row[field] = example if field == 'text' else [{'lang': 'lzh', 'text': example}]
                self.assert_rejected(broken, 'crests_and_firewall_2')

    def test_losing_coined_flag_fails_even_if_text_is_unchanged(self):
        broken = copy.deepcopy(self.bundle)
        wid = broken[migration.MANIFEST]['wisdoms']['invariants'][0]
        broken[f'wisdoms/{wid}.json']['crest']['coined'] = False
        self.assert_rejected(broken, 'crests_and_firewall_2')

    def test_firewall_rejects_anchors_even_if_present_in_the_source(self):
        broken = copy.deepcopy(self.bundle)
        wid = broken[migration.MANIFEST]['wisdoms']['normative_commitments'][0]
        broken[f'wisdoms/{wid}.json']['lean_anchors'] = ['not-a-proof-of-a-value']
        self.assert_rejected(broken, 'crests_and_firewall_2')
        source = copy.deepcopy(self.original)
        source['ir']['normative_commitments'][0]['lean_anchors'] = ['not-a-proof-of-a-value']
        with self.assertRaisesRegex(ValueError, 'Firewall 2'):
            migration.project(source)

    def test_single_changed_page_byte_fails_and_names_that_page(self):
        actual_render = migration.render_pages
        changed = 'theories/becoming/daoli/DAOLI-ROSETTA.zh.md'

        def changed_render(root, restored):
            pages = actual_render(root, restored)
            pages[changed] = pages[changed].replace('\n', '\r\n', 1)
            return pages

        with patch.object(migration, 'render_pages', changed_render):
            result = migration.verify(bundle=self.bundle)
        self.assertEqual(result['byte_for_byte_pages'], {'passed': False, 'error': 'Different page bytes: ' + changed})
        self.assertTrue(all(value['passed'] for key, value in result.items() if key != 'byte_for_byte_pages'))

    def test_cli_export_reload_and_verify(self):
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([sys.executable, '-B', migration.__file__, '--out', tmp, '--verify'],
                           check=True, capture_output=True, text=True)
            self.assertTrue((Path(tmp) / 'systems/lineage/meta-attractor.json').is_file())
            loaded = migration.load_bundle(tmp)
            self.assertEqual(loaded, self.bundle)
            archive_group_ids = {g['id'] for g in self.original['groups']}
            restored = migration.reconstruct(loaded)
            filtered = {
                **restored,
                'groups': [g for g in restored['groups'] if g['id'] in archive_group_ids],
                'correspondences': [e for e in restored['correspondences'] if e['group'] in archive_group_ids],
            }
            self.assertEqual(filtered, self.original)
            self.assert_all_five(migration.verify(bundle=loaded))
            with self.assertRaisesRegex(ValueError, 'empty directory'):
                migration.export_bundle(loaded, tmp)

    def test_export_refuses_live_wisdom_store(self):
        with self.assertRaisesRegex(ValueError, 'live store'):
            migration.export_bundle(self.bundle, migration.ROOT / migration.RESULTS / 'wisdom')

    def test_stage4b_cutover_retired_paths_provenance_and_readers(self):
        self.assertTrue(migration.live_cutover_ready(), 'Stage 4B live wisdom store cutover should be active')
        provenance = json.loads((migration.ROOT / migration.HISTORY / 'PROVENANCE.json').read_text(encoding='utf-8'))
        retired = {row['retired_path']: row for row in provenance['retired_sources']}
        for rel_path in [*migration.SOURCES.values(), migration.GROUPS]:
            rel = rel_path.as_posix()
            self.assertFalse((migration.ROOT / rel_path).exists(), f'Retired source still present: {rel}')
            frozen = migration.ROOT / migration.HISTORY / rel_path.name
            self.assertTrue(frozen.is_file(), f'Archived snapshot missing: {frozen}')
            raw = frozen.read_bytes()
            self.assertIn(rel, retired)
            self.assertEqual(retired[rel]['bytes'], len(raw))
            self.assertEqual(retired[rel]['sha256'], hashlib.sha256(raw).hexdigest())

        archive_group_ids = {g['id'] for g in self.original['groups']}
        groups, entries = wisdom.load_crosswalk(migration.ROOT)
        self.assertGreaterEqual(len(groups), 28)
        self.assertGreaterEqual(len(entries), 1187)
        self.assertEqual([g for g in groups if g['id'] in archive_group_ids], self.original['groups'])
        self.assertEqual([e for e in entries if e['group'] in archive_group_ids], self.original['correspondences'])
        self.assertEqual(wisdom.load_ir_from_store(migration.ROOT), self.original['ir'])
        self.assertEqual(wisdom_ir.load_ir(migration.ROOT), self.original['ir'])
        _, atlas_entries, atlas_errors = atlas.load()
        self.assertEqual(atlas_errors, [])
        self.assertEqual(atlas_entries['correspondence_groups'], groups)
        self.assertEqual(atlas_entries['correspondences'], entries)
        _, total_outcomes = lineage.crosswalk_outcomes()
        self.assertEqual(sum(total_outcomes.values()), len(entries))
        metrics = live_metrics.atlas_metrics(migration.ROOT)
        self.assertEqual(metrics['crosswalk_raw'], str(len(entries)))


if __name__ == '__main__':
    unittest.main()
