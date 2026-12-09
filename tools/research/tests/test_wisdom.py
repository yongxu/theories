"""Row WS's wisdom store (tools/research/wisdom.py): the text rule, the decoders, the store-wide check, search and pages."""
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from tools.research import wisdom  # noqa: E402

REG = wisdom.load_registry()


def jsonl(path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(''.join(json.dumps(r, ensure_ascii=False) + '\n' for r in rows), encoding='utf-8')


def saying(sid, text='道可道', lang='lzh', system='chinese/daoist/laozi', **kw):
    d = {'id': sid, 'text': text, 'lang': lang, 'script': 'Hant', 'system': system, 'work': 'w', 'locator': 'l',
         'period': 'p', 'basis': 'cited', 'edition': 'e', 'renderings': [], 'derives_from': []}
    d.update(kw)
    return d


class Registry(unittest.TestCase):
    def test_every_relation_is_defined_in_both_languages_and_decided_by_a_numbered_step(self):
        self.assertEqual(set(REG['relation_meanings']), set(REG['relations']))
        for rel, m in REG['relation_meanings'].items():
            self.assertTrue(m.get('en') and m.get('zh'), rel)
        steps = REG['relation_tests']
        self.assertEqual([t['step'] for t in steps], list(range(1, len(steps) + 1)))
        decided = {r for t in steps for r in t['decides']}
        self.assertEqual(decided, set(REG['relations']))
        for t in steps:
            self.assertTrue(t.get('en') and t.get('zh'), t['step'])


class RosettaFramings(unittest.TestCase):
    def test_links_require_a_known_framing_language_position_and_wisdom(self):
        link = dict(saying='s-gloss', wisdom='w-demo', relation='paradigm-gloss',
                    paradigm='modern_science', language='en', position=0)
        for changes in ({}, {'paradigm': 'other'}, {'language': 'eng'}, {'position': True},
                        {'position': 1.5}, {'position': -1}, {'wisdom': 'law'}, {'saying': 's-absent'}):
            with self.subTest(changes=changes):
                report = wisdom.Report()
                wisdom.check_links([('links', {**link, **changes})], REG, {'s-gloss'}, {'law'}, report,
                                   wisdoms={'w-demo': {}})
                self.assertEqual(bool(report.errors), bool(changes), report.errors)

    def test_curated_page_joins_bilingual_framings_in_order(self):
        from tools.research import daoli_rosetta
        folder = str(Path(wisdom.PASSES, 'r-rosetta'))
        report = wisdom.Report()
        rows = wisdom.gather(folder, report)
        conn = sqlite3.connect(':memory:')
        self.addCleanup(conn.close)
        wisdom.index_tables(conn, {folder: rows}, REG, set(), checks={}, wisdoms=wisdom.load_wisdoms())
        for row in daoli_rosetta.load_store_rosetta()['invariants']:
            page = wisdom.curated_wisdom_page(conn, 'w-' + row['id'])
            for paradigm, versions in row['paradigms'].items():
                self.assertIn(wisdom._table_row(daoli_rosetta.PARADIGMS[paradigm],
                                               wisdom.gloss_text(versions['en']), wisdom.gloss_text(versions['zh'])), page)
        self.assertEqual(wisdom.gloss_text('[THEWAY.md](../../THEWAY.md) 合与化'), 'THEWAY.md 合与化')


class TextRule(unittest.TestCase):
    def test_canonical_equivalents_alike_compatibility_ideographs_distinct(self):
        self.assertEqual(wisdom.canon('ά'), wisdom.canon('ά'))      # Greek oxia and tonos
        self.assertNotEqual(wisdom.canon('欄'), wisdom.canon('欄'))   # 欄 compatibility against unified
        self.assertEqual(wisdom.canon('欄'), '欄')

    def test_fold_drops_semitic_marks_keeps_latin_diacritics(self):
        self.assertEqual(wisdom.fold('ٱلْمِيزَانَ'), wisdom.fold('الميزان'))
        self.assertEqual(wisdom.fold('Dharma'), 'dharma')
        self.assertNotEqual(wisdom.fold('ātman'), wisdom.fold('atman'))


class Decoders(unittest.TestCase):
    def test_bilara_segments_in_order(self):
        raw = json.dumps({'sn1:1.1': 'Evaṁ me sutaṁ— ', 'sn1:1.2': 'ekaṁ samayaṁ'}).encode()
        self.assertTrue(wisdom.match_in('sutaṁ— ekaṁ', raw, 'bilara', 'exact'))

    def test_tei_drops_notes_and_readings_and_joins_unbroken_lines(self):
        raw = ('<TEI xmlns="http://www.tei-c.org/ns/1.0"><teiHeader><title>x</title></teiHeader><text><body><p>'
               'αὐτὸ τὸ ἴ<lb break="no"/>σον<note>a note</note>, <app><lem>καλόν</lem><rdg>κακόν</rdg></app></p></body></text></TEI>')
        self.assertTrue(wisdom.match_in('αὐτὸ τὸ ἴσον, καλόν', raw.encode(), 'tei', 'exact'))
        self.assertFalse(wisdom.match_in('κακόν', raw.encode(), 'tei', 'exact'))

    def test_mediawiki_converter_marks_templates_and_indent(self):
        raw = json.dumps({'query': {'pages': [{'revisions': [{'slots': {'main': {
            'content': ':侯服-{于}-周，{{註|x}}天命靡常。\n[[文王|文王]]'}}}]}]}}, ensure_ascii=False).encode()
        self.assertTrue(wisdom.match_in('侯服于周，天命靡常。', raw, 'mediawiki', 'exact'))

    def test_html_whitespace_even(self):
        raw = '<p>quis custodiet ipsos<br>\ncustodes?</p>'.encode()
        self.assertTrue(wisdom.match_in('quis custodiet ipsos custodes?', raw, 'html', 'ws-even'))
        self.assertEqual(wisdom.find_match('quis custodiet ipsos custodes?', raw), ('html', 'ws-even'))


class StoreCheck(unittest.TestCase):
    def test_one_id_in_two_passes_is_one_error_at_the_later_pass(self):
        with tempfile.TemporaryDirectory() as d:
            a, b = Path(d, 'r-a'), Path(d, 'r-b')
            jsonl(a / 'sayings.jsonl', [saying('s-chinese-x')])
            jsonl(b / 'sayings.jsonl', [saying('s-chinese-x')])
            rep = wisdom.Report()
            wisdom.check_folders([str(a), str(b)], [], REG, d, rep)
            dup = [e for e in rep.errors if 'also held' in e]
            self.assertEqual(len(dup), 1)
            self.assertIn('r-b', dup[0])

    def test_unknown_language_and_script_are_errors_against_the_standards(self):
        with tempfile.TemporaryDirectory() as d:
            a = Path(d, 'r-a')
            jsonl(a / 'sayings.jsonl', [saying('s-chinese-y', lang='qqq', script='Xyzw')])
            rep = wisdom.Report()
            wisdom.check_folders([str(a)], [], REG, d, rep)
            self.assertTrue(any('not in ISO 639-3' in e for e in rep.errors))
            self.assertTrue(any('not in ISO 15924' in e for e in rep.errors))

    def test_a_stored_source_must_be_tracked(self):
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(['git', 'init', '-q', d], check=True)
            Path(d, 'src.txt').write_text('道可道', encoding='utf-8')
            sha = wisdom.sha256_of(os.path.join(d, 'src.txt'))
            a = Path(d, 'r-a')
            jsonl(a / 'sayings.jsonl', [saying('s-chinese-z', basis='stored', path='src.txt', sha256=sha)])
            wisdom.tracked.cache_clear()
            rep = wisdom.Report()
            wisdom.check_sayings(wisdom.gather(str(a), rep)['sayings'], REG, d, rep)
            self.assertTrue(any('not tracked in git' in e for e in rep.errors))
            subprocess.run(['git', '-C', d, 'add', 'src.txt'], check=True)
            wisdom.tracked.cache_clear()
            rep = wisdom.Report()
            wisdom.check_sayings(wisdom.gather(str(a), rep)['sayings'], REG, d, rep)
            self.assertEqual(rep.errors, [])
            wisdom.tracked.cache_clear()

    def test_a_case_naming_no_live_record_is_an_error_and_cases_are_indexed(self):
        with tempfile.TemporaryDirectory() as d:
            a = Path(d, 'r-a')
            jsonl(a / 'sayings.jsonl', [saying('s-chinese-w')])
            link = {'saying': 's-chinese-w', 'wisdom': 'w-measure', 'cases': ['law-x', 'law-gone'], 'relation': 'scope',
                    'part': 'p', 'note': 'n', 'read_by': 'r', 'checked': False}
            jsonl(a / 'links.jsonl', [link])
            rep = wisdom.Report()
            rows_by = wisdom.gather(str(a), rep)
            wisdom.check_links(rows_by['links'], REG, {'s-chinese-w': ''}, {'law-x'}, rep)
            case_errors = [e for e in rep.errors if 'case ' in e]
            self.assertEqual(len(case_errors), 1)
            self.assertIn("case 'law-gone' is not a live result record", case_errors[0])
            rep2 = wisdom.Report()      # a no-counterpart link may keep the wisdom node it was read against, not a law
            where = str(a / 'links.jsonl')
            nc = [(where, {**link, 'relation': 'no-counterpart', 'cases': ['law-x']}),
                  (where, {**link, 'relation': 'no-counterpart', 'cases': []})]
            wisdom.check_links(nc, REG, {'s-chinese-w': ''}, {'law-x'}, rep2)
            self.assertEqual(rep2.warnings['no-counterpart names a law under cases'], 1)
            self.assertEqual(rep2.warnings['no-counterpart names a law as its wisdom'], 0)
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, {str(a): rows_by}, REG, {'law-x'}, checks={})
            self.assertEqual(conn.execute('SELECT wisdom, record FROM wisdom_link_case ORDER BY record').fetchall(),
                             [('w-measure', 'law-gone'), ('w-measure', 'law-x')])


class StageTwoIndex(unittest.TestCase):
    def index(self, passes):
        conn = sqlite3.connect(':memory:')
        self.addCleanup(conn.close)
        rows = {folder: {kind: [(folder, row) for row in data.get(kind, [])] for kind in ('sayings', 'links', 'terms')}
                for folder, data in passes.items()}
        wisdom.index_tables(conn, rows, REG, set(), checks={})
        return conn

    def test_line_ids_survive_an_earlier_unrelated_pass(self):
        sayings = [saying('s-z'), saying('s-b', derives_from=[{'saying': 's-z', 'kind': 'quotation'}]),
                   saying('s-c', derives_from=[{'saying': 's-b', 'kind': 'commentary'}]), saying('s-y')]
        expected = {'s-z': 's-b', 's-b': 's-b', 's-c': 's-b', 's-y': 's-y'}
        for passes in ({'r-old': {'sayings': sayings}},
                       {'r-first': {'sayings': [saying('s-a')]}, 'r-old': {'sayings': sayings[::-1]}}):
            rows = self.index(passes).execute("SELECT id, line_id FROM wisdom_saying WHERE pass = 'r-old'")
            self.assertEqual(dict(rows), expected)

    def test_word_senses_by_language_and_direct_pair_only(self):
        families = [('arb', ['ميزان', 'ٱلْمِيزَانَ']), ('san', ['dharma', 'धर्म']),
                    ('san', ['pramāṇa', 'प्रमाण']), ('san', ['ṛta', 'r̥ta', 'ऋत']),
                    ('san', ['kṛ', 'kr̥', 'कृ']), ('san', ['śīla', 'शील']), ('san', ['jñāna', 'ज्ञान']),
                    ('pli', ['saṃgha', 'saṁgha', 'संघ'])]
        singles = [('fas', 'ميزان'), ('urd', 'ميزان'), ('arb', 'الله'), ('arb', 'له'), ('pli', 'dharma')]
        words = [(lang, word) for lang, family in families for word in family] + singles
        words += [('lzh', word) for word in '說説為为臺台颱爲匱饋']
        terms = [dict(id=f't-{idx}', word=word, lang=lang, system=f'system-{idx}') for idx, (lang, word) in enumerate(words)]
        select = 'SELECT lang, word, other_word, terms FROM wisdom_word_senses'
        expected = {(lang, family[0], family[0], len(family)) for lang, family in families}
        expected |= {('lzh', *sorted(pair), 2) for pair in ('說説', '為为', '爲为', '臺台', '颱台')}
        self.assertEqual(set(self.index({'r-terms': {'terms': terms}}).execute(select)), expected)
        for term in terms:
            if term['word'] in ('爲', '饋'):
                term['variants'] = [{'爲': '為', '饋': '匱'}[term['word']]]
        expected |= {('lzh', *sorted(pair), 2) for pair in ('爲為', '匱饋')}
        conn = self.index({'r-terms': {'terms': terms}})
        self.assertEqual(set(conn.execute(select)), expected)
        self.assertCountEqual(conn.execute('SELECT lang, word FROM wisdom_term'), words)

    def test_substring_in_ten_scripts(self):
        phrases = [('lzh', 'Hant', '天命靡常', '命'), ('jpn', 'Kana', 'カタカナ', 'タカ'),
                   ('kor', 'Hang', '한글로 쓰다', '글로'), ('san', 'Deva', 'प्रमाण', 'माण'),
                   ('bod', 'Tibt', 'སྟོང་པས་', 'ོང་པ'), ('arb', 'Arab', 'ٱلْمِيزَانَ', 'ميزان'),
                   ('hbo', 'Hebr', 'מִשְׁפָּט', 'שפט'), ('grc', 'Grek', 'ὁ θάνατος', 'άνατ'),
                   ('tha', 'Thai', 'ภาษาไทย', 'ษาไ'), ('gez', 'Ethi', 'በጥበብ', 'ጥበ')]
        conn = self.index({'r-scripts': {'sayings': [saying(f's-{lang}', text, lang, script=script)
                                                     for lang, script, text, _ in phrases]}})
        for lang, _, _, query in phrases:
            with self.subTest(query=query):
                self.assertEqual(wisdom.search(conn, query), [f's-{lang}'])

    def test_duplicate_candidates_are_unordered_nonempty_and_unresolved(self):
        items = [saying('s-a', 'ά。', locator='a'), saying('s-b', 'ά', locator='b'),
                 saying('s-c', 'another witness', locator='b'),
                 saying('s-d', '', locator=''), saying('s-e', '', locator=''),
                 saying('s-f', '欄', locator='f'), saying('s-g', '欄', locator='g')]
        items[0]['derives_from'] = [{'saying': 's-b', 'kind': 'quotation'}]
        def pairs():
            return list(self.index({'r-pass': {'sayings': items}}).execute('SELECT * FROM probable_duplicates ORDER BY 1, 2'))
        self.assertEqual(pairs(), [('s-a', 's-b'), ('s-b', 's-c')])
        items[2]['derives_from'] = [{'saying': 's-b', 'kind': 'translation'}]
        items[0]['locator'] = 'b'
        self.assertEqual(pairs(), [('s-a', 's-b'), ('s-a', 's-c')])


class IndexAndPages(unittest.TestCase):
    def build(self, d):
        rec = Path(d, 'theories', 'becoming', 'results', 'records')
        rec.mkdir(parents=True)
        (rec / 'law-x.json').write_text(json.dumps({'id': 'law-x', 'title': {'en': 'Law X', 'zh': '律 X'},
                                                    'statement': {'en': 'X holds.'}, 'status': 'recorded-checked'}), encoding='utf-8')
        a = Path(d, 'r-a')
        jsonl(a / 'sayings.jsonl', [saying('s-chinese-a', '天命靡常'), saying('s-chinese-b', '同則不繼'),
                                    saying('s-chinese-c', '天命靡常', derives_from=[{'saying': 's-chinese-a', 'kind': 'quotation'}])])
        jsonl(a / 'links.jsonl', [
            {'saying': 's-chinese-a', 'wisdom': 'law-x', 'relation': 'agreement', 'part': 'p', 'note': 'n', 'read_by': 'r', 'checked': False},
            {'saying': 's-chinese-b', 'wisdom': 'law-x', 'relation': 'contrary-reading', 'part': 'q', 'note': 'm', 'read_by': 'r', 'checked': False},
            {'saying': 's-chinese-c', 'wisdom': 'law-x', 'relation': 'scope', 'part': '', 'note': '', 'read_by': 'r', 'checked': False}])
        rep = wisdom.Report()
        rows_by = wisdom.check_folders([str(a)], [], REG, d, rep)
        conn = sqlite3.connect(':memory:')
        wisdom.index_tables(conn, rows_by, REG, {'law-x'}, checks={('s-chinese-a', 'law-x'): {'verdict': 'agree'}})
        return conn

    def test_lines_count_a_quotation_once_and_search_short_han(self):
        with tempfile.TemporaryDirectory() as d:
            conn = self.build(d)
            lines, sayings = conn.execute("SELECT lines, sayings FROM wisdom_reach WHERE wisdom = 'law-x'").fetchone()
            self.assertEqual((lines, sayings), (2, 3))
            self.assertEqual(sorted(wisdom.search(conn, '天命')), ['s-chinese-a', 's-chinese-c'])

    def test_page_puts_the_law_first_agreement_before_contrary_and_marks_second_reads(self):
        with tempfile.TemporaryDirectory() as d:
            conn = self.build(d)
            out = Path(d, 'pages')
            self.assertEqual(wisdom.write_pages(str(out), conn, d), 1)
            text = (out / 'law-x.md').read_text(encoding='utf-8')
            self.assertLess(text.index('**The law**'), text.index('## Where the sayings meet it'))
            self.assertLess(text.index('## Where the sayings meet it'), text.index('## Where they diverge'))
            self.assertIn('**checked** by a second reader', text)
            self.assertIn('not read by a second reader', text)
            self.assertIn('<span lang="lzh-Hant">天命靡常</span>', text)
            self.assertIn('saying `s-chinese-c`, independent line s-chinese-a', text)

    def test_a_saying_read_under_a_wisdom_node_shows_on_each_case_law_page_and_two_links_do_not_cross(self):
        with tempfile.TemporaryDirectory() as d:
            rec = Path(d, 'theories', 'becoming', 'results', 'records')
            rec.mkdir(parents=True)
            for law in ('law-x', 'law-y'):
                (rec / f'{law}.json').write_text(json.dumps({'id': law, 'title': {'en': law.upper()}, 'statement': {'en': 's'}}),
                                                 encoding='utf-8')
            a = Path(d, 'r-a')
            jsonl(a / 'sayings.jsonl', [saying('s-chinese-n', '知足不辱')])
            jsonl(a / 'links.jsonl', [
                {'saying': 's-chinese-n', 'wisdom': 'w-measure', 'cases': ['law-x'], 'relation': 'scope', 'part': 'p1', 'note': 'n',
                 'read_by': 'r', 'checked': False},
                {'saying': 's-chinese-n', 'wisdom': 'w-measure', 'cases': ['law-y'], 'relation': 'divergence', 'part': 'p2', 'note': 'n',
                 'read_by': 'r', 'checked': False}])
            rep = wisdom.Report()
            rows_by = wisdom.check_folders([str(a)], [], REG, d, rep)
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-x', 'law-y'}, checks={})
            self.assertEqual(conn.execute("SELECT law, relation FROM wisdom_law_link ORDER BY law").fetchall(),
                             [('law-x', 'scope'), ('law-y', 'divergence')])
            out = Path(d, 'pages')
            self.assertEqual(wisdom.write_pages(str(out), conn, d), 2)
            x = (out / 'law-x.md').read_text(encoding='utf-8')
            self.assertIn('**scope** (read under the wisdom `w-measure`, of which this law is a case): p1', x)
            self.assertNotIn('p2', x)

    def test_pages_behind_the_store_are_named(self):
        with tempfile.TemporaryDirectory() as d:
            conn = self.build(d)
            out = Path(d, 'pages')
            wisdom.write_pages(str(out), conn, d)
            self.assertEqual(wisdom.pages_behind(conn, str(out), d), [])
            (out / 'law-x.md').write_text('edited by hand\n', encoding='utf-8')
            (out / 'old-law.md').write_text('left over\n', encoding='utf-8')
            self.assertEqual(wisdom.pages_behind(conn, str(out), d), ['law-x.md', 'old-law.md'])
            wisdom.write_pages(str(out), conn, d)
            self.assertEqual(wisdom.pages_behind(conn, str(out), d), [])
            self.assertFalse((out / 'old-law.md').exists())

    def test_contrary_page_lists_every_contrary_reading_by_its_law_with_where_it_fails(self):
        with tempfile.TemporaryDirectory() as d:
            conn = self.build(d)
            out = Path(d, 'pages')
            wisdom.write_pages(str(out), conn, d)
            text = (out / 'contrary.md').read_text(encoding='utf-8')
            self.assertIn('## Law X', text)
            self.assertIn('<span lang="lzh-Hant">同則不繼</span>', text)
            self.assertIn('**The part the law reads against:** q', text)
            self.assertNotIn('天命靡常', text)                      # agreement and scope are not listed
            self.assertIn('(contrary.md)', (out / 'README.md').read_text(encoding='utf-8'))

    def test_frontier_page_counts_what_the_laws_prove_against_what_they_leave_beside(self):
        with tempfile.TemporaryDirectory() as d:
            conn = self.build(d)
            out = Path(d, 'pages')
            wisdom.write_pages(str(out), conn, d)
            conn.execute("INSERT INTO wisdom_link(saying,wisdom,pass,is_record,relation,origin,link_id) "
                         "VALUES ('s-gloss','w-demo','r-rosetta',0,'paradigm-gloss','pass',100)")
            text = wisdom.frontier_page(conn)
            self.assertIn('| agreement | 1 | 33% |', text)
            self.assertIn('| contrary-reading | 1 | 33% |', text)
            self.assertIn('(frontier.md)', (out / 'README.md').read_text(encoding='utf-8'))


CREDITS = {'en': 'reaching the extreme', 'zh': '到达极端'}


class Situations(unittest.TestCase):
    """Ren, 1 December 2026: where a saying holds and where it fails is mapped, each with its law and witness; version 7
    reads the relation off the map (holds and fails: situational; holds only: scope or agreement; fails only:
    contrary-reading)."""
    HOLDS = {'holds': 'holds', 'where': {'en': 'the next level is what demand leaves', 'zh': '下一水平为需求所余'},
             'law': 'law-x', 'declarations': ['A.turns'], 'extent': 'every', 'basis': 'class',
             'witness': {'kind': 'lean', 'name': 'A.turns', 'existence': 'A.turns_exists'}}
    FAILS = {'holds': 'fails', 'where': 'the step keeps order', 'law': 'law-x', 'declarations': ['A.rests'],
             'extent': 'every', 'basis': 'class',
             'witness': {'kind': 'argued', 'detail': 'x ↦ min(x+1, 2) from 0; each premise met because …'}}
    DECIDES = {'holds': 'decides', 'where': 'a run turns only where the step breaks order', 'law': 'law-x',
               'declarations': ['A.absent'], 'separates': [1, 2]}

    def root(self, d):
        Path(d, 'L').mkdir()
        Path(d, 'L', 'A.lean').write_text('namespace A\ntheorem turns : True := trivial\ntheorem rests : True := trivial\nend A\n',
                                          encoding='utf-8')
        rec = Path(d, 'theories', 'becoming', 'results', 'records')
        rec.mkdir(parents=True)
        (rec / 'law-x.json').write_text(json.dumps({'id': 'law-x', 'title': {'en': 'Law X'}, 'statement': {'en': 'X holds.'},
                                                    'status': 'recorded-checked', 'proof_bindings': [{'source': 'L/A.lean'}]}),
                                        encoding='utf-8')

    def check(self, d, link):
        a = Path(d, 'r-a')
        jsonl(a / 'sayings.jsonl', [saying('s-chinese-a', '否極泰來')])
        jsonl(a / 'links.jsonl', [{'saying': 's-chinese-a', 'wisdom': 'law-x', 'read_by': 'r', 'checked': False, **link}])
        rep = wisdom.Report()
        rows_by = wisdom.check_folders([str(a)], [], REG, d, rep)
        return rep, rows_by

    def test_situational_is_a_relation_decided_by_a_step(self):
        self.assertIn('situational', REG['relations'])
        self.assertIn('situational', REG['relation_meanings'])
        self.assertTrue(any('situational' in t['decides'] for t in REG['relation_tests']))

    def test_the_relation_is_read_off_the_map(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            for rel in ('contrary-reading', 'situational'):
                rep, _ = self.check(d, {'relation': rel})
                self.assertIn('situations owed: where the saying holds and where it fails, each with its law and witness', rep.warnings)
            for rel, sits, ok in (('situational', [self.HOLDS, self.FAILS, self.DECIDES], True),
                                  ('contrary-reading', [self.HOLDS, self.FAILS], False),     # a proved side: situational
                                  ('contrary-reading', [self.FAILS], True),
                                  ('scope', [self.HOLDS], True), ('scope', [self.HOLDS, self.FAILS], False),
                                  ('situational', [self.FAILS], False), ('divergence', [self.FAILS], False)):
                rep, _ = self.check(d, {'relation': rel, 'situations': sits})
                self.assertEqual(not any('read off the map' in e for e in rep.errors), ok, (rel, [x['holds'] for x in sits]))

    def test_a_situational_link_holds_on_every_course_and_its_decides_separates(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            weak = {**self.HOLDS, 'extent': 'share-to-one'}
            rep, _ = self.check(d, {'relation': 'situational', 'credits': CREDITS, 'situations': [weak, self.FAILS, self.DECIDES]})
            self.assertTrue(any('its entries give contrary-reading' in e for e in rep.errors))   # a weak holding is no holds side
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'situations': [weak, self.FAILS]})
            self.assertEqual(rep.errors, [])                                                  # the truthful map of "always"
            weighted = {**self.HOLDS, 'extent': 'every-weighted'}        # every course that carries weight: a holds side
            rep, _ = self.check(d, {'relation': 'situational', 'credits': CREDITS, 'situations': [weighted, self.FAILS, self.DECIDES]})
            self.assertEqual(rep.errors, [])
            rep, _ = self.check(d, {'relation': 'situational', 'credits': CREDITS,
                                    'situations': [{**self.HOLDS, 'extent': 'positive-share'}, self.FAILS, self.DECIDES]})
            self.assertTrue(any('its entries give contrary-reading' in e for e in rep.errors))
            part = {'holds': 'part', 'where': 'the return alone', 'law': 'law-x', 'declarations': ['A.turns'],
                    'clause': {'en': 'the return is proved; the fixed order of six forms is not', 'zh': '复归得证；六体之定序未证'}}
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'situations': [part, self.FAILS]})
            self.assertEqual(rep.errors, [])                                                  # a part is never a holds side
            rep, _ = self.check(d, {'relation': 'divergence', 'situations': [{k: v for k, v in part.items() if k != 'clause'}]})
            self.assertTrue(any('a part names in its clause' in e for e in rep.errors))
            rep, _ = self.check(d, {'relation': 'situational', 'situations': [self.HOLDS, self.FAILS, {**self.DECIDES, 'separates': [1, 1]}]})
            self.assertTrue(any('separates names one holds entry and one fails entry' in e for e in rep.errors))
            rep, _ = self.check(d, {'relation': 'situational', 'situations': [self.HOLDS, self.FAILS, {k: v for k, v in self.DECIDES.items() if k != 'separates'}]})
            self.assertTrue(any('names the holds and fails entries it separates' in e for e in rep.errors))
            outside = {'holds': 'outside', 'where': 'an inflow matching every request', 'law': 'law-x', 'declarations': ['A.turns']}
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'situations': [self.FAILS, outside]})
            self.assertEqual(rep.errors, [])

    def test_each_situation_has_a_live_law_declarations_extent_basis_and_a_witness(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            rep, _ = self.check(d, {'relation': 'situational', 'credits': CREDITS, 'situations': [self.HOLDS, self.FAILS, self.DECIDES]})
            self.assertEqual(rep.errors, [])
            self.assertIn("a situation names a declaration not found in its law's Lean files", rep.warnings)   # A.absent
            bad = [{**self.FAILS, 'witness': {'kind': 'argued'}}, {**self.HOLDS, 'law': 'law-gone'},
                   {**self.HOLDS, 'holds': 'sometimes'}, {**self.FAILS, 'declarations': []},
                   {**self.HOLDS, 'extent': 'mostly'}, {**self.FAILS, 'basis': 'hope'}]
            rep, _ = self.check(d, {'relation': 'situational', 'situations': bad})
            for why in ('argued witness says', "'law-gone' is not a live", 'holds is one of', 'declarations names',
                        'extent is one of', 'basis is class'):
                self.assertTrue(any(why in e for e in rep.errors), why)

    def test_a_map_with_a_boundary_owes_what_the_saying_credits(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            rep, _ = self.check(d, {'relation': 'situational', 'situations': [self.HOLDS, self.FAILS, self.DECIDES]})
            self.assertTrue(any('credits says what the saying itself says brings its outcome' in e for e in rep.errors))

    def write_map(self, d, **over):
        m = {'record': 'law-x', 'owner': 'WD', 'written_by': 'w', 'checked_by': 'c', 'entries': [
            {'id': 'turns', 'kind': 'region', 'where': {'en': 'the step breaks order', 'zh': '步破序'},
             'proves': {'en': 'every run turns'}, 'extent': 'every', 'basis': 'class', 'declarations': ['A.turns'],
             'witness': {'kind': 'lean', 'name': 'A.turns'}},
            {'id': 'rests', 'kind': 'region', 'where': 'the step keeps order', 'proves': 'a run rests at its extreme on a share tending to one',
             'extent': 'share-to-one', 'basis': 'class', 'declarations': ['A.rests'], 'witness': {'kind': 'argued', 'detail': 'x ↦ min(x+1, 2)'}},
            {'id': 'order', 'kind': 'decides', 'where': 'the step breaks order', 'form': 'necessary',
             'separates': ['turns', 'rests'], 'declarations': ['A.turns']}]}
        m.update(over)
        Path(d, 'theories', 'becoming', 'results', 'wisdom', 'maps').mkdir(parents=True, exist_ok=True)
        Path(d, 'theories', 'becoming', 'results', 'wisdom', 'maps', 'law-x.json').write_text(json.dumps(m, ensure_ascii=False), encoding='utf-8')

    def test_outside_and_part_entries_index_and_render(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            outside = {'holds': 'outside', 'where': 'an inflow matching every request', 'law': 'law-x', 'declarations': ['A.turns']}
            part = {'holds': 'part', 'where': 'the return alone', 'law': 'law-x', 'declarations': ['A.turns'],
                    'clause': {'en': 'the return is proved; the order of six forms is not'}}
            rep, rows_by = self.check(d, {'relation': 'contrary-reading', 'situations': [self.FAILS, outside, part]})
            self.assertEqual(rep.errors, [])
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'})           # the table's constraint takes every kind
            text = '\n'.join(wisdom._situations(conn, 1))
            self.assertIn('**Outside what the saying says** where an inflow matching every request', text)
            self.assertIn('**Proves only part of it** where the return alone: the return is proved', text)

    def test_one_actual_bearer_is_decided_by_class_laws_only(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            example = {**self.HOLDS, 'basis': 'example'}
            rep, _ = self.check(d, {'relation': 'situational', 'credits': CREDITS, 'situations': [example, self.FAILS, self.DECIDES]})
            self.assertEqual(rep.errors, [])                              # a recorded example is a holds side for a kind
            rep, rows_by = self.check(d, {'relation': 'situational', 'bearer': 'one', 'credits': CREDITS,
                                          'situations': [example, self.FAILS, self.DECIDES]})
            self.assertTrue(any('its entries give contrary-reading' in e for e in rep.errors))   # not for one bearer
            rep, rows_by = self.check(d, {'relation': 'contrary-reading', 'bearer': 'one', 'credits': CREDITS,
                                          'situations': [example, self.FAILS, self.DECIDES]})
            self.assertEqual(rep.errors, [])
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'})
            self.assertIn('About one actual bearer: only class laws decide', '\n'.join(wisdom._situations(conn, 1)))
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'bearer': 'many', 'situations': [self.FAILS]})
            self.assertTrue(any('bearer, where given, is "one"' in e for e in rep.errors))

    def test_a_laws_map_is_checked_once_and_sayings_are_placed_on_it(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            self.write_map(d)
            placed = [{'at': 'law-x#turns', 'holds': 'holds', 'extent': 'every', 'clause': {'en': 'at its extreme', 'zh': '于其极'}},
                      {'at': 'law-x#rests', 'holds': 'fails', 'extent': 'share-to-one'},
                      {'at': 'law-x#order', 'holds': 'decides'}]
            rep, rows_by = self.check(d, {'relation': 'situational', 'credits': CREDITS, 'situations': placed})
            self.assertEqual(rep.errors, [])
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'situations': [{**placed[1], 'extent': 'every'}]})
            self.assertTrue(any('exceeds what the map proves there (share-to-one)' in e for e in rep.errors))
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'situations': [{'at': 'law-x#nowhere', 'holds': 'fails', 'extent': 'some'}]})
            self.assertTrue(any("names no entry of a law's map" in e for e in rep.errors))
            rep, _ = self.check(d, {'relation': 'contrary-reading', 'credits': CREDITS,
                                    'situations': [placed[1] | {'extent': 'some'}, {'at': 'law-x#turns', 'holds': 'decides'}]})
            self.assertTrue(any('a decides placement cites a boundary' in e for e in rep.errors))
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'}, maps=wisdom.load_maps(d))
            out = Path(d, 'pages')
            wisdom.write_pages(str(out), conn, d)
            text = (out / 'law-x.md').read_text(encoding='utf-8')
            self.assertLess(text.index("## The law's map"), text.index('## Where they hold in some situations'))
            self.assertIn('- **`turns`** where the step breaks order (步破序). The laws prove: every run turns (on every course', text)
            self.assertIn('  - holds for `s-chinese-a`', text)
            self.assertIn('**`order`, what decides**: only where the step breaks order, between `turns | rests`', text)
            self.assertIn('**The saying credits** reaching the extreme (到达极端).', text)
            self.assertIn('**Holds** (on every course) where the step breaks order (步破序): at its extreme (于其极)', text)
            front = (out / 'frontier.md').read_text(encoding='utf-8')
            self.assertIn('Credited, not yet judged', front)
            self.assertIn('`s-chinese-a` ([law-x](law-x.md)): reaching the extreme', front)

    def test_a_map_names_its_record_owner_and_two_regions_a_boundary_separates(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            self.write_map(d, owner='', record='law-y', entries=[
                {'id': 'a', 'kind': 'region', 'where': 'w', 'proves': 'p', 'extent': 'always', 'basis': 'class',
                 'declarations': ['A.turns'], 'witness': {'kind': 'lean', 'name': 'A.turns'}},
                {'id': 'a', 'kind': 'decides', 'where': 'w', 'form': 'iff', 'separates': ['a', 'law-z#b'], 'declarations': ['A.turns']}])
            rep, _ = self.check(d, {'relation': 'divergence'})
            for why in ("a map is named by its record", 'owner names the row', "entry id 'a' is used twice", 'extent is one of',
                        'form is one of', 'separates names two regions'):
                self.assertTrue(any(why in e for e in rep.errors), why)
            unplaced = sqlite3.connect(':memory:')
            self.write_map(d)
            _, rows_by = self.check(d, {'relation': 'divergence'})
            wisdom.index_tables(unplaced, rows_by, REG, {'law-x'}, maps=wisdom.load_maps(d))
            front = wisdom.frontier_page(unplaced)
            self.assertIn("## Regions of the laws' maps no saying is placed on", front)
            self.assertIn('`rests`: the step keeps order', front)
            self.write_map(d, partial={'en': 'law 3 is not yet mapped', 'zh': '第三律尚未映射'})
            _, rows_by = self.check(d, {'relation': 'divergence'})
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'}, maps=wisdom.load_maps(d))
            self.assertIn("## The laws' maps not yet whole", wisdom.frontier_page(conn))
            self.assertIn('*This map is partial:* law 3 is not yet mapped (第三律尚未映射)', '\n'.join(wisdom._law_map(conn, 'law-x')))

    def test_the_pages_show_the_map_first(self):
        with tempfile.TemporaryDirectory() as d:
            self.root(d)
            _, rows_by = self.check(d, {'relation': 'situational', 'part': 'q', 'note': 'm', 'credits': CREDITS,
                                        'situations': [self.DECIDES, self.FAILS, self.HOLDS]})
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'})
            out = Path(d, 'pages')
            wisdom.write_pages(str(out), conn, d)
            text = (out / 'law-x.md').read_text(encoding='utf-8')
            self.assertIn('## Where they hold in some situations and fail in others', text)
            h = text.index('**Holds** (on every course) where the next level is what demand leaves (下一水平为需求所余)')
            f = text.index('**Fails** (on every course) where the step keeps order')
            w = text.index('**What decides** where a run turns only where the step breaks order')
            self.assertLess(h, f)
            self.assertLess(f, w)
            self.assertLess(w, text.index('**situational**'))             # the map comes before the relation
            self.assertIn('witness `A.turns` in Lean; that such a case exists: A.turns_exists', text)
            self.assertIn('witness argued, not in Lean: x ↦ min(x+1, 2)', text)


class PacketRecord(unittest.TestCase):
    def test_a_packet_carries_the_record_whole_and_leaves_out_its_readings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'L').mkdir()
            (root / 'L' / 'A.lean').write_text(
                'namespace A\ndef giving (n : Nat) : Nat := n\n@[simp] theorem keeps : True := trivial\n'
                'theorem twice : True := trivial\nlemma twice : True := trivial\nend A\n', encoding='utf-8')
            rec = {'id': 'r1', 'title': {'en': 'T'}, 'statement': {'en': 'S'}, 'hypotheses': [{'en': 'H'}],
                   'laws': [{'en': 'L1', 'declarations': ['A.giving', 'A.keeps', 'A.twice', 'A.absent']}],
                   'does_not_show': [{'en': 'D', 'kind': 'converse'}],
                   'counterexamples': [{'path': 'L/A.lean', 'detail': {'en': 'C'}}],
                   'correspondence': {'en': 'a reading'}, 'history': ['h'], 'references': ['ref'],
                   'proof_bindings': [{'source': 'L/A.lean', 'receipt': 'r.json'}]}
            d = root / 'theories' / 'becoming' / 'results' / 'records'
            d.mkdir(parents=True)
            (d / 'r1.json').write_text(json.dumps(rec), encoding='utf-8')
            got = wisdom.packet_record('r1', str(root))
            self.assertEqual(set(got), {'id', 'title', 'statement', 'hypotheses', 'laws', 'does_not_show', 'counterexamples'})
            self.assertEqual(got['hypotheses'], ['H'])
            self.assertEqual(got['does_not_show'], [{'claim': 'D', 'kind': 'converse'}])
            self.assertEqual(got['counterexamples'], [{'detail': 'C', 'file': 'L/A.lean'}])
            decls = got['laws'][0]['declarations']
            self.assertEqual(decls[0], {'name': 'A.giving', 'kind': 'def', 'file': 'L/A.lean'})
            self.assertEqual(decls[1], {'name': 'A.keeps', 'kind': 'theorem', 'file': 'L/A.lean'})
            self.assertEqual(decls[2], {'name': 'A.twice'}, 'two heads: the builder cannot tell, so it gives the name only')
            self.assertEqual(decls[3], {'name': 'A.absent'})
            self.assertIsNone(wisdom.packet_record('nothing', str(root)))


class ProcessCommands(unittest.TestCase):
    def test_expand_local_imports_resolves_map_declaration(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / 'leanpkg' / 'Becoming'
            pkg.mkdir(parents=True)
            (pkg / 'Helper.lean').write_text('namespace Becoming\ntheorem imported_law : True := trivial\nend Becoming\n', encoding='utf-8')
            (pkg / 'Main.lean').write_text('import Becoming.Helper\nnamespace Becoming\ntheorem local_law : True := trivial\nend Becoming\n', encoding='utf-8')
            rdir = root / 'theories' / 'becoming' / 'results' / 'records'
            rdir.mkdir(parents=True)
            (rdir / 'law1.json').write_text(json.dumps({
                'id': 'law1', 'title': {'en': 'Law 1'}, 'statement': {'en': 'Statement'},
                'proof_bindings': [{'source': 'leanpkg/Becoming/Main.lean'}],
            }), encoding='utf-8')
            mdir = root / 'theories' / 'becoming' / 'results' / 'wisdom' / 'maps'
            mdir.mkdir(parents=True)
            (mdir / 'law1.json').write_text(json.dumps({
                'record': 'law1', 'owner': 'WS', 'written_by': 'w', 'checked_by': 'c',
                'entries': [{
                    'id': 'e1', 'kind': 'region',
                    'where': {'en': 'here', 'zh': '此处'}, 'proves': {'en': 'holds', 'zh': '成立'},
                    'extent': 'every', 'basis': 'class',
                    'declarations': ['Becoming.imported_law'],
                    'witness': {'kind': 'lean', 'name': 'Becoming.local_law'},
                }],
            }), encoding='utf-8')
            rep = wisdom.Report()
            wisdom.check_maps(wisdom.load_maps(str(root)), {'law1'}, rep, str(root))
            self.assertEqual(rep.errors, [])
            self.assertEqual(sum(rep.warnings.values()), 0)

    def test_new_find_second_read_and_land_commands(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rdir = root / 'theories' / 'becoming' / 'results' / 'records'
            rdir.mkdir(parents=True)
            (rdir / 'r-alpha.json').write_text(json.dumps({
                'id': 'r-alpha',
                'title': {'en': 'Viability headroom', 'zh': '存续余量'},
                'statement': {'en': 'Open trajectories maintain headroom above the depletion threshold.'},
                'laws': [{'en': 'Headroom prevents lock-in.'}],
            }), encoding='utf-8')
            wdir = root / 'theories' / 'becoming' / 'results' / 'wisdom'
            (wdir / 'passes').mkdir(parents=True)
            (wdir / 'pages').mkdir(parents=True)
            draft = root / 'draft-mohist'
            rc = wisdom.main(['new', 'chinese/mohist', '--row', 'ws2', '--out', str(draft), '--repo', str(root)])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads((draft / 'read.json').read_text(encoding='utf-8'))['id'], 'r-ws2-chinese-mohist')
            # Cannot overwrite existing read.json
            self.assertEqual(wisdom.main(['new', 'chinese/mohist', '--row', 'ws2', '--out', str(draft), '--repo', str(root)]), 1)
            # Find by wording
            self.assertEqual(wisdom.main(['find', 'headroom threshold', '--repo', str(root)]), 0)
            # Populate valid saying & link in draft
            text = '兼相爱'
            (draft / 'sayings.jsonl').write_text(json.dumps({
                'id': 's-mohist-love', 'text': text, 'lang': 'lzh', 'script': 'Hani', 'system': 'chinese/mohist',
                'work': 'Mozi', 'locator': '15.1', 'period': 'Warring States',
                'basis': 'cited', 'edition': 'CTEXT', 'url': 'https://example.invalid',
            }, ensure_ascii=False) + '\n', encoding='utf-8')
            (draft / 'links.jsonl').write_text(json.dumps({
                'saying': 's-mohist-love', 'wisdom': 'r-alpha', 'relation': 'divergence',
                'part': 'mutual care', 'note': 'care adds a norm', 'read_by': 'WS2',
            }) + '\n', encoding='utf-8')
            # Second-read sample + blind packet
            pkt = root / 'blind.jsonl'
            self.assertEqual(wisdom.main(['second-read', 'sample', str(draft), '--repo', str(root)]), 0)
            self.assertEqual(wisdom.main(['second-read', 'blind', str(draft), '--repo', str(root), '--out', str(pkt)]), 0)
            rows = [json.loads(line) for line in pkt.read_text(encoding='utf-8').splitlines() if line.strip()]
            self.assertEqual(len(rows), 1)
            self.assertNotIn('relation', rows[0])
            self.assertNotIn('correspondence', rows[0]['record'])
            # Verdicts threshold pass vs fail
            v_ok = root / 'v_ok.jsonl'
            v_ok.write_text('\n'.join(json.dumps({'verdict': 'agree'}) for _ in range(9)) + '\n' + json.dumps({'verdict': 'near'}) + '\n', encoding='utf-8')
            self.assertEqual(wisdom.main(['second-read', 'verdicts', str(v_ok)]), 0)
            v_bad = root / 'v_bad.jsonl'
            v_bad.write_text('\n'.join(json.dumps({'verdict': 'disagree'}) for _ in range(5)) + '\n', encoding='utf-8')
            self.assertEqual(wisdom.main(['second-read', 'verdicts', str(v_bad)]), 1)
            # Land draft into passes/r-ws2-mohist using workspace registry
            reg_src = Path(wisdom.REGISTRY)
            self.assertEqual(wisdom.main(['land', str(draft), 'r-ws2-mohist', '--repo', str(root), '--registry', str(reg_src)]), 0)
            self.assertFalse(draft.exists())
            self.assertTrue((wdir / 'passes' / 'r-ws2-mohist' / 'read.json').is_file())


class CuratedWisdomNodesStage3(unittest.TestCase):
    """Row WS Stage 3: curated wisdoms/*.json checks (no dangling cases, computed standing, no copied laws, pages)."""

    def _setup_repo(self, tmp):
        root = Path(tmp)
        rdir = root / 'theories' / 'becoming' / 'results' / 'records'
        rdir.mkdir(parents=True)
        (rdir / 'law-a.json').write_text(json.dumps({
            'id': 'law-a',
            'title': {'en': 'Law A'},
            'statement': {'en': 'A bounded draw within renewal keeps the base alive.'},
        }), encoding='utf-8')
        wdir = root / 'theories' / 'becoming' / 'results' / 'wisdom'
        (wdir / 'passes' / 'r-demo').mkdir(parents=True)
        (wdir / 'wisdoms').mkdir(parents=True)
        (wdir / 'passes' / 'r-demo' / 'read.json').write_text(json.dumps({
            'id': 'r-demo', 'register': 'translation', 'non_canonical': True, 'target_ref': 'theories/becoming/results/records',
            'reader': 'WD', 'date': '2026-12-03', 'scope': 'demo', 'method': 'cited',
            'absent': [], 'summary': {'en': 'demo', 'zh': '示例'},
        }), encoding='utf-8')
        jsonl(wdir / 'passes' / 'r-demo' / 'sayings.jsonl', [saying('s-chinese-demo')])
        jsonl(wdir / 'passes' / 'r-demo' / 'links.jsonl', [{
            'saying': 's-chinese-demo', 'wisdom': 'w-demo', 'cases': ['law-a'],
            'relation': 'scope', 'part': 'p', 'note': 'n', 'read_by': 'WD', 'checked': True,
        }])
        return root, wdir

    def test_standing_computed_never_typed_and_dangling_or_copied_laws_fail(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, wdir = self._setup_repo(tmp)
            wp = wdir / 'wisdoms' / 'w-demo.json'
            # 1. Typed standing, dangling record, states without why, copied statement -> all errors
            wp.write_text(json.dumps({
                'id': 'w-demo',
                'register': 'translation',
                'non_canonical': True,
                'name': {'en': 'Demo', 'zh': '示例'},
                'statement': {'en': 'A bounded draw within renewal keeps the base alive.', 'zh': '有界索取保本。'},
                'standing': 'anchored',
                'cases': [
                    {'record': 'law-a', 'role': 'states', 'read': 'r-demo'},
                    {'record': 'law-missing', 'role': 'case', 'read': 'r-demo'},
                ],
                'owner': 'WD',
            }), encoding='utf-8')
            rep = wisdom.Report()
            wisdom.check_folders([str(wdir / 'passes' / 'r-demo')], [], REG, str(root), rep)
            for expected in ('standing is computed, never typed', 'law-missing', 'states role requires non-empty why', 'laws are not copied'):
                self.assertTrue(any(expected in e for e in rep.errors), f'missing error {expected!r} in {rep.errors}')

            # 2. Unchecked states -> computed standing stays in-part (never anchored without second reader)
            good_unchecked = {
                'id': 'w-demo',
                'register': 'translation',
                'non_canonical': True,
                'name': {'en': 'Demo', 'zh': '示例'},
                'statement': {'en': 'Keeping draws inside renewal preserves a finite base.', 'zh': '索取不逾再生则本存。'},
                'cases': [{'record': 'law-a', 'role': 'states', 'read': 'r-demo', 'why': 'States the core bound.'}],
                'owner': 'WD',
            }
            self.assertEqual(wisdom.wisdom_standing(good_unchecked), 'in-part')
            self.assertEqual(wisdom.wisdom_standing({'cases': [], 'parts': []}), 'no-law')
            wp.write_text(json.dumps(good_unchecked), encoding='utf-8')
            rep2 = wisdom.Report()
            wisdom.check_folders([str(wdir / 'passes' / 'r-demo')], [], REG, str(root), rep2)
            self.assertEqual(rep2.errors, [])
            self.assertEqual(rep2.warnings.get('wisdom is not a record id (a page or new node?)', 0), 0)
            self.assertEqual(rep2.warnings.get('states case awaits second reader (checked_by) before standing becomes anchored', 0), 1)

            # 3. With checked_by -> standing becomes anchored, indexed & rendered cleanly
            good_checked = {**good_unchecked, 'checked_by': 'Independent second reader (test)'}
            self.assertEqual(wisdom.wisdom_standing(good_checked), 'anchored')
            wp.write_text(json.dumps(good_checked), encoding='utf-8')
            rep3 = wisdom.Report()
            rows_by = wisdom.check_folders([str(wdir / 'passes' / 'r-demo')], [], REG, str(root), rep3)
            self.assertEqual(rep3.errors, [])
            self.assertEqual(sum(rep3.warnings.values()), 0)
            conn = sqlite3.connect(':memory:')
            wisdom.index_tables(conn, rows_by, REG, {'law-a'}, checks={}, maps={}, wisdoms=wisdom.load_wisdoms(str(root)))
            got = conn.execute('SELECT id, standing FROM wisdom_node').fetchall()
            self.assertEqual(got, [('w-demo', 'anchored')])
            out = Path(tmp, 'pages')
            n_pages = wisdom.write_pages(str(out), conn, str(root))
            self.assertEqual(n_pages, 2)  # law-a.md + w-demo.md
            w_md = (out / 'w-demo.md').read_text(encoding='utf-8')
            self.assertIn('**Computed standing:** `anchored`', w_md)
            self.assertIn('[Law A](../../records/law-a.md)', w_md)
            readme_md = (out / 'README.md').read_text(encoding='utf-8')
            self.assertIn('## Curated wisdoms (Stage 3)', readme_md)
            self.assertIn('[Demo (示例)](w-demo.md)', readme_md)


class RegisterSchemaValidation(unittest.TestCase):
    def test_mutually_exclusive_register_rules(self):
        # Valid entries for all 4 registers
        valid_cases = [
            {'register': 'formal', 'lean_anchors': ['Becoming.Modal.box'], 'record_ids': ['rec-1']},
            {'register': 'empirical', 'protocol': 'p', 'falsifier': 'f', 'verdict': 'REFUTED'},
            {'register': 'empirical', 'protocol': 'p', 'falsifier': 'f', 'verdict': 'UNREFUTED_ON_PREFIX'},
            {'register': 'empirical', 'protocol': 'p', 'falsifier': 'f', 'verdict': 'UNDECIDED'},
            {'register': 'normative', 'lean_anchors': []},
            {'register': 'translation', 'non_canonical': True, 'target_ref': 'theories/becoming/results/records'},
        ]
        for entry in valid_cases:
            rep = wisdom.Report()
            wisdom.validate_register_entry(
                entry, 'test', rep, rec_statuses={'rec-1': 'recorded-checked'}, verified_decls={'Becoming.Modal.box'}
            )
            self.assertEqual(rep.errors, [], (entry, rep.errors))

        # Invalid entries across all 4 registers
        invalid_cases = [
            ({}, 'missing register'),
            ({'register': 'unknown'}, 'single value'),
            ({'register': 'formal', 'lean_anchors': [], 'record_ids': ['rec-1']}, 'non-empty lean_anchors'),
            ({'register': 'formal', 'lean_anchors': ['Missing.thm'], 'record_ids': ['rec-1']}, 'unverified lean_anchor'),
            ({'register': 'formal', 'lean_anchors': ['Becoming.Modal.box'], 'record_ids': ['open-rec']}, 'non-passed status'),
            ({'register': 'formal', 'non_canonical': True, 'lean_anchors': ['Becoming.Modal.box'], 'record_ids': ['rec-1']}, 'non_canonical=true'),
            ({'register': 'empirical', 'protocol': 'p', 'falsifier': 'f', 'verdict': 'VALID'}, 'forbids verdict'),
            ({'register': 'empirical', 'protocol': 'p', 'falsifier': 'f', 'verdict': 'CERTIFIED'}, 'forbids verdict'),
            ({'register': 'empirical', 'protocol': '', 'falsifier': 'f', 'verdict': 'UNDECIDED'}, 'non-empty protocol'),
            ({'register': 'empirical', 'protocol': 'p', 'falsifier': 'f', 'verdict': 'UNDECIDED',
              'lean_anchors': ['Becoming.Modal.box']}, 'forbids lean_anchors'),
            ({'register': 'normative', 'lean_anchors': ['Becoming.Modal.box']}, 'hard-locks lean_anchors == []'),
            ({'register': 'normative'}, 'hard-locks lean_anchors == []'),
            ({'register': 'normative', 'lean_anchors': [], 'record_ids': ['rec-1']}, 'hard-locks record_ids == []'),
            ({'register': 'normative', 'lean_anchors': [], 'cases': [{'record': 'rec-1', 'role': 'case'}]}, 'hard-locks cases == []'),
            ({'register': 'translation', 'non_canonical': False, 'target_ref': 'x'}, 'non_canonical == true'),
            ({'register': 'translation', 'non_canonical': True}, 'canonical target pointer'),
        ]
        for entry, substr in invalid_cases:
            rep = wisdom.Report()
            wisdom.validate_register_entry(
                entry, 'test', rep,
                rec_statuses={'rec-1': 'recorded-checked', 'open-rec': 'open'},
                verified_decls={'Becoming.Modal.box'},
            )
            self.assertTrue(any(substr in e for e in rep.errors), (entry, substr, rep.errors))

        # Unreceipted WisdomFirewallBifurcation.* anchor must be rejected against live verified_lean_decls
        live_decls = wisdom.verified_lean_decls(wisdom.ROOT)
        self.assertIsNotNone(live_decls)
        self.assertNotIn('WisdomFirewallBifurcation.paramIndep_top', live_decls)
        rep_unreceipted = wisdom.Report()
        wisdom.validate_register_entry(
            {'register': 'formal', 'lean_anchors': ['WisdomFirewallBifurcation.paramIndep_top'],
             'record_ids': ['evaluative-independence-universal']},
            'test-unreceipted', rep_unreceipted,
            rec_statuses=wisdom.record_statuses(wisdom.ROOT),
            verified_decls=live_decls,
        )
        self.assertTrue(any('unverified lean_anchor' in e for e in rep_unreceipted.errors), rep_unreceipted.errors)

    def test_formal_record_ids_standing_and_normative_page_exclusion(self):
        formal_node = {
            'id': 'w-formal-demo',
            'register': 'formal',
            'name': {'en': 'Formal Demo', 'zh': '形式示例'},
            'statement': {'en': 'Formal invariant.', 'zh': '形式不变量。'},
            'cases': [],
            'record_ids': ['rec-1'],
            'lean_anchors': ['Becoming.Modal.box'],
            'owner': 'SK1',
        }
        normative_node = {
            'id': 'ir-s3-demo',
            'register': 'normative',
            'name': {'en': 'Normative Demo', 'zh': '立向示例'},
            'statement': {'en': 'Open care.', 'zh': '生生。'},
            'cases': [],
            'lean_anchors': [],
            'owner': 'SK1',
        }
        self.assertEqual(wisdom.wisdom_standing(formal_node), 'in-part')
        conn = sqlite3.connect(':memory:')
        self.addCleanup(conn.close)
        reg = wisdom.load_registry()
        wisdom.index_tables(conn, {}, reg, {'rec-1'}, checks={}, maps={}, wisdoms={
            'w-formal-demo': ('w-formal-demo.json', formal_node),
            'ir-s3-demo': ('ir-s3-demo.json', normative_node),
        })
        cases = conn.execute('SELECT record, role FROM wisdom_node_case WHERE wisdom = ?', ('w-formal-demo',)).fetchall()
        self.assertEqual(cases, [('rec-1', 'case')])
        norm_page = wisdom.curated_wisdom_page(conn, 'ir-s3-demo')
        self.assertIn('**Computed standing:** `normative`', norm_page)
        self.assertNotIn('## Laws that are its cases', norm_page)


class TestDivergenceSplit(unittest.TestCase):
    def _setup_store(self, root):
        rec = Path(root, 'theories', 'becoming', 'results', 'records')
        rec.mkdir(parents=True, exist_ok=True)
        (rec / 'law-x.json').write_text(json.dumps({
            'id': 'law-x', 'title': {'en': 'Law X'}, 'statement': {'en': 'X holds.'}, 'status': 'recorded-checked'
        }), encoding='utf-8')
        p1 = Path(root, 'theories', 'becoming', 'results', 'wisdom', 'passes', 'r-test-a')
        jsonl(p1 / 'sayings.jsonl', [
            saying('s-chinese-n1', '知足不辱'),
            saying('s-chinese-n2', '生生之谓易'),
            saying('s-chinese-n3', '道可道'),
        ])
        jsonl(p1 / 'links.jsonl', [
            {'saying': 's-chinese-n1', 'wisdom': 'law-x', 'relation': 'divergence',
             'divergence_kind': 'normative', 'part': 'p1', 'note': 'norm note', 'read_by': 'r', 'checked': True},
            {'saying': 's-chinese-n2', 'wisdom': 'law-x', 'relation': 'divergence',
             'part': 'p2', 'note': 'dyn note', 'read_by': 'r', 'checked': True},
            {'saying': 's-chinese-n3', 'wisdom': 'law-x', 'relation': 'scope',
             'part': 'p3', 'note': 'scope note', 'read_by': 'r', 'checked': True},
        ])
        return p1

    def test_valid_inline_and_sidecar_divergence_kind_and_frontier_render(self):
        with tempfile.TemporaryDirectory() as d:
            p1 = self._setup_store(d)
            dk = Path(d, 'theories', 'becoming', 'results', 'wisdom', 'divergence_kinds')
            jsonl(dk / 'split.jsonl', [{
                'saying': 's-chinese-n2', 'wisdom': 'law-x',
                'divergence_kind': 'unproved-dynamics', 'owner': 'SS1', 'reason': 'unmodeled dynamics',
            }])
            rep = wisdom.Report()
            rows_by = wisdom.check_folders([str(p1)], [], REG, d, rep)
            self.assertEqual(rep.errors, [])
            conn = sqlite3.connect(':memory:')
            self.addCleanup(conn.close)
            store_dir = Path(d, 'theories', 'becoming', 'results', 'wisdom')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'}, checks={},
                                div_kinds=wisdom.load_divergence_kinds(str(store_dir), REG))
            rows = conn.execute(
                "SELECT saying, divergence_kind FROM wisdom_link WHERE relation='divergence' ORDER BY saying"
            ).fetchall()
            self.assertEqual(rows, [('s-chinese-n1', 'normative'), ('s-chinese-n2', 'unproved-dynamics')])
            front = wisdom.frontier_page(conn)
            self.assertIn('### Divergence split:', front)
            self.assertIn('| `normative` |', front)
            self.assertIn('| `unproved-dynamics` |', front)
            self.assertIn('## Open dynamical frontier (`unproved-dynamics` divergences)', front)
            self.assertIn('`s-chinese-n2` → [law-x](law-x.md)', front)

    def test_rejects_invalid_divergence_kind_and_non_divergence_target(self):
        with tempfile.TemporaryDirectory() as d:
            p1 = self._setup_store(d)
            jsonl(p1 / 'links.jsonl', [
                {'saying': 's-chinese-n1', 'wisdom': 'law-x', 'relation': 'divergence',
                 'divergence_kind': 'bogus-kind', 'part': 'p1', 'note': 'n', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n3', 'wisdom': 'law-x', 'relation': 'scope',
                 'divergence_kind': 'normative', 'part': 'p3', 'note': 'n', 'read_by': 'r', 'checked': True},
            ])
            dk = Path(d, 'theories', 'becoming', 'results', 'wisdom', 'divergence_kinds')
            jsonl(dk / 'bad.jsonl', [{
                'saying': 's-chinese-n3', 'wisdom': 'law-x',
                'divergence_kind': 'normative', 'owner': 'SS1', 'reason': 'targets scope link',
            }])
            rep = wisdom.Report()
            wisdom.check_folders([str(p1)], [], REG, d, rep)
            self.assertTrue(any('bogus-kind' in e for e in rep.errors), rep.errors)
            self.assertTrue(any('only allowed on divergence links' in e for e in rep.errors), rep.errors)
            self.assertTrue(any('does not match any relation=="divergence"' in e for e in rep.errors), rep.errors)

    def test_frontier_triage_sidecar_and_frontier_render(self):
        with tempfile.TemporaryDirectory() as d:
            p1 = self._setup_store(d)
            jsonl(p1 / 'sayings.jsonl', [
                saying('s-chinese-n1', '知足不辱'),
                saying('s-chinese-n2', '生生之谓易'),
                saying('s-chinese-n3', '道可道'),
                saying('s-chinese-n4', '未见其止'),
            ])
            jsonl(p1 / 'links.jsonl', [
                {'saying': 's-chinese-n1', 'wisdom': 'law-x', 'relation': 'divergence',
                 'divergence_kind': 'normative', 'part': 'p1', 'note': 'norm note', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n2', 'wisdom': 'law-x', 'relation': 'divergence',
                 'divergence_kind': 'unproved-dynamics', 'part': 'p2', 'note': 'dyn note', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n3', 'wisdom': 'law-x', 'relation': 'scope',
                 'part': 'p3', 'note': 'scope note', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n4', 'wisdom': None, 'relation': 'no-counterpart',
                 'part': 'p4', 'note': 'nc note', 'read_by': 'r', 'checked': True},
            ])
            ft = Path(d, 'theories', 'becoming', 'results', 'wisdom', 'frontier_triage')
            jsonl(ft / 'triage.jsonl', [
                {'saying': 's-chinese-n2', 'wisdom': 'law-x', 'triage_type': 'dynamics',
                 'kind': 'open-mechanism', 'owner': 'FM3', 'reason': 'formalizable mechanism'},
                {'saying': 's-chinese-n4', 'triage_type': 'no-counterpart',
                 'kind': 'normative-or-theological', 'owner': 'FM3', 'reason': 'normative claim'},
            ])
            rep = wisdom.Report()
            rows_by = wisdom.check_folders([str(p1)], [], REG, d, rep)
            self.assertEqual(rep.errors, [])
            conn = sqlite3.connect(':memory:')
            self.addCleanup(conn.close)
            store_dir = Path(d, 'theories', 'becoming', 'results', 'wisdom')
            wisdom.index_tables(conn, rows_by, REG, {'law-x'}, checks={},
                                div_kinds=wisdom.load_divergence_kinds(str(store_dir), REG),
                                frontier_triage=wisdom.load_frontier_triage(str(store_dir), REG))
            front = wisdom.frontier_page(conn)
            self.assertIn('### Open Dynamical Frontier triage', front)
            self.assertIn('| `open-mechanism` |', front)
            self.assertIn('### Saying-level deduplicated frontier (append-only relink-aware)', front)
            self.assertIn('### No-counterpart triage', front)
            self.assertIn('| `normative-or-theological` |', front)

    def test_saying_level_dedup_collapses_relinks_and_multi_pass_duplicates(self):
        with tempfile.TemporaryDirectory() as d:
            p1 = self._setup_store(d)
            jsonl(p1 / 'sayings.jsonl', [
                saying('s-chinese-n1', '知足不辱'),
                saying('s-chinese-n2', '生生之谓易'),
                saying('s-chinese-n3', '道可道'),
                saying('s-chinese-n4', '未见其止'),
            ])
            # Append-only links:
            # - s-chinese-n1 has two open-mechanism links AND is superseded by concrete record relink scope-rec
            # - s-chinese-n2 has two open-mechanism links (neither superseded) -> dedups to 1 active saying
            # - s-chinese-n3 has a no-counterpart link superseded by scope-rec
            # - s-chinese-n4 has an active no-counterpart open-mechanism link
            jsonl(p1 / 'links.jsonl', [
                {'saying': 's-chinese-n1', 'wisdom': 'w-measure', 'relation': 'divergence',
                 'divergence_kind': 'unproved-dynamics', 'part': 'p1', 'note': 'n1', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n1', 'wisdom': 'law-a', 'relation': 'divergence',
                 'divergence_kind': 'mixed', 'part': 'p1b', 'note': 'n1b', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n1', 'wisdom': 'rec-rel', 'relation': 'divergence',
                 'divergence_kind': 'unproved-dynamics', 'part': 'p1c', 'note': 'n1c', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n2', 'wisdom': 'w-measure', 'relation': 'divergence',
                 'divergence_kind': 'unproved-dynamics', 'part': 'p2', 'note': 'n2', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n2', 'wisdom': 'law-x', 'relation': 'divergence',
                 'divergence_kind': 'unproved-dynamics', 'part': 'p2b', 'note': 'n2b', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n3', 'wisdom': None, 'relation': 'no-counterpart',
                 'part': 'p3', 'note': 'nc3', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n3', 'wisdom': 'rec-rel', 'relation': 'scope',
                 'part': 'p3b', 'note': 'scope3', 'read_by': 'r', 'checked': True},
                {'saying': 's-chinese-n4', 'wisdom': None, 'relation': 'no-counterpart',
                 'part': 'p4', 'note': 'nc4', 'read_by': 'r', 'checked': True},
            ])
            ft = Path(d, 'theories', 'becoming', 'results', 'wisdom', 'frontier_triage')
            jsonl(ft / 'triage.jsonl', [
                {'saying': 's-chinese-n1', 'wisdom': 'w-measure', 'triage_type': 'dynamics',
                 'kind': 'open-mechanism', 'owner': 'T', 'reason': 'old pass'},
                {'saying': 's-chinese-n1', 'wisdom': 'law-a', 'triage_type': 'dynamics',
                 'kind': 'open-mechanism', 'owner': 'T', 'reason': 'old pass 2'},
                {'saying': 's-chinese-n1', 'wisdom': 'rec-rel', 'triage_type': 'dynamics',
                 'kind': 'empirical-or-historical', 'owner': 'T', 'reason': 'relinked to concrete record'},
                {'saying': 's-chinese-n2', 'wisdom': 'w-measure', 'triage_type': 'dynamics',
                 'kind': 'open-mechanism', 'owner': 'T', 'reason': 'open dyn'},
                {'saying': 's-chinese-n2', 'wisdom': 'law-x', 'triage_type': 'dynamics',
                 'kind': 'open-mechanism', 'owner': 'T', 'reason': 'same saying second row'},
                {'saying': 's-chinese-n3', 'triage_type': 'no-counterpart',
                 'kind': 'open-mechanism', 'owner': 'T', 'reason': 'prior nc superseded by scope'},
                {'saying': 's-chinese-n4', 'triage_type': 'no-counterpart',
                 'kind': 'open-mechanism', 'owner': 'T', 'reason': 'active nc open mechanism'},
            ])
            rep = wisdom.Report()
            rows_by = wisdom.check_folders([str(p1)], [], REG, d, rep)
            self.assertEqual(rep.errors, [])
            conn = sqlite3.connect(':memory:')
            self.addCleanup(conn.close)
            store_dir = Path(d, 'theories', 'becoming', 'results', 'wisdom')
            wisdom.index_tables(conn, rows_by, REG, {'rec-rel', 'law-x'}, checks={},
                                div_kinds=wisdom.load_divergence_kinds(str(store_dir), REG),
                                frontier_triage=wisdom.load_frontier_triage(str(store_dir), REG))
            dedup = wisdom._dedup_open_frontier(conn)
            self.assertEqual(dedup['open_dynamics_unique_sayings'], 2)
            self.assertEqual(dedup['open_mechanism_link_rows'], 4)
            self.assertEqual(dedup['open_mechanism_unique_sayings'], 2)
            self.assertEqual(dedup['open_mechanism_superseded_by_relink'], 1)
            self.assertEqual(dedup['open_mechanism_active_sayings'], 1)
            self.assertEqual(dedup['no_counterpart_unique_sayings'], 2)
            self.assertEqual(dedup['no_counterpart_superseded_by_link'], 1)
            self.assertEqual(dedup['no_counterpart_active_by_kind'], {'open-mechanism': 1})
            self.assertEqual(dedup['combined_active_open_mechanism_sayings'], 2)
            front = wisdom.frontier_page(conn)
            self.assertIn('| Combined active `open-mechanism` sayings | — | — | — | 2 |', front)


if __name__ == '__main__':
    unittest.main()
