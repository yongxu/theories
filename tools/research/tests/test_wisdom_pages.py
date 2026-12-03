"""Stage 5: check the reader's views against the store, not a frozen census."""
import collections
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile
import unittest

from tools.research import wisdom


def cli(script, *args):
    return subprocess.check_output([sys.executable, '-B', 'tools/research/' + script, *args], cwd=wisdom.ROOT, text=True)


class StorePages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.out = Path(tmp.name, 'atlas')
        cls.summary = json.loads(cli('atlas.py', 'wisdom-pages', '--out', cls.out))
        cls.conn = sqlite3.connect(':memory:')
        cls.addClassCleanup(cls.conn.close)
        wisdom.index_store(cls.conn)

    def test_cli_previews_are_identical_and_default_atlas_still_resolves(self):
        with tempfile.TemporaryDirectory() as tmp:
            cli('wisdom.py', 'pages', '--out', tmp)
            actual = {path.relative_to(self.out) for path in self.out.rglob('*.md')}
            self.assertEqual(actual, {path.relative_to(tmp) for path in Path(tmp).rglob('*.md')})
            self.assertEqual(self.summary['pages_written'], len(actual))
            for name in actual:
                self.assertEqual((self.out / name).read_bytes(), (Path(tmp) / name).read_bytes(), name)
        resolved = json.loads(cli('atlas.py', '--json'))
        self.assertFalse(resolved['errors'])
        self.assertTrue(resolved['atlas']['dynamics'])

    def test_indexes_and_each_saying_in_its_two_views(self):
        index = (self.out / 'README.md').read_text()
        for view in ('languages', 'systems', 'words', 'matrix', 'frontier', 'contrary'):
            self.assertIn(f']({view}.md)', index)
        sayings = self.conn.execute('SELECT id, lang, script, system, text, line_id FROM wisdom_saying').fetchall()
        for folder, listing, groups in (
            ('by-language', 'languages', {row[1] for row in sayings}),
            ('by-system', 'systems', {row[3].split('/')[0] for row in sayings}),
        ):
            docs = {path.stem: path.read_text() for path in (self.out / folder).glob('*.md')}
            self.assertEqual(set(docs), groups)
            text = (self.out / (listing + '.md')).read_text()
            lines = collections.defaultdict(set)
            for sid, lang, script, system, quote, line in sayings:
                key = lang if listing == 'languages' else system.split('/')[0]
                lines[key].add(line)
                self.assertIn(f'`{sid}` · independent line `{line}`', docs[key])
                if quote:
                    self.assertIn(wisdom._span(quote, lang, script), docs[key])
            self.assertEqual(re.findall(r'\]\(' + folder + r'/([^/]+?)\.md\)', text),
                             sorted(groups, key=lambda key: (-len(lines[key]), key)))
            for key, member in docs.items():
                for target in re.findall(r'\]\(([^ )]+\.md)\)', member):
                    self.assertTrue((self.out / folder / target).is_file(), (key, target))

    def test_matrix_cells_and_law_links_count_independent_lines_and_readings(self):
        matrix = (self.out / 'matrix.md').read_text()
        self.assertLess(len(matrix.encode()), 300_000)
        curated, laws = matrix.split('## Top law wisdoms')
        columns = re.findall(r'\]\(by-system/([\w-]+)\.md\)', curated)
        self.assertEqual(set(columns), {path.stem for path in (self.out / 'by-system').glob('*.md')})
        index = (self.out / 'README.md').read_text()
        for wid, in self.conn.execute('SELECT id FROM wisdom_node'):
            by_family = collections.defaultdict(set)
            for system, line in self.conn.execute('SELECT s.system, s.line_id FROM wisdom_link l JOIN wisdom_saying s '
                                                   'ON l.saying=s.id WHERE l.wisdom=?', (wid,)):
                by_family[system.split('/')[0]].add(line)
            row = next(row for row in curated.splitlines() if f']({wid}.md)' in row)
            self.assertEqual(row.strip('| ').split(' | ')[1:], [str(len(by_family[key]) or '—') for key in columns])
            self.assertIn(f']({wid}.md)', index)
        for law, langs, systems, lines, _, links in self.conn.execute('SELECT * FROM wisdom_law_reach'):
            counts = dict(self.conn.execute('SELECT relation, COUNT(*) FROM wisdom_law_link WHERE law=? GROUP BY relation', (law,)))
            self.assertIn(wisdom._table_row(f'[{law}]({law}.md)', lines, langs, systems, links,
                          *(counts.get(rel, 0) for rel in ('agreement', 'scope', 'divergence', 'contrary-reading', 'situational'))), laws)
            self.assertIn(f']({law}.md)', index)
            self.assertTrue((self.out / (law + '.md')).is_file())

    def test_every_term_and_every_direct_cluster(self):
        clusters, terms = (self.out / 'words.md').read_text().split('## All tracked terms by language')
        self.assertCountEqual(re.findall(r'`(t-[\w-]+)`', terms), [term for term, in self.conn.execute('SELECT id FROM wisdom_term')])
        sections = {title: body for title, body in re.findall(r'^### (.*?)\n(.*?)(?=^### |\Z)', clusters, re.M | re.S)}
        matches = self.conn.execute('SELECT lang, word, other_word FROM wisdom_word_senses').fetchall()
        self.assertEqual(len(matches), len(sections))
        for lang, word, other in matches:
            title = f'{lang}: {word}' + (f' / {other}' if other != word else '')
            members = self.conn.execute('SELECT term FROM wisdom_term_match JOIN wisdom_term ON term=id '
                                        'WHERE lang=? AND wisdom_term_match.word=? AND other_word=?', (lang, word, other))
            self.assertCountEqual(re.findall(r'`(t-[\w-]+)`', sections[title]), [term for term, in members])


class PreviewEdges(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name, 'pages')
        self.conn = sqlite3.connect(':memory:')
        self.addCleanup(self.conn.close)
        wisdom.index_tables(self.conn, {}, wisdom.load_registry(), set(), checks={})
        self.conn.executemany("INSERT INTO wisdom_saying(id,text,lang,system,basis,line_id,origin) VALUES (?,?,'lzh',"
                              "'chinese/demo','cited',?,'pass')", [(sid, '見|道\n見', sid) for sid in ('s-none', 's-linked', 's-gap')])
        self.conn.executemany("INSERT INTO wisdom_link(saying,wisdom,pass,is_record,relation,origin,link_id) "
                              "VALUES (?,?,'pass',0,?,'pass',?)", [('s-linked', 'orphan', 'scope', 1), ('s-gap', None, 'no-counterpart', 2)])
        self.conn.execute("INSERT INTO wisdom_term VALUES ('t-one','pass','a|b','fil',NULL,'other/test',?,NULL,'pass')", ('x\ny',))
        self.conn.execute("INSERT INTO wisdom_term_form VALUES ('t-one','x|y',NULL)")
        self.conn.execute("INSERT INTO wisdom_term_notion VALUES ('t-one','example','differs')")
        wisdom.write_pages(self.out, self.conn)

    def test_no_invented_targets_and_no_table_or_verbatim_damage(self):
        for name in ('by-language/lzh.md', 'by-system/chinese.md'):
            text = (self.out / name).read_text()
            self.assertIn('orphan · **scope**', text)
            self.assertNotIn('orphan.md', text)
            self.assertIn('**no-counterpart**', text)
            self.assertIn('`s-none`', text)
            self.assertIn('<span lang="lzh">見|道\n見</span>', text)
        words = (self.out / 'words.md').read_text()
        for fragment in ('a&#124;b', 'x<br>y', 'x&#124;y', 'example (differs)', 'other/test'):
            self.assertIn(fragment, words)
        for target in ('by-language/fil.md', 'by-system/other.md'):
            self.assertNotIn(target, words)

    def test_nested_edit_missing_extra_and_cleanup(self):
        names = ['by-language/lzh.md', 'by-system/chinese.md', 'by-system/obsolete/left.md']
        (self.out / names[0]).write_text('edited')
        (self.out / names[1]).unlink()
        stale = self.out / names[2]
        stale.parent.mkdir()
        stale.write_text('stale')
        keep = self.out / 'by-system/keep.txt'
        keep.write_text('keep')
        self.assertEqual(wisdom.pages_behind(self.conn, self.out), names)
        wisdom.write_pages(self.out, self.conn)
        self.assertEqual(wisdom.pages_behind(self.conn, self.out), [])
        self.assertFalse(stale.parent.exists())
        self.assertEqual(keep.read_text(), 'keep')
