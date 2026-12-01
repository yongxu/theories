"""`research.py check --indexes` and `render --indexes`: the six directory indexes alone, compared or written in
seconds by the integrator's batch after its last merge of main (row NS, at Ren's word of 30 November 2026,
"pages written only by the integrator's batch"). AI-written (Claude Opus, row NS), 30 November 2026."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools.research import indexes, navigation, research

PAGE = 'sources/README.md'


class IndexRenderTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.writes = []
        self.renders = []
        self.inventory = [['sources/a.md']]

        def write_views(outputs, initial=None):
            self.writes.append((dict(outputs), dict(initial or {})))
            for path, body in outputs.items():
                (self.root / path).parent.mkdir(parents=True, exist_ok=True)
                (self.root / path).write_text(body)
            return []

        for patcher in (patch.object(research, 'ROOT', self.root),
                        patch.object(research, 'index_inventory', lambda: self.inventory[0]),
                        patch.object(navigation, 'write_views', write_views),
                        patch.object(indexes, 'adopted', lambda: {'adopted.md': 'hash'})):
            patcher.start()
            self.addCleanup(patcher.stop)

    def renders_as(self, *bodies):
        """indexes.render answers each body in turn, then the last one again."""
        def render():
            body = bodies[min(len(self.renders), len(bodies) - 1)]
            self.renders.append(body)
            return {PAGE: body}
        return patch.object(indexes, 'render', render)

    def put(self, body):
        (self.root / PAGE).parent.mkdir(parents=True, exist_ok=True)
        (self.root / PAGE).write_text(body)

    def test_check_fails_on_a_stale_page_names_the_command_and_writes_nothing(self):
        self.put('old\n')
        with self.renders_as('new\n'):
            code, result = research.check_or_render_indexes()
        self.assertEqual(code, 1)
        self.assertEqual(result['differ'], [PAGE])
        self.assertIn('render --indexes', result['errors'][0])
        self.assertEqual(self.writes, [])

    def test_check_passes_when_every_page_is_current(self):
        self.put('same\n')
        with self.renders_as('same\n'):
            self.assertEqual(research.check_or_render_indexes(), (0, {
                'pages': list(indexes.PAGES), 'differ': [], 'written': [], 'errors': [],
                'scope': 'The six directory indexes only: files counted, titles, the directive register.'}))

    def test_render_writes_only_the_pages_that_differ_through_the_guarded_writer(self):
        self.put('old\n')
        with self.renders_as('new\n'):
            code, result = research.check_or_render_indexes(write=True)
        self.assertEqual((code, result['written'], result['differ']), (0, [PAGE], []))
        self.assertEqual(self.writes, [({PAGE: 'new\n'}, {'adopted.md': 'hash'})])
        self.assertEqual((self.root / PAGE).read_text(), 'new\n')

    def test_render_reads_again_so_a_page_it_added_is_counted(self):
        self.put('old\n')
        with self.renders_as('first\n', 'counted\n'):
            code, result = research.check_or_render_indexes(write=True)
        self.assertEqual(code, 0)
        self.assertEqual([w[0] for w in self.writes], [{PAGE: 'first\n'}, {PAGE: 'counted\n'}])

    def test_render_writes_nothing_when_current(self):
        self.put('same\n')
        with self.renders_as('same\n'):
            self.assertEqual(research.check_or_render_indexes(write=True)[0], 0)
        self.assertEqual(self.writes, [])

    def test_a_file_added_during_the_run_fails_it(self):
        self.put('same\n')

        def render():
            self.inventory[0] = ['sources/a.md', 'sources/b.md']
            return {PAGE: 'same\n'}
        with patch.object(indexes, 'render', render):
            code, result = research.check_or_render_indexes()
        self.assertEqual(code, 1)
        self.assertIn('added or removed during this run', result['errors'][-1])

    def test_a_missing_link_in_a_page_is_an_error(self):
        self.put('[gone](gone.md)\n')
        with self.renders_as('[gone](gone.md)\n'):
            code, result = research.check_or_render_indexes(write=True)
        self.assertEqual(code, 1)
        self.assertIn('missing link gone.md', result['errors'][0])
        self.assertEqual(self.writes, [])


if __name__ == '__main__':
    unittest.main()
