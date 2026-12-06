import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from tools.research import moves, paths, research


class AnchorTests(unittest.TestCase):
    def test_github_anchor_rules(self):
        self.assertEqual(moves.github_slug('9. 形式脊柱 / The formal spine'), '9-形式脊柱--the-formal-spine')
        self.assertEqual(moves.github_slug('落地队列 / Landing queue'), '落地队列--landing-queue')
        self.assertEqual(moves.github_slug('What `change_readings` says: (a) *new*'), 'what-change_readings-says-a-new')
        self.assertEqual(moves.github_slug('“生生”与‘生成’——关系'), '生生与生成关系')
        self.assertEqual(moves.github_slug('[Link](x.md) and **bold**'), 'link-and-bold')

    def test_anchors_cover_duplicates_setext_and_explicit_ids(self):
        body = ('---\ntitle: x\n---\n# Same\n\n## Same\n\nSetext 标题\n---\n\n<a id="old-anchor"></a>\n'
                '<a name="named"></a>\n```\n# Not a heading\n<a id="in-code"></a>\n```\n')
        found = moves.anchors(body)
        self.assertTrue({'same', 'same-1', 'setext-标题', 'old-anchor', 'named'} <= found, found)
        self.assertNotIn('not-a-heading', found)
        self.assertNotIn('in-code', found)
        self.assertNotIn('title-x', found)

    def test_links_skip_code_footnotes_and_external(self):
        body = ('[a](a.md) `[b](b.md)` [c](<c d.md#x> "t") [e](https://example.org)\n'
                '[^note]: **Proved**\n[ref]: r.md\n<a href="h.md">h</a>\n```\n[f](f.md)\n```\n')
        targets = [raw for _s, _e, raw in moves.links(body)]
        self.assertEqual(targets, ['a.md', '<c d.md#x>', 'https://example.org', 'r.md', 'h.md'])
        self.assertIsNone(moves.split_target('https://example.org'))
        self.assertEqual(moves.split_target('<c d.md#x>'), ('c d.md', '', 'x'))
        self.assertEqual(moves.resolve('a/b/C.md', '../D.md'), 'a/D.md')
        self.assertIsNone(moves.resolve('a/C.md', '../../D.md'))


class LinkCheckTests(unittest.TestCase):
    def test_reports_broken_live_links_only(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {
                'docs/A.md': '# A\n[ok](B.md#范围--scope) [bad](missing.md) [anchor](B.md#nope) [self](#a) [dir](../docs/)\n',
                'docs/B.md': '# 范围 / Scope\n',
                'docs/history/OLD.md': '[bad](gone.md)\n',
                'sources/S.md': '[bad](gone.md)\n',
                'runs/20261016T121942.123456Z/R.md': '[bad](gone.md)\n',
            }
            for name, body in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(body)
            subprocess.run(['git', 'init', '-q'], cwd=root, check=True)
            subprocess.run(['git', 'add', '-A'], cwd=root, check=True)
            result = moves.check_links(root, classifier=paths.Classifier(settings={}, root=root, generated=set()))
            self.assertEqual(result['broken'], 2, result['list'])
            self.assertEqual({b['target'] for b in result['list']}, {'missing.md', 'B.md#nope'})
            self.assertEqual(result['broken_by_kind'], {'missing-anchor': 1, 'missing-path': 1})
            self.assertEqual(result['by_directory'], {'docs': 2})
            limited = moves.check_links(root, only=['docs/B.md'], classifier=paths.Classifier(settings={}, root=root, generated=set()))
            self.assertEqual(limited['broken'], 0)

    def test_targets_outside_the_repository_are_listed_not_counted(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {
                '.gitignore': 'audio/*.m4a\n',
                'docs/A.md': '[audio](../audio/original.m4a) [sub](../sub/README.md) [gone](../audio/notes.md)\n'
                             'Notation \\(X(0)=k[E](0)\\) is not a link. [abs](/Users/someone/repo/docs/A.md)\n',
                'docs/frozen-copy/C.md': '[bad](gone.md)\n',
                'docs/PINNED.md': '[bad](gone.md)\n',
            }
            for name, body in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(body)
            subprocess.run(['git', 'init', '-q'], cwd=root, check=True)
            subprocess.run(['git', 'add', '-A'], cwd=root, check=True)
            subprocess.run(['git', 'update-index', '--add', '--cacheinfo', '160000,' + '1' * 40 + ',sub'], cwd=root, check=True)
            settings = {'path_roles': {'evidence_paths': {'docs/frozen-copy/': 'a frozen copy', 'docs/PINNED.md': 'hashed'}}}
            classifier = paths.Classifier(settings=settings, root=root, generated=set())
            self.assertEqual(classifier.role('docs/frozen-copy/C.md'), 'evidence')
            self.assertEqual(classifier.role('docs/PINNED.md'), 'evidence')
            self.assertEqual(classifier.role('docs/PINNED.md.bak'), 'live')
            result = moves.check_links(root, classifier=classifier)
            self.assertEqual(sorted((b['target'], b['kind']) for b in result['list']),
                             [('../audio/notes.md', 'missing-path'), ('/Users/someone/repo/docs/A.md', 'absolute-path')])
            self.assertEqual(sorted((b['target'], b['kind']) for b in result['not_in_repository']),
                             [('../audio/original.m4a', 'ignored-by-git'), ('../sub/README.md', 'in-submodule')])

    def test_frozen_dir_resolves_moved_targets_via_receipts(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {
                'experiments/lab/FREEZE-SPEC.json': '{"frozen": true}\n',
                'experiments/lab/README.md': '[old](../../docs/OLD.md#sec) [missing](../../docs/NOPE.md)\n',
                'docs/moved/NEW.md': '# Sec\n',
                '_process/architecture/moves/m1.json': json.dumps({
                    'files': [{'old_path': 'docs/OLD.md', 'new_path': 'docs/moved/NEW.md'}]
                }),
            }
            for name, body in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(body)
            subprocess.run(['git', 'init', '-q'], cwd=root, check=True)
            subprocess.run(['git', 'add', '-A'], cwd=root, check=True)
            settings = {'move_pin_manifests': ['**/*freeze*.json'], 'move_receipts': '_process/architecture/moves'}
            classifier = paths.Classifier(settings=settings, root=root, generated=set())
            result = moves.check_links(root, only=['experiments/lab'], classifier=classifier)
            self.assertEqual([(b['target'], b['kind']) for b in result['list']],
                             [('../../docs/NOPE.md', 'missing-path')])

    def test_links_changed_paths_incremental_and_sound_fallbacks(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for rel, body in {
                'docs/A.md': '# A\n## Keep\n[b](B.md#sec)\n',
                'docs/B.md': '# B\n## Sec\n',
                'src/code.py': 'x = 1\n',
            }.items():
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(body)
            subprocess.run(['git', 'init', '-q', '-b', 'main'], cwd=root, check=True)
            subprocess.run(['git', 'config', 'user.name', 'Test'], cwd=root, check=True)
            subprocess.run(['git', 'config', 'user.email', 't@t.invalid'], cwd=root, check=True)
            subprocess.run(['git', 'add', '-A'], cwd=root, check=True)
            subprocess.run(['git', 'commit', '-q', '-m', 'base'], cwd=root, check=True)
            subprocess.run(['git', 'checkout', '-q', '-b', 'feat'], cwd=root, check=True)

            # 1. Pure non-Markdown change -> empty list (skip link scan)
            (root / 'src/code.py').write_text('x = 2\n')
            subprocess.run(['git', 'commit', '-q', '-am', 'py only'], cwd=root, check=True)
            sel, mode = research.links_changed_paths(root, 'main')
            self.assertEqual(sel, [])
            self.assertEqual(mode, 'incremental_no_md_changes')

            # 2. Add/edit Markdown while keeping existing anchors -> only changed .md selected
            (root / 'docs/B.md').write_text('# B\n## Sec\n## Added\n')
            (root / 'docs/C.md').write_text('# C\n[a](A.md#keep)\n')
            subprocess.run(['git', 'add', 'docs/B.md', 'docs/C.md'], cwd=root, check=True)
            subprocess.run(['git', 'commit', '-q', '-m', 'add md'], cwd=root, check=True)
            sel, mode = research.links_changed_paths(root, 'main')
            self.assertEqual(mode, 'incremental')
            self.assertEqual(sel, ['docs/B.md', 'docs/C.md'])

            # 3. Removing an anchor from a modified live .md -> falls back to full scan
            (root / 'docs/B.md').write_text('# B\n## Added\n')
            subprocess.run(['git', 'commit', '-q', '-am', 'drop anchor'], cwd=root, check=True)
            sel, mode = research.links_changed_paths(root, 'main')
            self.assertIsNone(sel)
            self.assertEqual(mode, 'full_fallback_removed_anchor')

            # 4. Restoring anchor and deleting a base file -> falls back to full scan
            (root / 'docs/B.md').write_text('# B\n## Sec\n## Added\n')
            subprocess.run(['git', 'rm', '-q', 'docs/A.md'], cwd=root, check=True)
            subprocess.run(['git', 'commit', '-q', '-am', 'delete A'], cwd=root, check=True)
            sel, mode = research.links_changed_paths(root, 'main')
            self.assertIsNone(sel)
            self.assertEqual(mode, 'full_fallback_deleted_file')


if __name__ == '__main__':
    unittest.main()
