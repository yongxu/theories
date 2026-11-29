"""The Lean catalogue's document scan asks the tree again each time: a page a render writes after the first scan is
linked in the same render (lean_catalogue.documents, local_link's cache cleared)."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import lean_catalogue  # noqa: E402


class DocumentScanTests(unittest.TestCase):
    def test_only_git_visible_targets_contribute_to_the_document_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve() / 'repo'
            subprocess.run(['git', 'init', '-q', str(root)], check=True)
            (root / '.gitignore').write_text('private/\nignored-link\n*.kept\n')
            (root / 'private').mkdir()
            (root / 'private/secret.md').write_text('')
            (root / 'public').mkdir()
            (root / 'public/saved.kept').write_text('')
            subprocess.run(['git', 'add', '-f', 'public/saved.kept'], cwd=root, check=True)
            (root / 'public/draft.md').write_text('')
            (root / 'alias').symlink_to('public', target_is_directory=True)
            (root / 'ignored-link').symlink_to('public/draft.md')
            (root / 'private-link').symlink_to('private/secret.md')
            (root.parent / 'outside').write_text('')
            (root / 'outside-link').symlink_to('../outside')
            links = ['public/saved.kept', 'public/', 'alias/draft.md', 'ignored-link',
                     'private/secret.md', 'private/', 'private-link', 'outside-link', '../outside']
            (root / 'DOC.md').write_text('\n'.join(f'[link]({target})' for target in links))
            with patch.object(lean_catalogue, 'ROOT', root), patch.object(lean_catalogue, '_mirror_folders', lambda: {}):
                docs, _ = lean_catalogue.documents()
                self.assertEqual(docs['DOC.md']['local_links'], ['public', 'public/draft.md', 'public/saved.kept'])
                self.assertIsNone(lean_catalogue.local_link('DOC.md', 'ignored-link'))
                (root / 'public/new.md').write_text('')
                (root / 'DOC.md').write_text('[new](public/new.md)')
                docs, _ = lean_catalogue.documents()
                self.assertEqual(docs['DOC.md']['local_links'], ['public/new.md'])

    def test_a_file_written_after_the_first_scan_is_linked(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / 'theories').mkdir()
            (root / 'theories/DOC.md').write_text('# D\n\n[new](NEW.lean)\n')
            with patch.object(lean_catalogue, 'ROOT', root), patch.object(lean_catalogue, '_mirror_folders', lambda: {}), \
                    patch.object(lean_catalogue, 'discover', lambda glob: ['theories/DOC.md']):
                _, before = lean_catalogue.documents()
                (root / 'theories/NEW.lean').write_text('')
                _, after = lean_catalogue.documents()
        self.assertNotIn('theories/NEW.lean', before)
        self.assertEqual(after.get('theories/NEW.lean'), ['theories/DOC.md'])


if __name__ == '__main__':
    unittest.main()
