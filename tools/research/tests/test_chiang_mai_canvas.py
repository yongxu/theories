"""The Chiang Mai fiction canvas (tools/publishing/build_chiang_mai_canvas.py) takes longer text (row NW, Ren's word).

AI-written (30 November 2026). Today's draft builds the one page at its own size with no row grown; a draft whose
columns are four times as long and whose story has twice as many, longer items builds one taller page with every word
in it. Each build writes into a temporary folder, never output/. Skipped where reportlab, pypdf or the macOS faces the
canvas uses are missing.
"""
from __future__ import annotations

import importlib.util
from pathlib import Path
import re
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

MISSING = [m for m in ('reportlab', 'pypdf') if importlib.util.find_spec(m) is None]
FONTDIR = Path('/System/Library/Fonts/Supplemental')
FACES = ['Arial.ttf', 'Arial Bold.ttf', 'Arial Italic.ttf', 'DIN Condensed Bold.ttf']
NO_FACES = [f for f in FACES if not (FONTDIR / f).is_file()]


@unittest.skipIf(MISSING, f'needs {", ".join(MISSING)} (not installed here)')
@unittest.skipIf(NO_FACES, f'needs the macOS faces {", ".join(NO_FACES)}')
class ChiangMaiCanvasTests(unittest.TestCase):
    def setUp(self):
        from tools.publishing import build_chiang_mai_canvas as canvas
        self.canvas = canvas
        self.tmp = tempfile.TemporaryDirectory()
        self.out = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def text(self, pdf):
        from pypdf import PdfReader
        r = PdfReader(pdf)
        return len(r.pages), float(r.pages[0].mediabox.height), ' '.join(r.pages[0].extract_text().split())

    def test_todays_draft_keeps_the_page(self):
        info = self.canvas.build(self.canvas.SOURCE, self.out / 'today.pdf')
        self.assertEqual(sum(info['grown'].values()), 0)
        pages, h, _ = self.text(self.out / 'today.pdf')
        self.assertEqual((pages, h), (1, 809.0))
        self.assertEqual(self.canvas.check(self.out / 'today.pdf'), [])

    def test_a_longer_draft_grows_the_page_and_keeps_every_word(self):
        md = self.canvas.SOURCE.read_text()
        marks = []

        def longer(m):
            heading, body = m.group(1), m.group(2).strip()
            mark = f'Marker{len(marks)}word'
            marks.append(mark)
            return f'## {heading}\n\n' + ' '.join([body] * 4) + f' {mark} closes this column.\n\n'
        for h in self.canvas.SECTIONS:
            md = re.sub(r'## (' + re.escape(h) + r')\n\n(.*?)\n\n(?=## )', longer, md, count=1, flags=re.S)
        story = re.findall(r'^- \*\*\d{4}.*$', md, flags=re.M)  # the Story's dated items
        extra = '\n'.join(f'{s} Item{i}word goes on, as long as it needs to.' for i, s in enumerate(story * 2))
        md = md.replace('\n'.join(story), extra)
        src = self.out / 'longer.md'
        src.write_text(md)
        info = self.canvas.build(src, self.out / 'longer.pdf')
        self.assertGreater(info['grown']['columns'], 0)
        self.assertGreater(info['grown']['story'], 0)
        pages, h, text = self.text(self.out / 'longer.pdf')
        self.assertEqual(pages, 1)
        self.assertGreater(h, 809.0)
        compact = text.replace(' ', '')
        for mark in marks + [f'Item{i}word' for i in range(len(story) * 2)]:
            self.assertIn(mark, compact)
        self.assertLessEqual(info['story_end'], info['story_room'] + 1e-6)  # the story ends inside its grown row


if __name__ == '__main__':
    unittest.main()
