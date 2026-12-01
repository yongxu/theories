"""Build the one-page Generative Chiang Mai 2045 fiction canvas (a vector re-creation of the Cosmolocal CNX worksheet).

Reads output/pdf/generative-chiang-mai-2045.md and writes output/pdf/generative-chiang-mai-2045.pdf, both from the
repository root found from this file's place; `--out PATH` writes the PDF elsewhere (and `--source PATH` reads another
draft). Needs reportlab and pypdf, and the Arial and DIN Condensed faces of macOS.

No text is cut and no length stops the build (board row NW, Ren's word of 30 November 2026: no hard limit on how many
words a thing needs). The worksheet's rows keep their present heights while their text fits; a row whose text needs
more room grows downward, everything below it moves down with it, and the page grows taller by as much, so the canvas
stays one page. With today's text nothing grows.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
from xml.sax.saxutils import escape

from reportlab.pdfgen import canvas as rl_canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'output/pdf'
SOURCE = OUT / 'generative-chiang-mai-2045.md'
PDF = OUT / 'generative-chiang-mai-2045.pdf'

FONTDIR = Path('/System/Library/Fonts/Supplemental')
FONTS = [('Body', 'Arial.ttf'), ('BodyBold', 'Arial Bold.ttf'), ('BodyItalic', 'Arial Italic.ttf'),
         ('Heading', 'DIN Condensed Bold.ttf')]

W, H0 = 1440, 809
PLUM = HexColor('#6A4963')
PALE = HexColor('#E2DDE1')
GOLD = HexColor('#F3D28D')
INK = HexColor('#352E37')
MUTED = HexColor('#8F8690')

TITLE = 'GENERATIVE CHIANG MAI 2045: A CITY OF MANY BEGINNINGS'
SUBTITLE = ('Shared abundance, mutual care and a regenerative culture give diverse people and communities the means to '
            'cultivate a flourishing world together.')
HEADERS = [
    ('WORLD / SITUATION / SCENARIO, 2045',
     'what has transpired in the larger world or context?<br/>pick 1-2 focal dynamics, no need to be comprehensive'),
    ('ADAPTABILITY / FLOURISHABILITY',
     'how is this chiang mai able to thrive in this world?<br/>(from an adaptation / evolutionary / fitness pov)'),
    ('BECOMING / HOW THIS CAPABILITY GREW',
     'how has this capability developed?<br/>(practices, routines, enablers, beginnings / seeds)'),
]
SECTIONS = ['World / Situation / Scenario, 2045', 'Adaptability / Flourishability', 'Becoming / How This Capability Grew']
STORY_HINT = ('use chronological bullets, as told from 2045 looking back: how did we (begin to) grow into this adaptable '
              'condition? what seeds did it start with? what was the journey like?')
REQUIRED = ['Ren', 'MANY BEGINNINGS', '2026-2029', '2043-2045', 'Ping River', 'future generations',
            'shared prosperity and mutual care', 'Climate recovery is underway']

L, R = 48, 1394
X1, X2 = L + (R - L) / 3, L + 2 * (R - L) / 3


def register_fonts() -> None:
    for name, filename in FONTS:
        pdfmetrics.registerFont(TTFont(name, str(FONTDIR / filename)))
    pdfmetrics.registerFontFamily('Body', normal='Body', bold='BodyBold', italic='BodyItalic', boldItalic='BodyBold')


def para(txt, size=13.4, leading=17.5, color=INK, font='Body'):
    style = ParagraphStyle('p', fontName=font, fontSize=size, leading=leading,
                           textColor=color, spaceAfter=0, allowWidows=0, allowOrphans=0)
    return Paragraph(txt, style)


def height(p, width) -> float:
    """The height a paragraph takes at this width, whatever room it was given."""
    return p.wrap(width, 10 ** 6)[1]


def sections(md: str) -> dict:
    def section(heading):
        return md.split('## ' + heading + '\n\n', 1)[1].split('\n## ', 1)[0].strip()
    story = section('Story').split('\n---', 1)[0]
    return {'columns': [escape(section(h)) for h in SECTIONS],
            'story': [re.sub(r'\*\*(.*?)\*\*', r'<b>\1</b>', escape(s[2:])) for s in story.splitlines() if s.startswith('- ')]}


def build(source: Path = SOURCE, pdf: Path = PDF) -> dict:
    """Write the canvas to `pdf` from the draft at `source`; return how far the story ran and how much each row grew."""
    register_fonts()
    text_of = sections(source.read_text())
    col_w = (R - L) / 3 - 30

    # How much room each row's text needs beyond the worksheet's own (0 for today's text).
    title_fits = pdfmetrics.stringWidth(TITLE, 'Heading', 29) <= R - 65 - 15
    title_p = None if title_fits else para(escape(TITLE), size=29, leading=31, color=PLUM, font='Heading')
    grow_title = 0.0 if title_fits else height(title_p, R - 65 - 15) - 31
    sub_p = para(SUBTITLE, size=14.3, leading=18)
    grow_b = grow_title + max(0.0, height(sub_p, 1304) - 23)
    head_ps = [para(desc, size=14.3, leading=23, color=PLUM, font='BodyItalic') for _, desc in HEADERS]
    grow_c = max(0.0, max(height(p, col_w) for p in head_ps) - 49)
    body_ps = [para(t, size=13.2, leading=16.5) for t in text_of['columns']]
    grow_d = max(0.0, max(height(p, col_w) for p in body_ps) - 116)
    hint_p = para(STORY_HINT, size=14, leading=18, color=PLUM, font='BodyItalic')
    grow_e = max(0.0, height(hint_p, 1316) - 24)
    story_ps = [para(t, size=13.2, leading=16.4) for t in text_of['story']]
    story_end = 567 + sum(height(p, 1297) + 3.1 for p in story_ps)
    grow_f = max(0.0, story_end - 750)
    below_b, below_c, below_d = grow_b, grow_b + grow_c, grow_b + grow_c + grow_d
    below_e = below_d + grow_e
    total = below_e + grow_f
    H = H0 + total if total else H0  # today's page, to the byte, when nothing grows

    c = rl_canvas.Canvas(str(pdf), pagesize=(W, H))
    c.setTitle('Generative Chiang Mai 2045: A City of Many Beginnings')
    c.setAuthor("Ren's vision; synthesis drafted with Codex")
    c.setSubject('Completed Cosmolocal CNX Fiction Canvas; speculative 2045 scenario')

    def rect(x, top, width, h, fill, stroke=None, radius=0):
        c.setFillColor(fill)
        c.setStrokeColor(stroke or fill)
        if radius:
            c.roundRect(x, H - top - h, width, h, radius, stroke=bool(stroke), fill=1)
        else:
            c.rect(x, H - top - h, width, h, stroke=bool(stroke), fill=1)

    def line(x1, y1, x2, y2):
        c.setStrokeColor(PLUM)
        c.setLineWidth(1.2)
        c.line(x1, H - y1, x2, H - y2)

    def text(txt, x, top, font='Body', size=14, color=INK):
        c.setFont(font, size)
        c.setFillColor(color)
        c.drawString(x, H - top - size, txt)

    def draw(p, x, top, width) -> float:
        h = height(p, width)
        p.drawOn(c, x, H - top - h)
        return h

    # Re-created vector worksheet: the supplied image is the layout reference.
    rect(18, 13, 302, 44, GOLD, radius=8)
    text('NAME', 34, 26, 'Heading', 17, PLUM)
    text('Ren', 100, 24, 'BodyBold', 19, PLUM)
    c.setFont('Heading', 20)
    c.setFillColor(PLUM)
    c.drawRightString(1395, H - 43, 'COSMOLOCAL CNX FICTION CANVAS')

    rect(L, 78, R - L, 77, PALE)
    rect(L, 239 + below_b, R - L, 101 + grow_c, PALE)
    rect(L, 477 + below_d, R - L, 77 + grow_e, PALE)
    for y in [78, 155, 239 + below_b, 340 + below_c, 477 + below_d, 554 + below_e, 756 + total]:
        line(L, y, R, y)
    line(L, 78, L, 756 + total)
    line(R, 78, R, 756 + total)
    for x in [X1, X2]:
        line(x, 239 + below_b, x, 477 + below_d)

    text('TITLE', 63, 92, 'Heading', 21, PLUM)
    text('write this at end once story has taken shape', 63, 122, 'BodyItalic', 15, PLUM)
    if title_fits:
        text(TITLE, 65, 169, 'Heading', 29, PLUM)
    else:
        draw(title_p, 65, 169, R - 65 - 15)
    draw(sub_p, 65, 209 + grow_title, 1304)

    for x, (head, _), p in zip([L, X1, X2], HEADERS, head_ps):
        text(head, x + 15, 254 + below_b, 'Heading', 19.2, PLUM)
        draw(p, x + 15, 282 + below_b, col_w)

    for x, p in zip([L, X1, X2], body_ps):
        draw(p, x + 15, 351 + below_c, col_w)

    text('STORY', 63, 492 + below_d, 'Heading', 21, PLUM)
    draw(hint_p, 63, 521 + below_d, 1316)

    y = 567 + below_e
    for p in story_ps:
        c.setFillColor(PLUM)
        c.circle(66, H - y - 7, 2, fill=1, stroke=0)
        y += draw(p, 78, y, 1297) + 3.1

    c.setFont('Body', 8.4)
    c.setFillColor(MUTED)
    c.drawCentredString(W / 2, 21,
                        "SPECULATIVE 2045 SCENARIO  |  REN'S THEORIES  |  Worksheet: COSMOLOCAL CNX / SEAPUNK STUDIOS, SEP 2026")
    c.showPage()
    c.save()
    return {'story_end': y, 'story_room': 750 + total, 'grown': {'title': grow_b, 'headers': grow_c, 'columns': grow_d,
                                                                   'story_hint': grow_e, 'story': grow_f}, 'height': H}


def check(pdf: Path, required=REQUIRED) -> list[str]:
    """The canvas is one page and says what it must."""
    r = PdfReader(pdf)
    problems = [] if len(r.pages) == 1 else [f'{len(r.pages)} pages']
    extracted = ' '.join(r.pages[0].extract_text().split())
    return problems + [f'missing: {s}' for s in required if s not in extracted]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--out', type=Path, default=PDF, help=f'where to write the PDF (default {PDF.relative_to(ROOT)})')
    ap.add_argument('--source', type=Path, default=SOURCE, help=f'the draft to read (default {SOURCE.relative_to(ROOT)})')
    args = ap.parse_args(argv)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    info = build(args.source, args.out)
    problems = check(args.out, REQUIRED if args.source == SOURCE else ['Ren', 'MANY BEGINNINGS'])
    if problems:
        print('; '.join(problems))
        return 1
    grown = sum(info['grown'].values())
    print(f'Created {args.out}; one page; story ends at {info["story_end"]:.1f}/{info["story_room"]:.0f} points'
          + (f'; rows grew {grown:.1f} points for longer text.' if grown else '.'))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
