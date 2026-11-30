"""Longer labels in the hand-laid diagrams (row NW, at Ren's word): wrapped and given room, never cut.

AI-written (30 November 2026). For intuition_diagrams.py and seam_loop_diagram.py (architecture_map.py's case is in
test_systemic_root_causes.py) and for svg_fit itself: a label several times its present length renders without an
exception, every part of it is in the SVG, the builder's own checks (boxes apart, children inside their containers,
texts inside their boxes, grouped texts apart) still pass, and the picture is taller; a label inside a plot, where room
would stretch a drawn curve, is refused by name rather than drawn wrongly.
"""
from __future__ import annotations

import copy
from pathlib import Path
import sys
import unittest
from unittest import mock
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.research import intuition_diagrams, seam_loop_diagram, svg_fit  # noqa: E402


def height(svg: str) -> float:
    return float(svg.split('height="', 1)[1].split('"', 1)[0])


def build(mod, lang: str, spec: dict):
    """The SVG built from `spec` in place of the module's own, and the builder that rendered it."""
    built = []
    render = mod.SvgBuilder.render

    def keep(self, total_height):
        built.append(self)
        return render(self, total_height)
    with mock.patch.dict(mod.SPEC, {lang: spec}), mock.patch.object(mod.SvgBuilder, 'render', keep):
        svg = mod.build_svg(lang)
    return svg, built[0]


class FitCase(unittest.TestCase):
    def assert_fits(self, mod, lang, spec, labels):
        plain = mod.build_svg(lang)
        svg, builder = build(mod, lang, spec)
        self.assertEqual(builder.validate(int(height(svg))), [])
        texts = ''.join(c[0] for c in builder.text_checks).replace(' ', '')
        for label in labels:
            self.assertIn(label.replace(' ', ''), texts, label[:40])
            if lang == 'en':
                for word in label.split():
                    self.assertIn(escape(word), svg)
        self.assertGreater(height(svg), height(plain))


class IntuitionDiagramTests(FitCase):
    def test_titles_captions_and_footers_several_times_longer_fit(self):
        for lang in ('en', 'zh'):
            spec = copy.deepcopy(intuition_diagrams.SPEC[lang])
            labels = []
            for panel in (spec['p1'], spec['p2'], spec['p3'], spec['p4']):
                for key in ('title', 'caption', 'footer'):
                    panel[key] = ' '.join([panel[key]] * 4)
                    labels.append(panel[key])
            spec['subtitle'] = ' '.join([spec['subtitle']] * 3)
            labels.append(spec['subtitle'])
            self.assert_fits(intuition_diagrams, lang, spec, labels)

    def test_a_label_inside_a_plot_is_refused_by_name(self):
        spec = copy.deepcopy(intuition_diagrams.SPEC['en'])
        spec['p1']['tv_badge'] = ' '.join([spec['p1']['tv_badge']] * 4)
        with self.assertRaises(svg_fit.Unfittable) as caught:
            build(intuition_diagrams, 'en', spec)
        self.assertIn('TV = 0', str(caught.exception))


class SeamLoopDiagramTests(FitCase):
    def test_bridge_cards_bus_and_steps_several_times_longer_fit(self):
        for lang in ('en', 'zh'):
            spec = copy.deepcopy(seam_loop_diagram.SPEC[lang])
            labels = []
            for br in spec['bridges']:
                for key in ('title1', 'thm'):
                    br[key] = ' '.join([br[key]] * 4)
                    labels.append(br[key])
            spec['bus_sub'] = ' '.join([spec['bus_sub']] * 3)
            labels.append(spec['bus_sub'])
            self.assert_fits(seam_loop_diagram, lang, spec, labels)


class WrapTests(unittest.TestCase):
    def width(self, text):
        return 10.0 * len(text)

    def test_wraps_at_spaces_and_keeps_every_word(self):
        lines = svg_fit.wrap('one two three four five', 95, self.width)
        self.assertEqual(lines, ['one two', 'three', 'four five'])  # 'three four' is 100 wide

    def test_chinese_wraps_between_characters(self):
        self.assertEqual(svg_fit.wrap('一二三四五六七', 30, self.width), ['一二三', '四五六', '七'])

    def test_a_word_wider_than_the_room_is_broken_not_dropped(self):
        lines = svg_fit.wrap('a ' + 'x' * 25, 100, self.width)
        self.assertEqual(''.join(lines).replace(' ', ''), 'a' + 'x' * 25)
        self.assertTrue(all(self.width(line) <= 100 for line in lines))


if __name__ == '__main__':
    unittest.main()
