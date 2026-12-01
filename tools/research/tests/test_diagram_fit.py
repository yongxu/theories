"""Longer labels in the hand-laid diagrams (row NW, at Ren's word): wrapped and given room, or keyed with their text in
a band under their plot; never cut, never refused.

AI-written (30 November 2026). For architecture_map.py, intuition_diagrams.py and seam_loop_diagram.py and for svg_fit:
in each language every label, four times its present length, one at a time and all together, renders without an
exception, its whole text is in the picture, and the builder's own checks (boxes apart, children inside their
containers, texts inside their boxes, grouped texts apart) pass; a label inside a plot is keyed and the plot itself
does not move; the panels of a row keep one height. The one-at-a-time loop builds about 490 pictures (a few seconds).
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

from tools.research import architecture_map, intuition_diagrams, live_metrics, seam_loop_diagram, svg_fit  # noqa: E402

DIAGRAMS = (architecture_map, intuition_diagrams, seam_loop_diagram)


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

    def test_a_label_inside_a_plot_is_keyed_and_its_plot_stays_put(self):
        spec = copy.deepcopy(intuition_diagrams.SPEC['en'])
        spec['p1']['tv_badge'] = ' '.join([spec['p1']['tv_badge']] * 4)
        svg, builder = build(intuition_diagrams, 'en', spec)
        self.assertEqual(builder.validate(int(height(svg))), [])
        bodies = [c[0] for c in builder.text_checks]
        self.assertIn(svg_fit.KEYS[0], bodies)  # the key, in the label's place
        self.assertIn((svg_fit.KEYS[0] + ' ' + spec['p1']['tv_badge']).replace(' ', ''), ''.join(bodies).replace(' ', ''))
        plain = intuition_diagrams.build_svg('en')
        drawn = lambda text: [l for l in text.splitlines() if l.startswith(('<polyline', '<path d="M'))][:4]  # noqa: E731
        self.assertEqual(drawn(svg), drawn(plain))  # panel 1's curves and arrows: not stretched, not moved

    def test_the_panels_of_a_row_keep_one_height(self):
        spec = copy.deepcopy(intuition_diagrams.SPEC['en'])
        spec['p1']['caption'] = ' '.join([spec['p1']['caption']] * 4)
        svg, builder = build(intuition_diagrams, 'en', spec)
        panels = dict(builder.peer_groups['panels'])
        self.assertEqual(panels['panel_1'].h, panels['panel_2'].h)
        self.assertGreater(panels['panel_1'].h, 294)
        self.assertEqual(panels['panel_3'].y - panels['panel_1'].y - panels['panel_1'].h, 18)  # the gap between rows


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


def lengthened(mod, lang: str, targets):
    """The SVG and its builder with the text calls in `targets` (indices, or 'all') four times their length."""
    text, render = mod.SvgBuilder.text, mod.SvgBuilder.render
    count, built = [0], []

    def longer(self, x, y, body, **kw):
        k = count[0]
        count[0] += 1
        if targets == 'all' or k in targets:
            body = ' '.join([body] * 4)
        return text(self, x, y, body, **kw)

    def keep(self, total_height):
        built.append(self)
        return render(self, total_height)
    with mock.patch.object(mod.SvgBuilder, 'text', longer), mock.patch.object(mod.SvgBuilder, 'render', keep):
        svg = mod.build_svg(lang)
    return svg, built[0]


def labels(mod, lang: str) -> list[str]:
    seen = []
    text = mod.SvgBuilder.text

    def note(self, x, y, body, **kw):
        seen.append(body)
        return text(self, x, y, body, **kw)
    with mock.patch.object(mod.SvgBuilder, 'text', note):
        mod.build_svg(lang)
    return seen


class EveryLabelTests(unittest.TestCase):
    """Every label of the three diagrams, four times its length: one at a time, and all together."""

    @classmethod
    def setUpClass(cls):
        snap = live_metrics.snapshot(ROOT)  # architecture_map reads the live counts on every build
        cls.patch = mock.patch.object(live_metrics, 'snapshot', lambda root=None: snap)
        cls.patch.start()

    @classmethod
    def tearDownClass(cls):
        cls.patch.stop()

    def assert_whole(self, svg, builder, longs, where):
        self.assertEqual(builder.validate(int(height(svg))), [], where)
        joined = ''.join(c[0] for c in builder.text_checks).replace(' ', '')
        for long in longs:
            self.assertIn(long.replace(' ', ''), joined, where)

    def test_each_label_four_times_longer_one_at_a_time(self):
        for mod in DIAGRAMS:
            for lang in ('en', 'zh'):
                for k, body in enumerate(labels(mod, lang)):
                    where = f'{mod.__name__} {lang} label {k} {body[:30]!r}'
                    svg, builder = lengthened(mod, lang, {k})
                    self.assert_whole(svg, builder, [' '.join([body] * 4)], where)

    def test_every_label_four_times_longer_together(self):
        for mod in DIAGRAMS:
            for lang in ('en', 'zh'):
                svg, builder = lengthened(mod, lang, 'all')
                self.assert_whole(svg, builder, [' '.join([b] * 4) for b in labels(mod, lang)], f'{mod.__name__} {lang}')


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
