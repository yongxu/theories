"""Unit tests for tools/research/frontier_figure1.py and generated Figure 1 SVGs (-B -O safe)."""
from __future__ import annotations

import copy
from pathlib import Path
import re
import subprocess
import sys
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.research import frontier_figure1  # noqa: E402


class FrontierFigure1Tests(unittest.TestCase):
    def test_check_mode_passes(self) -> None:
        self.assertEqual(frontier_figure1.main(['--check']), 0)

    def test_subprocess_check_under_dash_O(self) -> None:
        proc = subprocess.run(
            [sys.executable, '-B', '-O', str(ROOT / 'tools' / 'research' / 'frontier_figure1.py'), '--check'],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        self.assertIn('OK', proc.stdout)

    def test_svgs_exist_match_generator_and_pass_xml_security_checks(self) -> None:
        for lang, path in frontier_figure1.OUT_PATHS.items():
            self.assertTrue(path.is_file(), f'missing {path}')
            raw = path.read_text(encoding='utf-8')
            self.assertEqual(raw, frontier_figure1.build_svg(lang))
            self.assertEqual(frontier_figure1.validate_rendered_svg(raw, lang), [])

            root = ET.fromstring(raw)
            w = root.attrib.get('width')
            h = root.attrib.get('height')
            vb = root.attrib.get('viewBox')
            self.assertEqual(w, str(frontier_figure1.W))
            self.assertTrue(h is not None and int(h) > 0)
            self.assertEqual(vb, f'0 0 {w} {h}')

            lower = raw.lower()
            self.assertNotIn('<script', lower)
            self.assertNotIn('/users/', lower)
            scrubbed = lower.replace('xmlns="http://www.w3.org/2000/svg"', '')
            self.assertNotIn('http://', scrubbed)
            self.assertNotIn('https://', scrubbed)
            self.assertIsNone(re.search(r'style\s*=\s*["\'][^"\']*url\(', lower))

            for elem in root.iter():
                fs = elem.attrib.get('font-size')
                if fs is not None:
                    self.assertGreaterEqual(float(fs), frontier_figure1.MIN_FONT_PX)

    def test_builder_geometry_and_global_text_non_overlap(self) -> None:
        built: list[frontier_figure1.SvgBuilder] = []
        orig_render = frontier_figure1.SvgBuilder.render

        def capture(builder_self: frontier_figure1.SvgBuilder, total_height: int) -> str:
            built.append(builder_self)
            return orig_render(builder_self, total_height)

        with mock.patch.object(frontier_figure1.SvgBuilder, 'render', capture):
            for lang in ('en', 'zh'):
                svg = frontier_figure1.build_svg(lang)
                h = int(ET.fromstring(svg).attrib['height'])
                self.assertEqual(built[-1].validate(h), [])

    def test_svg_fit_handles_longer_card_and_firewall_text(self) -> None:
        for lang in ('en', 'zh'):
            spec = copy.deepcopy(frontier_figure1.SPEC[lang])
            spec['fw1']['line2'] = ' '.join([spec['fw1']['line2']] * 2)
            with mock.patch.dict(frontier_figure1.SPEC, {lang: spec}):
                svg = frontier_figure1.build_svg(lang)
            self.assertEqual(frontier_figure1.validate_rendered_svg(svg, lang), [])

    def test_verified_numbers_and_rule2_misses_present(self) -> None:
        en_svg = frontier_figure1.OUT_PATHS['en'].read_text(encoding='utf-8')
        for token in (
            '1.500',
            '1.732',
            '2.000',
            'ResourceSpectrum',
            'Becoming.Catalytic*',
            '0 axioms []',
            '1/60 vs 43/60',
            '0/60 vs 57/60',
            '2/30 vs 21/30',
            '4/60 (T=300)',
            'p=0.0547',
            'NEVER_CERTIFIED_BY_FINITE_LOGS',
            'ParamIndep.not_entails',
        ):
            self.assertIn(token, en_svg)


if __name__ == '__main__':
    unittest.main()
