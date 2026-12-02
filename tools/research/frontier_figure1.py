#!/usr/bin/env python3
"""Generate reproducible bilingual Figure 1 ('The Viability Triangle') SVGs for Frontier Synthesis.

Outputs:
  - _process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontier-synthesis-2026-12-02/figure-1.svg
  - _process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontier-synthesis-2026-12-02/figure-1.zh.svg

Visual and technical invariants (aligned with tools/research/intuition_diagrams.py):
  - Python standard library only (-B -O safe, zero bare asserts), 100% deterministic output.
  - Editorial palette: paper #fcfcfb, white #ffffff, sand #f5f3ef, sand-alt #f5f5f4,
    ink #1c1917, muted #57534e, faint #a8a29e, border #d6d3d1, crimson #8c2f1e,
    crimson-tint #fdf6f5, sage #2f5d44, sage-tint #f2f7f4.
  - Generic system sans fonts only; zero <script>, zero external URLs,
    zero local machine paths; explicit width, height, and viewBox; min font >= 10.5px.
  - Built-in XML, box-fit, peer-group non-overlap, global text non-overlap, and parent-containment checks.

Usage:
  python3 -B -O tools/research/frontier_figure1.py          # write both SVGs
  python3 -B -O tools/research/frontier_figure1.py --check  # verify files match generator & pass checks
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import math
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import svg_fit  # noqa: E402
from tools.research.svg_fit import Elem  # noqa: E402

OUT_DIR = (
    ROOT
    / '_process'
    / 'research'
    / '2026-10-05-generative-foundation-review'
    / 'root-foundation'
    / 'development'
    / 'frontier-synthesis-2026-12-02'
)
OUT_PATHS = {
    'en': OUT_DIR / 'figure-1.svg',
    'zh': OUT_DIR / 'figure-1.zh.svg',
}

W = 1180
MIN_FONT_PX = 10.5
PAPER = '#fcfcfb'
WHITE = '#ffffff'
SAND = '#f5f3ef'
SAND_ALT = '#f5f5f4'
INK = '#1c1917'
MUTED = '#57534e'
FAINT = '#a8a29e'
BORDER = '#d6d3d1'
CRIMSON = '#8c2f1e'
CRIMSON_TINT = '#fdf6f5'
SAGE = '#2f5d44'
SAGE_TINT = '#f2f7f4'

FONT = {
    'en': 'Helvetica, Arial, sans-serif',
    'zh': "'PingFang SC', 'Hiragino Sans GB', 'Noto Sans CJK SC', 'Microsoft YaHei', sans-serif",
}


def fnum(x: float) -> str:
    return f'{x:.1f}'.rstrip('0').rstrip('.')


def conservative_text_width(body: str, size: float, bold: bool = False) -> float:
    """Conservative glyph-width upper bound (in px) to prevent box overflow across fonts."""
    w = 0.0
    for ch in body:
        if ord(ch) > 0x2E80:
            w += 1.06
        elif ch in "iljI.,;:!|'’·()[]{}/ ":
            w += 0.36
        elif ch in 'mwMW@#%&':
            w += 0.92
        elif ch.isupper() or ch.isdigit():
            w += 0.68
        else:
            w += 0.58
    return w * size * (1.08 if bold else 1.0)


@dataclass
class Box:
    x: float
    y: float
    w: float
    h: float


class SvgBuilder:
    """Deterministic SVG collector with strict font-size, box-fit, and overlap checks."""

    def __init__(self, width: int, lang: str, title: str, desc: str, id_prefix: str = 'fig1') -> None:
        self.width = width
        self.lang = lang
        self.title = title
        self.desc = desc
        self.id_prefix = id_prefix
        self.elements: list[Elem] = []
        self.text_checks: list[list] = []
        self.peer_groups: dict[str, list[tuple[str, Box]]] = {}
        self.parent_checks: list[tuple[str, Box, Box]] = []

    def rect(
        self,
        x: float,
        y: float,
        w: float,
        h: float,
        *,
        rx: float = 6,
        fill: str = WHITE,
        stroke: str = BORDER,
        stroke_width: float = 1.0,
        dash: str = '',
        opacity: float | None = None,
        peer_group: str | None = None,
        box_name: str | None = None,
        parent: Box | None = None,
    ) -> Box:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ''
        op_attr = f' fill-opacity="{fnum(opacity)}"' if opacity is not None else ''
        stroke_attr = f' stroke="{stroke}" stroke-width="{fnum(stroke_width)}"' if stroke != 'none' else ' stroke="none"'
        b = Box(x, y, w, h)
        self.elements.append(Elem('rect', b, lambda b: (
            f'<rect x="{fnum(b.x)}" y="{fnum(b.y)}" width="{fnum(b.w)}" height="{fnum(b.h)}" '
            f'rx="{fnum(rx)}" fill="{fill}"{op_attr}{stroke_attr}{dash_attr}/>')))
        if peer_group is not None:
            self.peer_groups.setdefault(peer_group, []).append((box_name or f'box_{len(self.elements)}', b))
        if parent is not None:
            self.parent_checks.append((box_name or f'box_{len(self.elements)}', b, parent))
        return b

    def line(
        self,
        x1: float,
        y1: float,
        x2: float,
        y2: float,
        *,
        stroke: str = MUTED,
        stroke_width: float = 1.4,
        dash: str = '',
        marker_end: str = '',
    ) -> None:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ''
        end_attr = f' marker-end="url(#{marker_end})"' if marker_end else ''
        self.elements.append(Elem('line', {'x1': x1, 'y1': y1, 'x2': x2, 'y2': y2}, lambda g: (
            f'<line x1="{fnum(g["x1"])}" y1="{fnum(g["y1"])}" x2="{fnum(g["x2"])}" y2="{fnum(g["y2"])}" '
            f'stroke="{stroke}" stroke-width="{fnum(stroke_width)}"{dash_attr}{end_attr}/>')))

    def polyline(
        self,
        points: list[tuple[float, float]],
        *,
        stroke: str = INK,
        stroke_width: float = 2.0,
        fill: str = 'none',
        dash: str = '',
        marker_end: str = '',
        linejoin: str = 'round',
        linecap: str = 'round',
    ) -> None:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ''
        end_attr = f' marker-end="url(#{marker_end})"' if marker_end else ''
        self.elements.append(Elem('polyline', {'points': list(points)}, lambda g: (
            f'<polyline points="{" ".join(f"{fnum(px)},{fnum(py)}" for px, py in g["points"])}" fill="{fill}" stroke="{stroke}" '
            f'stroke-width="{fnum(stroke_width)}" stroke-linejoin="{linejoin}" '
            f'stroke-linecap="{linecap}"{dash_attr}{end_attr}/>')))

    def path(
        self,
        d: str,
        *,
        stroke: str = INK,
        stroke_width: float = 2.0,
        fill: str = 'none',
        opacity: float | None = None,
        dash: str = '',
        marker_end: str = '',
        linecap: str = 'round',
    ) -> None:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ''
        op_attr = f' fill-opacity="{fnum(opacity)}"' if opacity is not None else ''
        end_attr = f' marker-end="url(#{marker_end})"' if marker_end else ''
        stroke_attr = f' stroke="{stroke}" stroke-width="{fnum(stroke_width)}"' if stroke != 'none' else ' stroke="none"'
        self.elements.append(Elem('path', {'d': d}, lambda g: (
            f'<path d="{g["d"]}" fill="{fill}"{op_attr}{stroke_attr} stroke-linecap="{linecap}"{dash_attr}{end_attr}/>')))

    def circle(
        self,
        cx: float,
        cy: float,
        r: float,
        *,
        fill: str = WHITE,
        stroke: str = INK,
        stroke_width: float = 1.6,
    ) -> None:
        stroke_attr = f' stroke="{stroke}" stroke-width="{fnum(stroke_width)}"' if stroke != 'none' else ' stroke="none"'
        self.elements.append(Elem('circle', {'cx': cx, 'cy': cy, 'r': r}, lambda g: (
            f'<circle cx="{fnum(g["cx"])}" cy="{fnum(g["cy"])}" r="{fnum(g["r"])}" fill="{fill}"{stroke_attr}/>')))

    def text(
        self,
        x: float,
        y: float,
        body: str,
        *,
        size: float = 12.0,
        bold: bool = False,
        anchor: str = 'start',
        fill: str = INK,
        box: Box | None = None,
        pad_x: float = 8.0,
        text_group: str | None = None,
    ) -> None:
        weight_attr = ' font-weight="bold"' if bold else ''
        check = [body, x, y, anchor, size, bold, box, pad_x, text_group]
        self.elements.append(Elem('text', check, lambda c: (
            f'<text x="{fnum(c[1])}" y="{fnum(c[2])}" font-size="{fnum(size)}"{weight_attr} '
            f'text-anchor="{anchor}" fill="{fill}">{escape(c[0])}</text>')))
        self.text_checks.append(check)

    def validate(self, total_height: int) -> list[str]:
        errors: list[str] = []
        text_groups: dict[str, list[tuple[str, Box]]] = {}
        all_texts: list[tuple[str, Box]] = []
        for body, x, y, anchor, size, bold, box, pad_x, tgroup in self.text_checks:
            if size < MIN_FONT_PX - 1e-6:
                errors.append(f'[{self.lang}] font-size {size} < {MIN_FONT_PX}: {body!r}')
            tw = conservative_text_width(body, size, bold)
            if anchor == 'start':
                left, right = x, x + tw
            elif anchor == 'middle':
                left, right = x - tw / 2, x + tw / 2
            else:
                left, right = x - tw, x
            tbox = Box(left, y - size * 0.85, tw, size * 1.05)
            all_texts.append((body, tbox))
            if tgroup is not None:
                text_groups.setdefault(tgroup, []).append((body, tbox))
            if box is not None:
                if left < box.x + pad_x - 0.5 or right > box.x + box.w - pad_x + 0.5:
                    errors.append(
                        f'[{self.lang}] text overflows box X: {body!r} '
                        f'[{left:.1f}..{right:.1f}] vs box [{box.x + pad_x:.1f}..{box.x + box.w - pad_x:.1f}]'
                    )
                if y - size * 0.85 < box.y + 1.0 or y + size * 0.2 > box.y + box.h - 1.0:
                    errors.append(
                        f'[{self.lang}] text overflows box Y: {body!r} '
                        f'baseline {y:.1f} vs box [{box.y:.1f}..{box.y + box.h:.1f}]'
                    )
            else:
                if left < 12 or right > self.width - 12:
                    errors.append(
                        f'[{self.lang}] text overflows canvas X: {body!r} [{left:.1f}..{right:.1f}]'
                    )
                if y < 12 or y > total_height - 8:
                    errors.append(
                        f'[{self.lang}] text overflows canvas Y: {body!r} y={y:.1f}'
                    )
        for group_name, items in self.peer_groups.items():
            for i, (n1, b1) in enumerate(items):
                for n2, b2 in items[i + 1:]:
                    if not (
                        b1.x + b1.w <= b2.x + 0.5
                        or b2.x + b2.w <= b1.x + 0.5
                        or b1.y + b1.h <= b2.y + 0.5
                        or b2.y + b2.h <= b1.y + 0.5
                    ):
                        errors.append(f'[{self.lang}] {group_name} boxes overlap: {n1} and {n2}')
        for group_name, items in text_groups.items():
            for i, (t1, b1) in enumerate(items):
                for t2, b2 in items[i + 1:]:
                    if not (
                        b1.x + b1.w <= b2.x + 0.5
                        or b2.x + b2.w <= b1.x + 0.5
                        or b1.y + b1.h <= b2.y + 0.5
                        or b2.y + b2.h <= b1.y + 0.5
                    ):
                        errors.append(f'[{self.lang}] {group_name} texts overlap: {t1!r} and {t2!r}')
        # Global text non-overlap check across the entire figure
        for i, (t1, b1) in enumerate(all_texts):
            for t2, b2 in all_texts[i + 1:]:
                if not (
                    b1.x + b1.w <= b2.x + 0.5
                    or b2.x + b2.w <= b1.x + 0.5
                    or b1.y + b1.h <= b2.y + 0.5
                    or b2.y + b2.h <= b1.y + 0.5
                ):
                    errors.append(f'[{self.lang}] global texts overlap: {t1!r} and {t2!r}')
        for cname, child, parent in self.parent_checks:
            if (
                child.x < parent.x + 1.5
                or child.y < parent.y + 1.5
                or child.x + child.w > parent.x + parent.w - 1.5
                or child.y + child.h > parent.y + parent.h - 1.5
            ):
                errors.append(f'[{self.lang}] child box {cname} escapes parent container')
        return errors

    def render(self, total_height: int) -> str:
        total_height = svg_fit.fit(self, total_height, conservative_text_width)
        errors = self.validate(total_height)
        if errors:
            raise ValueError('\n'.join(errors))
        tid = f'{self.id_prefix}-title'
        did = f'{self.id_prefix}-desc'
        header = [
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.width} {total_height}" '
            f'width="{self.width}" height="{total_height}" role="img" '
            f'aria-labelledby="{tid} {did}" font-family="{escape(FONT[self.lang])}">',
            f'<title id="{tid}">{escape(self.title)}</title>',
            f'<desc id="{did}">{escape(self.desc)}</desc>',
            '<defs>',
            f'<marker id="arrow-ink" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto">'
            f'<path d="M0,1 L9,5 L0,9 z" fill="{INK}"/></marker>',
            f'<marker id="arrow-muted" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto">'
            f'<path d="M0,1 L9,5 L0,9 z" fill="{MUTED}"/></marker>',
            f'<marker id="arrow-crimson" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto">'
            f'<path d="M0,1 L9,5 L0,9 z" fill="{CRIMSON}"/></marker>',
            f'<marker id="arrow-sage" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto">'
            f'<path d="M0,1 L9,5 L0,9 z" fill="{SAGE}"/></marker>',
            '</defs>',
            f'<rect x="0.5" y="0.5" width="{self.width - 1}" height="{total_height - 1}" rx="10" fill="{PAPER}" stroke="{BORDER}"/>',
        ]
        return '\n'.join(header + [e.render() for e in self.elements] + ['</svg>']) + '\n'


SPEC = {
    'en': {
        'title': 'Figure 1 — The Viability Triangle: Local Checks Pass, Global Composition Separates',
        'subtitle': 'Equilateral 3-party test (P/2 = 1.5 < √3 < 2) unifying Stratum 1 geometry (FS1), 0-axiom catalytic core (FS2), and held-out oversight (FS3)',
        'desc': (
            'Bilingual Figure 1 for Mapping Wisdom / Theory of Becoming Frontier Synthesis: '
            'On a unit equilateral triangle A-B-C around shared reserve R, local and pairwise checks pass and interior z in conv(A,B,C) adds zero marginal width, '
            'while global shared draw separates coded cycles (P/2 = 3/2 = 1.50) from Steiner hub (sqrt(3) ~ 1.732) and uncoded tree (2.00). '
            'Right cards summarize FS1 ResourceSpectrum (124 theorems), FS2 Becoming Catalytic Core (58 theorems, 0 axioms), and FS3 held-out oversight (6/8 pass, 2 honest Rule 2 misses). '
            'Bottom bar enforces Firewall 1 (NEVER_CERTIFIED_BY_FINITE_LOGS) and Firewall 2 (ParamIndep.not_entails).'
        ),
        'tri': {
            'title': '10-Second Visual Test: Unit Triangle A–B–C (P = 3)',
            'sub': 'Every vertex & pairwise edge reads green; global coupling opens a strict gap',
            'node_a': 'A ✓',
            'node_b': 'B ✓',
            'node_c': 'C ✓',
            'hub_tag': 'S / R',
            'coded_lbl': 'Coded cycle (P/2)',
            'coded_val': 'sharedDraw ≤ 1.500',
            'steiner_lbl': 'Steiner hub S',
            'steiner_val': '3 spokes = √3 ≈ 1.732',
            'interior_lbl': 'z ∈ conv(A,B,C)',
            'interior_val': 'Δwidth = 0 (free)',
            'tree_lbl': '2-edge tree: 2.000',
            'local_note': 'All 1-step & pairwise checks pass (TV = 0 / storage sublevels green)',
            'ruler_title': 'Global Composition Thresholds (Floor = f)',
            'band_ok': 'Viable [f+1.5, f+√3)',
            'band_fail': 'Breaches Floor (≥ f+√3)',
            't_coded_1': 'Coded 1.50',
            't_coded_2': 'P/2 = 3/2',
            't_steiner_1': 'Steiner √3',
            't_steiner_2': '≈ 1.732',
            't_tree_1': 'Tree 2.00',
            't_tree_2': 'uncoded',
            'takeaway': 'Coded cycle saves √3 − 3/2 ≈ 0.232; viable where Steiner collapses.',
        },
        'cards': [
            {
                'id': 'fs1',
                'title': 'FS1 · Compositional Geometry (ResourceSpectrum)',
                'badge': '124 thms · 3 std axioms',
                'badge_tone': 'sage',
                'lines': [
                    ('sage', 'Asymptotics:', 'strassen_fritz_strict_comparison (4-stage) -> toMulOrderedScale'),
                    ('sage', 'Coupling:', 'Λ_θ (Donsker–Varadhan) + γ₁γ₂ ≤ 1 (Willems) -> 3/2 < √3 < 2'),
                    ('ink', 'Interior:', 'projWidth_insert_convexComb_eq: z ∈ conv(A,B,C) has 0 marginal cost'),
                ],
                'footer': 'commit 806a5e9b · [propext, Classical.choice, Quot.sound] · 0 MARKET_WORDS',
            },
            {
                'id': 'fs2',
                'title': 'FS2 · Catalytic Core (Becoming.Catalytic*)',
                'badge': '58 thms · 0 axioms []',
                'badge_tone': 'sage',
                'lines': [
                    ('crimson', 'Diagonal wall:', 'r < δ (1-stage), 2r < δ (packing) & no_catalytic_self_sim'),
                    ('crimson', '1-step fails:', 'catalytic_stride_two_strict_separation (all storage & LaxSim fail)'),
                    ('sage', 'Block Gfp:', 'catalytic_block_gfp_viability & handoff network certify Modal.Gfp'),
                ],
                'footer': 'commit a716df28 · 77 decls Init-only ([]) · 0 MARKET_WORDS',
            },
            {
                'id': 'fs3',
                'title': 'FS3 · Held-Out Oversight & Rule 2 Walls',
                'badge': '6/8 PASS · 2 FAIL',
                'badge_tone': 'crimson',
                'lines': [
                    ('sage', 'Held-out wins:', 'C₉ 1/60 vs 43/60 · Hull 0/60 vs 57/60 · SQLite WAL 2/30 vs 21/30'),
                    ('crimson', 'Adversarial W1–W3:', 'lag 2->6 (44/60) · nonconvex (60/60) · Byzantine (60/60 -> 1/60)'),
                    ('crimson', 'Retained FAIL:', 'H0 4/60 (T=300) & 2/30 (WAL) > 0.05; H1b 4/60 vs 10/60 (p=0.0547)'),
                ],
                'footer': 'freeze 52f31cfd (SHA e8a1b2b9…) -> results 18db2ce3 · 9/9 -O tests',
            },
        ],
        'fw1': {
            'title': 'Firewall 1 — Rule 2: NEVER_CERTIFIED_BY_FINITE_LOGS',
            'line1': 'daoli.py audit-trajectory: ONLINE_REFUTED pre-collapse (step 37 Track A, step 54 Track C).',
            'line2': 'Sound finite monitors refute observed violations; passing prefixes never certify ∞.',
        },
        'fw2': {
            'title': 'Firewall 2 — Evaluative Independence (ParamIndep.not_entails)',
            'line1': 'ParamIndep law + witness + counter-parameter -> ¬ ∀ d v, law d v → Target d v.',
            'line2': 'Stratum 3 (生生) stays open beside dynamics with zero lean_anchors.',
        },
        'footer': 'Generated deterministically by tools/research/frontier_figure1.py (Python stdlib only, zero scripts, zero external URLs). Rule 2 correspondence remains fallible.',
    },
    'zh': {
        'title': '图 1 — 存续三角形：局部全绿，全局组合分生死',
        'subtitle': '单位正三角形（P/2 = 1.5 < √3 < 2）贯通第 1 层组合几何（FS1）、零公理催化核心（FS2）与预注册实证检验（FS3）',
        'desc': (
            '道理 / 生灭变化之论前沿综合双语图 1：在围绕共享储备 R 的单位正三角形 A-B-C 中，'
            '各顶点与成对检验全绿，凸包内点 z 带来零边际宽度，但全局共享提取将编码环路（P/2 = 1.50）、'
            'Steiner 枢纽（√3 ≈ 1.732）与无编码树（2.00）严格分开。右侧三卡汇总 FS1、FS2、FS3 已验证成果与保留失败，底部锁定双防火墙。'
        ),
        'tri': {
            'title': '10 秒直观检验：单位正三角形 A–B–C（周长 P = 3）',
            'sub': '顶点与单步检查皆绿；全局耦合拉开严格存续窗口',
            'node_a': 'A ✓',
            'node_b': 'B ✓',
            'node_c': 'C ✓',
            'hub_tag': 'S / R',
            'coded_lbl': '编码环路 (P/2)',
            'coded_val': 'sharedDraw ≤ 1.500',
            'steiner_lbl': 'Steiner 枢纽 S',
            'steiner_val': '三辐总长 √3 ≈ 1.732',
            'interior_lbl': '内点 z ∈ conv(A,B,C)',
            'interior_val': 'Δ宽度 = 0（免费观测）',
            'tree_lbl': '双边树：2.000',
            'local_note': '所有单步与成对局部检验全绿（TV = 0 / 存储下水平集不变）',
            'ruler_title': '全局组合阈值标尺（底线 = f）',
            'band_ok': '存续区间 [f+1.5, f+√3)',
            'band_fail': '跌破底线 (≥ f+√3)',
            't_coded_1': '编码 1.50',
            't_coded_2': 'P/2 = 3/2',
            't_steiner_1': 'Steiner √3',
            't_steiner_2': '≈ 1.732',
            't_tree_1': '双边树 2.00',
            't_tree_2': '无编码',
            'takeaway': '编码环路较 Steiner 省下 √3 − 3/2 ≈ 0.232，在后者崩塌区间仍可存续。',
        },
        'cards': [
            {
                'id': 'fs1',
                'title': 'FS1 · 组合几何（ResourceSpectrum）',
                'badge': '124 定理 · 3 标准公理',
                'badge_tone': 'sage',
                'lines': [
                    ('sage', '渐近谱：', 'strassen_fritz_strict_comparison (4阶) -> toMulOrderedScale'),
                    ('sage', '耦合界：', 'Λ_θ (Donsker–Varadhan) + γ₁γ₂ ≤ 1 (Willems) -> 3/2 < √3 < 2'),
                    ('ink', '免费内点：', 'projWidth_insert_convexComb_eq：conv(A,B,C) 内点零边际开销'),
                ],
                'footer': '提交 806a5e9b · [propext, Classical.choice, Quot.sound] · 零禁用词',
            },
            {
                'id': 'fs2',
                'title': 'FS2 · 催化核心（Becoming.Catalytic*）',
                'badge': '58 定理 · 0 公理 []',
                'badge_tone': 'sage',
                'lines': [
                    ('crimson', '对角壁垒：', 'r < δ（单步）、2r < δ（装填壁垒）与 no_catalytic_self_sim'),
                    ('crimson', '单步失效：', 'catalytic_stride_two_strict_separation（仅看储备与 LaxSim 全败）'),
                    ('sage', '区块证存：', 'catalytic_block_gfp_viability 与交接网络认证 Modal.Gfp'),
                ],
                'footer': '提交 a716df28 · 77 条声明纯 Init ([]) · 零禁用词',
            },
            {
                'id': 'fs3',
                'title': 'FS3 · 留出实证基准与规则 2 壁垒',
                'badge': '6/8 通过 · 2 项未达标',
                'badge_tone': 'crimson',
                'lines': [
                    ('sage', '留出胜出：', 'C₉ 1/60 vs 43/60 · Hull 0/60 vs 57/60 · SQLite WAL 2/30 vs 21/30'),
                    ('crimson', '对抗壁垒：', 'W1 滞后 (44/60) · W2 非凸 (60/60) · W3 拜占庭 (60/60 -> 1/60)'),
                    ('crimson', '保留未达：', 'H0 4/60 (T=300) 与 2/30 (WAL) > 0.05；H1b 4/60 vs 10/60 (p=0.0547)'),
                ],
                'footer': '冻结 52f31cfd (SHA e8a1b2b9…) -> 结果 18db2ce3 · 9/9 -O 单测通过',
            },
        ],
        'fw1': {
            'title': '防火墙 1 — 规则 2：NEVER_CERTIFIED_BY_FINITE_LOGS',
            'line1': 'daoli.py audit-trajectory：崩塌前 ONLINE_REFUTED（轨道 A 第 37 步，轨道 C 第 54 步）。',
            'line2': '可靠有限监视器只反驳已观测违例；有限全绿前缀永不证明无穷安全。',
        },
        'fw2': {
            'title': '防火墙 2 — 评价独立性（ParamIndep.not_entails）',
            'line1': 'ParamIndep 定理 + 见证 + 反例参数 -> ¬ ∀ d v, law d v → Target d v。',
            'line2': '第 3 层（生生）公开并置于动力学之旁，禁止声明任何 lean_anchors。',
        },
        'footer': '由 tools/research/frontier_figure1.py 确定性生成（纯 Python 标准库、零脚本、零外部链接）。规则 2 经验对应仍可被反例推翻。',
    },
}


def draw_triangle_panel(svg: SvgBuilder, panel: Box, spec: dict, lang: str) -> None:
    t = spec['tri']
    svg.text(panel.x + 14, panel.y + 24, t['title'], size=13.8, bold=True, fill=INK, box=panel, pad_x=14, text_group='tri_hdr')
    svg.text(panel.x + 14, panel.y + 42, t['sub'], size=10.8, fill=MUTED, box=panel, pad_x=14, text_group='tri_hdr')

    plot = svg.rect(
        panel.x + 12,
        panel.y + 52,
        panel.w - 24,
        398,
        rx=6,
        fill=PAPER,
        stroke=BORDER,
        stroke_width=0.9,
        parent=panel,
        box_name='tri_plot_box',
    )

    # Triangle geometry centered inside plot
    cx = plot.x + plot.w / 2.0  # 278.0
    ax, ay = cx, plot.y + 38.0  # (278, 164)
    side = 188.0
    tri_h = side * math.sqrt(3.0) / 2.0  # ~162.8
    bx, by = cx - side / 2.0, ay + tri_h  # (184, 326.8)
    cx_pt, cy_pt = cx + side / 2.0, by  # (372, 326.8)
    # Fermat-Torricelli / Steiner hub S = centroid
    sx, sy = cx, ay + (2.0 / 3.0) * tri_h  # (278, 272.5)
    # Interior observer z in open right wedge A-S-C
    zx, zy = cx + 32.0, sy - 20.0  # (310, 252.5)

    # Shaded convex hull conv(A,B,C)
    svg.path(
        f'M {fnum(ax)},{fnum(ay)} L {fnum(bx)},{fnum(by)} L {fnum(cx_pt)},{fnum(cy_pt)} Z',
        stroke=SAGE,
        stroke_width=2.4,
        fill=SAGE_TINT,
        opacity=0.85,
    )

    # Steiner 3-spoke tree from S (dashed crimson)
    for vx, vy in ((ax, ay), (bx, by), (cx_pt, cy_pt)):
        svg.line(sx, sy, vx, vy, stroke=CRIMSON, stroke_width=2.0, dash='5,4')

    # Nodes A, B, C, S, z
    for vx, vy in ((ax, ay), (bx, by), (cx_pt, cy_pt)):
        svg.circle(vx, vy, 7.0, fill=SAGE_TINT, stroke=SAGE, stroke_width=2.0)
    svg.circle(sx, sy, 6.5, fill=CRIMSON_TINT, stroke=CRIMSON, stroke_width=2.0)
    svg.circle(zx, zy, 5.0, fill=WHITE, stroke=SAGE, stroke_width=2.0)

    # Node labels (outside triangle edges, zero overlap)
    svg.text(ax, ay - 14, t['node_a'], size=11.8, bold=True, anchor='middle', fill=SAGE, box=plot, pad_x=6, text_group='tri_plot')
    svg.text(bx - 12, by + 5, t['node_b'], size=11.8, bold=True, anchor='end', fill=SAGE, box=plot, pad_x=6, text_group='tri_plot')
    svg.text(cx_pt + 12, cy_pt + 5, t['node_c'], size=11.8, bold=True, anchor='start', fill=SAGE, box=plot, pad_x=6, text_group='tri_plot')
    svg.text(sx, sy + 20, t['hub_tag'], size=10.6, bold=True, anchor='middle', fill=CRIMSON, box=plot, pad_x=6, text_group='tri_plot')

    # Left callout 1: Coded cycle P/2 = 1.500 pointing to edge A-B
    svg.line(plot.x + 150, ay + 54, (ax + bx) / 2.0 - 4, (ay + by) / 2.0, stroke=SAGE, stroke_width=1.4, marker_end='arrow-sage')
    svg.text(plot.x + 144, ay + 48, t['coded_lbl'], size=11.2, bold=True, anchor='end', fill=SAGE, box=plot, pad_x=8, text_group='tri_plot')
    svg.text(plot.x + 144, ay + 64, t['coded_val'], size=10.6, anchor='end', fill=MUTED, box=plot, pad_x=8, text_group='tri_plot')

    # Left callout 2: Steiner hub S pointing to spoke S-B
    svg.line(plot.x + 150, sy + 4, (sx + bx) / 2.0 - 4, (sy + by) / 2.0, stroke=CRIMSON, stroke_width=1.4, marker_end='arrow-crimson')
    svg.text(plot.x + 144, sy, t['steiner_lbl'], size=11.2, bold=True, anchor='end', fill=CRIMSON, box=plot, pad_x=8, text_group='tri_plot')
    svg.text(plot.x + 144, sy + 16, t['steiner_val'], size=10.6, anchor='end', fill=MUTED, box=plot, pad_x=8, text_group='tri_plot')

    # Right callout 1: Interior observer z pointing from z out to right margin
    svg.line(zx + 7, zy, plot.x + 340, zy, stroke=SAGE, stroke_width=1.4, marker_end='arrow-sage')
    svg.text(plot.x + 346, zy - 3, t['interior_lbl'], size=11.2, bold=True, anchor='start', fill=SAGE, box=plot, pad_x=8, text_group='tri_plot')
    svg.text(plot.x + 346, zy + 13, t['interior_val'], size=10.6, anchor='start', fill=MUTED, box=plot, pad_x=8, text_group='tri_plot')

    # Right callout 2: 2-edge tree reference
    svg.text(plot.x + 346, sy + 20, t['tree_lbl'], size=10.8, bold=True, anchor='start', fill=MUTED, box=plot, pad_x=8, text_group='tri_plot')

    # Base summary line below B-C
    svg.text(cx, by + 26, t['local_note'], size=10.6, anchor='middle', fill=SAGE, box=plot, pad_x=10, text_group='tri_plot')

    # Divider inside plot above threshold ruler
    div_y = plot.y + 242
    svg.line(plot.x + 12, div_y, plot.x + plot.w - 12, div_y, stroke=BORDER, stroke_width=0.9)

    # 1D Threshold Ruler inside lower half of plot
    svg.text(plot.x + 14, div_y + 22, t['ruler_title'], size=11.5, bold=True, fill=INK, box=plot, pad_x=14, text_group='tri_ruler')

    def rx(val: float) -> float:
        return plot.x + 56.0 + (val - 1.35) * 465.0

    x_min = rx(1.35)
    x_coded = rx(1.50)
    x_steiner = rx(math.sqrt(3.0))
    x_tree = rx(2.00)
    x_max = rx(2.15)
    band_y = div_y + 52.0
    band_h = 34.0

    # Shaded Viable Band [1.50, sqrt(3)) and Breach Zone [sqrt(3), 2.15]
    svg.rect(x_coded, band_y, x_steiner - x_coded, band_h, rx=2, fill=SAGE_TINT, stroke=SAGE, stroke_width=1.2)
    svg.rect(x_steiner, band_y, x_max - x_steiner, band_h, rx=2, fill=CRIMSON_TINT, stroke=CRIMSON, stroke_width=1.1, dash='4,3')

    # Band headers above band
    svg.text((x_coded + x_steiner) / 2.0, band_y - 8, t['band_ok'], size=10.6, bold=True, anchor='middle', fill=SAGE, box=plot, pad_x=4, text_group='tri_ruler')
    svg.text((x_steiner + x_max) / 2.0, band_y - 8, t['band_fail'], size=10.6, bold=True, anchor='middle', fill=CRIMSON, box=plot, pad_x=4, text_group='tri_ruler')

    # Axis spine & tick marks
    axis_y = band_y + band_h / 2.0
    svg.line(x_min, axis_y, x_max + 8, axis_y, stroke=INK, stroke_width=1.5, marker_end='arrow-ink')

    ticks = [
        (x_coded, SAGE, t['t_coded_1'], t['t_coded_2']),
        (x_steiner, CRIMSON, t['t_steiner_1'], t['t_steiner_2']),
        (x_tree, MUTED, t['t_tree_1'], t['t_tree_2']),
    ]
    for tx, col, lbl1, lbl2 in ticks:
        svg.line(tx, band_y - 3, tx, band_y + band_h + 7, stroke=col, stroke_width=2.2)
        svg.circle(tx, axis_y, 4.2, fill=WHITE, stroke=col, stroke_width=2.0)
        svg.text(tx, band_y + band_h + 23, lbl1, size=10.8, bold=True, anchor='middle', fill=col, box=plot, pad_x=4, text_group='tri_ruler')
        svg.text(tx, band_y + band_h + 38, lbl2, size=10.5, anchor='middle', fill=MUTED, box=plot, pad_x=4, text_group='tri_ruler')

    # Panel takeaway footer
    svg.text(panel.x + 14, panel.y + panel.h - 16, t['takeaway'], size=11.0, bold=True, fill=INK, box=panel, pad_x=14, text_group='tri_foot')


def draw_pillar_card(svg: SvgBuilder, card: Box, cspec: dict, lang: str) -> None:
    badge_text = cspec['badge']
    tone = cspec['badge_tone']
    b_fill = SAGE_TINT if tone == 'sage' else CRIMSON_TINT
    b_stroke = SAGE if tone == 'sage' else CRIMSON
    pill_w = max(142.0, conservative_text_width(badge_text, 10.6, bold=True) + 22.0)
    pill_x = card.x + card.w - 14.0 - pill_w
    pill = svg.rect(
        pill_x,
        card.y + 10,
        pill_w,
        22,
        rx=11,
        fill=b_fill,
        stroke=b_stroke,
        stroke_width=1.0,
        parent=card,
        box_name=f"{cspec['id']}_pill",
    )
    svg.text(pill.x + pill.w / 2.0, pill.y + 15, badge_text, size=10.6, bold=True, anchor='middle', fill=b_stroke, box=pill, pad_x=6, text_group=f"{cspec['id']}_hdr")
    svg.text(card.x + 14, card.y + 25, cspec['title'], size=13.2, bold=True, fill=INK, box=card, pad_x=14, text_group=f"{cspec['id']}_hdr")

    y0 = card.y + 52
    for idx, (row_tone, prefix, body) in enumerate(cspec['lines']):
        ry = y0 + idx * 23
        col = SAGE if row_tone == 'sage' else CRIMSON if row_tone == 'crimson' else INK
        svg.circle(card.x + 20, ry - 4, 3.0, fill=col, stroke='none')
        px = card.x + 30
        svg.text(px, ry, prefix, size=11.1, bold=True, fill=col, box=card, pad_x=12, text_group=f"{cspec['id']}_row_{idx}")
        pw = conservative_text_width(prefix, 11.1, bold=True)
        gap = 5.0 if lang == 'en' else 2.0
        svg.text(px + pw + gap, ry, body, size=11.1, fill=INK, box=card, pad_x=12, text_group=f"{cspec['id']}_row_{idx}")

    div_y = card.y + card.h - 32
    svg.line(card.x + 14, div_y, card.x + card.w - 14, div_y, stroke=BORDER, stroke_width=0.7)
    svg.text(card.x + 14, card.y + card.h - 13, cspec['footer'], size=10.5, fill=MUTED, box=card, pad_x=14, text_group=f"{cspec['id']}_foot")


def build_svg(lang: str) -> str:
    s = SPEC[lang]
    svg = SvgBuilder(W, lang, s['title'], s['desc'], id_prefix='frontier_fig1')
    mx = 24.0

    # Header
    svg.text(mx, 34, s['title'], size=19.8, bold=True, fill=INK)
    svg.text(mx, 56, s['subtitle'], size=11.4, fill=MUTED)

    # Main 2-column region
    main_y = 74.0
    main_h = 492.0
    left_w = 508.0
    col_gap = 16.0
    right_x = mx + left_w + col_gap
    right_w = W - mx - right_x

    left_panel = svg.rect(mx, main_y, left_w, main_h, rx=8, fill=WHITE, stroke=BORDER, peer_group='main_cols', box_name='left_triangle')
    draw_triangle_panel(svg, left_panel, s, lang)

    card_gap = 15.0
    card_h = (main_h - 2.0 * card_gap) / 3.0  # 154.0
    for i, cspec in enumerate(s['cards']):
        cy = main_y + i * (card_h + card_gap)
        card = svg.rect(right_x, cy, right_w, card_h, rx=8, fill=WHITE, stroke=BORDER, peer_group='right_cards', box_name=cspec['id'])
        draw_pillar_card(svg, card, cspec, lang)

    # Bottom Firewall Bar
    fw_y = main_y + main_h + 16.0
    fw_h = 84.0
    fw_w = (W - 2 * mx - col_gap) / 2.0

    fw1 = svg.rect(mx, fw_y, fw_w, fw_h, rx=8, fill=CRIMSON_TINT, stroke=CRIMSON, stroke_width=1.1, peer_group='firewalls', box_name='fw1')
    svg.text(fw1.x + 14, fw1.y + 23, s['fw1']['title'], size=12.0, bold=True, fill=CRIMSON, box=fw1, pad_x=14, text_group='fw1_txt')
    svg.text(fw1.x + 14, fw1.y + 45, s['fw1']['line1'], size=10.8, fill=INK, box=fw1, pad_x=14, text_group='fw1_txt')
    svg.text(fw1.x + 14, fw1.y + 66, s['fw1']['line2'], size=10.8, fill=MUTED, box=fw1, pad_x=14, text_group='fw1_txt')

    fw2 = svg.rect(mx + fw_w + col_gap, fw_y, fw_w, fw_h, rx=8, fill=SAND, stroke=BORDER, stroke_width=1.1, peer_group='firewalls', box_name='fw2')
    svg.text(fw2.x + 14, fw2.y + 23, s['fw2']['title'], size=12.0, bold=True, fill=INK, box=fw2, pad_x=14, text_group='fw2_txt')
    svg.text(fw2.x + 14, fw2.y + 45, s['fw2']['line1'], size=10.8, fill=INK, box=fw2, pad_x=14, text_group='fw2_txt')
    svg.text(fw2.x + 14, fw2.y + 66, s['fw2']['line2'], size=10.8, fill=MUTED, box=fw2, pad_x=14, text_group='fw2_txt')

    # Footer
    footer_y = fw_y + fw_h + 24.0
    svg.text(mx, footer_y, s['footer'], size=10.5, fill=MUTED)
    total_height = int(footer_y + 16.0)
    return svg.render(total_height)


def validate_rendered_svg(svg_text: str, lang: str) -> list[str]:
    """Validate XML structure, viewBox/dimensions, min font-size, and zero forbidden content."""
    errors: list[str] = []
    lower = svg_text.lower()
    if '<script' in lower:
        errors.append(f'[{lang}] forbidden <script> tag found')
    scrubbed = lower.replace('xmlns="http://www.w3.org/2000/svg"', '').replace('xmlns:xlink="http://www.w3.org/1999/xlink"', '')
    if 'http://' in scrubbed or 'https://' in scrubbed:
        errors.append(f'[{lang}] forbidden external URL found')
    if '/users/' in lower:
        errors.append(f'[{lang}] forbidden local /Users/ path found')
    try:
        root = ET.fromstring(svg_text)
    except ET.ParseError as exc:
        return errors + [f'[{lang}] invalid XML: {exc}']
    w_attr = root.attrib.get('width', '')
    h_attr = root.attrib.get('height', '')
    vb_attr = root.attrib.get('viewBox', '')
    expected_vb = f'0 0 {w_attr} {h_attr}'
    if not w_attr or not h_attr or vb_attr != expected_vb:
        errors.append(f'[{lang}] viewBox {vb_attr!r} != {expected_vb!r}')
    for elem in root.iter():
        fs = elem.attrib.get('font-size')
        if fs is not None:
            try:
                if float(fs) < MIN_FONT_PX - 1e-6:
                    errors.append(f'[{lang}] font-size {fs} < {MIN_FONT_PX}')
            except ValueError:
                errors.append(f'[{lang}] non-numeric font-size {fs!r}')
        for attr in ('href', '{http://www.w3.org/1999/xlink}href'):
            val = elem.attrib.get(attr, '')
            if val and not val.startswith('#'):
                errors.append(f'[{lang}] non-local href {val!r}')
    if re.search(r'style\s*=\s*["\'][^"\']*url\(', lower):
        errors.append(f'[{lang}] forbidden CSS url() in style')
    return errors


def check_or_write(check_only: bool) -> int:
    errors: list[str] = []
    for lang, path in OUT_PATHS.items():
        rendered = build_svg(lang)
        errors.extend(validate_rendered_svg(rendered, lang))
        if check_only:
            if not path.is_file():
                errors.append(f'missing generated SVG: {path}')
            else:
                current = path.read_text(encoding='utf-8')
                if current != rendered:
                    errors.append(f'out-of-date SVG: {path} (run python3 -B -O tools/research/frontier_figure1.py)')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(rendered, encoding='utf-8')
            print(f'wrote {path.relative_to(ROOT)} ({len(rendered.encode("utf-8"))} bytes)')
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    if check_only:
        print('frontier_figure1.py --check: OK (both SVGs match generator and pass validation)')
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Generate or check bilingual Figure 1 Viability Triangle SVGs.')
    parser.add_argument('--check', action='store_true', help='verify existing SVGs match deterministic output')
    args = parser.parse_args(argv)
    return check_or_write(args.check)


if __name__ == '__main__':
    raise SystemExit(main())
