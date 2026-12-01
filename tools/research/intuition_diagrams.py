#!/usr/bin/env python3
"""Generate reproducible bilingual human-intuition diagrams for the Theory of Becoming.

Outputs:
  - theories/becoming/results/four-intuitions.svg
  - theories/becoming/results/four-intuitions.zh.svg

Visual and technical invariants (aligned with tools/research/architecture_map.py):
  - Python standard library only, 100% deterministic output.
  - Editorial palette: paper #fcfcfb, white #ffffff, sand #f5f3ef, sand-alt #f5f5f4,
    ink #1c1917, muted #57534e, faint #a8a29e, border #d6d3d1, crimson #8c2f1e,
    crimson-tint #fdf6f5, plus restrained sage #2f5d44 / tint #f2f7f4 for surviving curves.
  - Generic system sans fonts only; zero <script>, zero external URLs,
    zero local machine paths; explicit width, height, and viewBox; min font >= 10.5px.
  - Built-in box-fit, peer-group non-overlap, and parent-containment checks.

Usage:
  python3 -B tools/research/intuition_diagrams.py          # write both SVGs
  python3 -B tools/research/intuition_diagrams.py --check  # verify files match generator
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import sys
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import svg_fit  # noqa: E402
from tools.research.svg_fit import Elem  # noqa: E402
OUT_PATHS = {
    'en': ROOT / 'theories' / 'becoming' / 'results' / 'four-intuitions.svg',
    'zh': ROOT / 'theories' / 'becoming' / 'results' / 'four-intuitions.zh.svg',
}

W = 1120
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

    def __init__(self, width: int, lang: str, title: str, desc: str, id_prefix: str = 'intuit') -> None:
        self.width = width
        self.lang = lang
        self.title = title
        self.desc = desc
        self.id_prefix = id_prefix
        self.elements: list[Elem] = []
        self.text_checks: list[tuple[str, float, float, str, float, bool, Box | None, float, str | None]] = []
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
        dash: str = '',
        marker_end: str = '',
        linecap: str = 'round',
    ) -> None:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ''
        end_attr = f' marker-end="url(#{marker_end})"' if marker_end else ''
        stroke_attr = f' stroke="{stroke}" stroke-width="{fnum(stroke_width)}"' if stroke != 'none' else ' stroke="none"'
        self.elements.append(Elem('path', {'d': d}, lambda g: (
            f'<path d="{g["d"]}" fill="{fill}"{stroke_attr} stroke-linecap="{linecap}"{dash_attr}{end_attr}/>')))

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
        # a check list, [body, x, y, anchor, size, bold, box, pad_x, text_group], is also the text's geometry: svg_fit
        # wraps a text wider than its room and moves what lies below
        check = [body, x, y, anchor, size, bold, box, pad_x, text_group]
        self.elements.append(Elem('text', check, lambda c: (
            f'<text x="{fnum(c[1])}" y="{fnum(c[2])}" font-size="{fnum(size)}"{weight_attr} '
            f'text-anchor="{anchor}" fill="{fill}">{escape(c[0])}</text>')))
        self.text_checks.append(check)

    def validate(self, total_height: int) -> list[str]:
        errors: list[str] = []
        text_groups: dict[str, list[tuple[str, Box]]] = {}
        # 1. Verify minimum font size and conservative container bounds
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
        # 2. Verify no two sibling boxes in the same peer group overlap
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
        # 3. Verify no two texts in the same text group overlap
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
        # 4. Verify every child box sits strictly inside its parent container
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
        # Text wider than its room is wrapped and given room (svg_fit), so no length stops the render; the checks
        # below stay as assertions on the hand-laid geometry.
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
        'title': 'Four Patterns Behind Hidden Collapse',
        'subtitle': 'Four structural failure geometries proved in Lean — why clean displays, slow clocks, lone screens, and green logs miss collapse',
        'desc': (
            'Four-panel human-intuition diagram for the Theory of Becoming: '
            '(1) Two histories, one display — surviving and draining reserves map to an identical flat readout (TV = 0); '
            '(2) Two clocks — reserve drains past the last recoverable step (switch cost + floor) before evidence becomes distinguishable, crossing the point of no return; '
            '(3) Four cards, two witnesses — 2x2 XOR table where A alone, B alone, and A+A each score 50/50 while complementary A+B separates 100%; '
            '(4) Stop the tape at any step — finite green logs t=0..T branch into safe continuation or T+1 collapse.'
        ),
        'p1': {
            'title': '1. Two histories, one display',
            'reserve_axis': 'Reserve R',
            'time_axis': 'time t',
            'surviving': 'Surviving reserve',
            'draining': 'Draining reserve',
            'zero': 'R = 0',
            'proj': 'readout',
            'display_head': 'Same Display',
            'display_line': 'All green',
            'tv_badge': 'TV = 0 (identical)',
            'caption': 'Identical readings can hide opposite futures',
            'footer': 'Lean: Selection · OplaxHistory · ObservationalFidelity',
        },
        'p2': {
            'title': '2. Two clocks',
            'reserve_axis': 'Reserve R',
            'switch_cost': 'Switch cost + floor',
            'b_tag': '(b) Last recoverable',
            'b_sub': '(cost + floor)',
            'c_tag': '(c) Point of no return',
            'a_tag': '(a) First signal',
            'a_sub': 'too late to switch',
            'safe_arc': 'switch in time',
            'zero': 'R = 0',
            'caption': 'More observation can spend the margin needed to act',
            'footer': 'Lean: PacedStock · CausalConeDownstream',
        },
        'p3': {
            'title': '3. Four cards, two witnesses',
            'safe': 'safe',
            'hazard': 'hazard',
            'rows': [
                ('Witness A alone', '50/50', False, False),
                ('Witness B alone', '50/50', False, False),
                ('Duplicate A + A', '50/50', False, True),
                ('Complementary A + B', '100%', True, False),
            ],
            'dup_note': 'no gain',
            'sep_note': 'separated',
            'caption': 'Individual screening rejects pairs that work only together',
            'footer': 'Lean: HandoffOptionEntry · PerformativeRecognition',
        },
        'p4': {
            'title': '4. Stop the tape at any step',
            'prefix_head': 'Finite log: all checks pass',
            'stop_badge': 'Stop at any T',
            'indist': 'Identical prefix up to T',
            'safe_branch': 'Safe continuation',
            'safe_sub': 'survives after T',
            'fail_branch': 'Collapse at T + 1',
            'fail_sub': 'same log until T',
            'caption': "Finite passing logs mean 'unrefuted so far', never 'forever safe'",
            'footer': 'Lean: PremiseRecognition · trajectory_audit.py',
        },
        'footer': 'Generated deterministically by tools/research/intuition_diagrams.py (stdlib only, zero scripts, zero external URLs). Empirical match remains fallible (Rule 2).',
    },
    'zh': {
        'title': '隐蔽崩塌背后的四种结构图景',
        'subtitle': 'Lean 核心证明的四种失效几何——为何相同报表、滞后信号、单维筛选与有限绿灯都可能漏掉崩塌',
        'desc': (
            '生灭变化之论四联直觉图：'
            '(1) 两段经历，一张报表——存续与耗竭两条储备曲线映射为完全相同的平坦读数（TV = 0）；'
            '(2) 两口钟的赛跑——储备跌破含切换成本与底线的最后可挽回步之后证据才可辨识，跨过不可逆转点；'
            '(3) 四张牌，两个证人——2x2 异或牌阵中单看 A、单看 B、复制 A+A 皆为 50/50，互补 A+B 达到 100% 区分；'
            '(4) 随时按下暂停键——截至任意 T 步的全绿日志在 T+1 步仍可分叉为存续或崩塌。'
        ),
        'p1': {
            'title': '1. 两段经历，一张报表',
            'reserve_axis': '底层储备 R',
            'time_axis': '时间 t',
            'surviving': '存续储备',
            'draining': '耗竭储备',
            'zero': 'R = 0',
            'proj': '报表映射',
            'display_head': '同一张报表',
            'display_line': '全程正常',
            'tv_badge': 'TV = 0（无差异）',
            'caption': '评分表完全一样，底层走向却一死一生',
            'footer': 'Lean: Selection · OplaxHistory · ObservationalFidelity',
        },
        'p2': {
            'title': '2. 两口钟的赛跑',
            'reserve_axis': '底层储备 R',
            'switch_cost': '转向成本 + 底线',
            'b_tag': '(b) 最后可挽回步',
            'b_sub': '（含成本与底线）',
            'c_tag': '(c) 不可逆转点',
            'a_tag': '(a) 证据首次可辨',
            'a_sub': '看清时已无余地',
            'safe_arc': '及时转向保底',
            'zero': 'R = 0',
            'caption': '看清需要时间，转向需要余地；太晚知道等于不知道',
            'footer': 'Lean: PacedStock · CausalConeDownstream',
        },
        'p3': {
            'title': '3. 四张牌，两个证人',
            'safe': '安全',
            'hazard': '危险',
            'rows': [
                ('单看证人 A', '50/50', False, False),
                ('单看证人 B', '50/50', False, False),
                ('复制同源 A + A', '50/50', False, True),
                ('互补组合 A + B', '100%', True, False),
            ],
            'dup_note': '零增益',
            'sep_note': '完全分开',
            'caption': '单独看各是 50/50，合起来一步破局；复制同源毫无用处',
            'footer': 'Lean: HandoffOptionEntry · PerformativeRecognition',
        },
        'p4': {
            'title': '4. 随时按下暂停键',
            'prefix_head': '有限日志：前 T 步全绿',
            'stop_badge': '任意 T 处暂停',
            'indist': '截至 T 步完全不可区分',
            'safe_branch': '继续安全存续',
            'safe_sub': 'T 步之后保持',
            'fail_branch': '第 T+1 步崩塌',
            'fail_sub': '此前绿灯一致',
            'caption': '一万个绿灯也无法区分第 T+1 步才崩塌的未来',
            'footer': 'Lean: PremiseRecognition · trajectory_audit.py',
        },
        'footer': '由 tools/research/intuition_diagrams.py 确定性生成（仅用 Python 标准库，无脚本，无外部链接）。现实系统是否满足前提仍属可错辨识（规则 2）。',
    },
}


def draw_panel_shell(
    svg: SvgBuilder,
    x: float,
    y: float,
    w: float,
    h: float,
    title: str,
    caption: str,
    footer: str,
    name: str,
) -> tuple[Box, Box]:
    """Draw a uniform editorial panel card and return (panel_box, plot_box)."""
    panel = svg.rect(x, y, w, h, rx=8, fill=WHITE, stroke=BORDER, stroke_width=1.2, peer_group='panels', box_name=name)
    # Header bar inside panel
    hdr = svg.rect(x + 2, y + 2, w - 4, 34, rx=6, fill=SAND, stroke='none', parent=panel, box_name=f'{name}_hdr')
    svg.line(x + 2, y + 36, x + w - 2, y + 36, stroke=BORDER, stroke_width=0.9)
    svg.text(x + 14, y + 24, title, size=13.5, bold=True, fill=INK, box=hdr)

    # Visual plot container
    plot = svg.rect(x + 12, y + 44, w - 24, 178, rx=6, fill=PAPER, stroke=BORDER, stroke_width=0.9, parent=panel, box_name=f'{name}_plot')

    # Plain-language caption bar
    cap_box = svg.rect(x + 12, y + 230, w - 24, 32, rx=5, fill=SAND_ALT, stroke='none', parent=panel, box_name=f'{name}_cap')
    svg.text(x + w / 2, y + 250, caption, size=11.8, bold=True, anchor='middle', fill=INK, box=cap_box, pad_x=6)

    # Lean module footer
    foot_box = Box(x + 12, y + 266, w - 24, 24)
    svg.text(x + 14, y + 281, footer, size=10.8, fill=MUTED, box=foot_box, pad_x=2)
    return panel, plot


def draw_panel1(svg: SvgBuilder, plot: Box, p: dict[str, str]) -> None:
    """Panel 1: Two histories (surviving vs draining) mapping to one flat display (TV = 0)."""
    # Left chart region
    cx0 = plot.x + 22
    cy_top = plot.y + 28
    cy_bot = plot.y + 146
    cx1 = plot.x + 244

    # Axes
    svg.line(cx0, cy_top, cx0, cy_bot, stroke=MUTED, stroke_width=1.3)
    svg.line(cx0, cy_bot, cx1, cy_bot, stroke=MUTED, stroke_width=1.3, marker_end='arrow-muted')
    svg.text(cx0 - 4, cy_top - 8, p['reserve_axis'], size=11.0, bold=True, fill=MUTED, box=plot, pad_x=6, text_group='p1')
    svg.text((cx0 + cx1) / 2 - 14, cy_bot + 16, p['time_axis'], size=10.8, anchor='middle', fill=MUTED, box=plot, pad_x=6, text_group='p1')

    # Surviving curve (flat sage line near top)
    sy = cy_top + 26
    svg.polyline([(cx0 + 6, sy), (cx0 + 70, sy - 2), (cx0 + 140, sy + 1), (cx1 - 16, sy)], stroke=SAGE, stroke_width=2.8)
    svg.circle(cx1 - 16, sy, 4.2, fill=SAGE, stroke=WHITE, stroke_width=1.2)
    svg.text(cx0 + 14, sy - 10, p['surviving'], size=11.2, bold=True, fill=SAGE, box=plot, text_group='p1')

    # Draining curve (crimson descending to R = 0)
    svg.polyline(
        [(cx0 + 6, sy + 14), (cx0 + 68, sy + 30), (cx0 + 132, sy + 58), (cx1 - 16, cy_bot - 2)],
        stroke=CRIMSON,
        stroke_width=2.8,
    )
    svg.circle(cx1 - 16, cy_bot - 2, 4.5, fill=CRIMSON, stroke=WHITE, stroke_width=1.2)
    svg.text(cx0 + 14, sy + 64, p['draining'], size=11.2, bold=True, fill=CRIMSON, box=plot, text_group='p1')
    svg.text(cx1 - 16, cy_bot + 16, p['zero'], size=11.0, bold=True, anchor='middle', fill=CRIMSON, box=plot, text_group='p1')

    # Projection arrows to right display box
    disp_x = plot.x + 318
    disp_w = plot.w - 332
    disp = svg.rect(disp_x, plot.y + 18, disp_w, 142, rx=6, fill=WHITE, stroke=INK, stroke_width=1.4, parent=plot, box_name='p1_disp')

    mid_y = plot.y + 84
    svg.path(f'M {fnum(cx1 - 6)},{fnum(sy)} C {fnum(cx1 + 30)},{fnum(sy)} {fnum(disp_x - 32)},{fnum(mid_y - 8)} {fnum(disp_x - 4)},{fnum(mid_y - 6)}', stroke=SAGE, stroke_width=1.8, marker_end='arrow-sage')
    svg.path(f'M {fnum(cx1 - 6)},{fnum(cy_bot - 2)} C {fnum(cx1 + 30)},{fnum(cy_bot - 2)} {fnum(disp_x - 32)},{fnum(mid_y + 12)} {fnum(disp_x - 4)},{fnum(mid_y + 8)}', stroke=CRIMSON, stroke_width=1.8, marker_end='arrow-crimson')
    svg.text((cx1 + disp_x) / 2 - 2, mid_y + 3, p['proj'], size=10.6, anchor='middle', fill=MUTED, box=plot, text_group='p1')

    # Display content: single overlapping flat line
    svg.text(disp_x + disp_w / 2, disp.y + 22, p['display_head'], size=12.0, bold=True, anchor='middle', fill=INK, box=disp)
    screen = svg.rect(disp_x + 12, disp.y + 32, disp_w - 24, 58, rx=4, fill=SAND, stroke=BORDER, stroke_width=0.9, parent=disp, box_name='p1_screen')
    line_y = screen.y + 30
    svg.line(screen.x + 12, line_y, screen.x + screen.w - 12, line_y, stroke=CRIMSON, stroke_width=3.2)
    svg.line(screen.x + 12, line_y, screen.x + screen.w - 12, line_y, stroke=SAGE, stroke_width=3.2, dash='7 5')
    svg.text(screen.x + screen.w / 2, screen.y + 17, p['display_line'], size=11.0, bold=True, anchor='middle', fill=SAGE, box=screen)

    badge = svg.rect(disp_x + 12, disp.y + 102, disp_w - 24, 28, rx=14, fill=CRIMSON_TINT, stroke=CRIMSON, stroke_width=1.2, parent=disp, box_name='p1_tv')
    svg.text(disp_x + disp_w / 2, badge.y + 18, p['tv_badge'], size=11.2, bold=True, anchor='middle', fill=CRIMSON, box=badge, pad_x=4)


def draw_panel2(svg: SvgBuilder, plot: Box, p: dict[str, str]) -> None:
    """Panel 2: Two clocks — reserve draining past last recoverable step (b) before signal (a) arrives."""
    x0 = plot.x + 30
    x1 = plot.x + plot.w - 22
    y_top = plot.y + 34
    y_bot = plot.y + 148
    y_sw = y_bot - 36  # switch cost threshold line

    # Shaded unrecoverable zone below switch cost (right of b)
    xb = x0 + 188  # (b) last recoverable step
    xa = x0 + 332  # (a) first distinguishable evidence (arrives AFTER b!)
    xc = x0 + 422  # R = 0 collapse point

    # Subtle background zone shading: green left of xb, crimson right of xb
    svg.rect(x0 + 1, y_top, xb - x0 - 1, y_bot - y_top, rx=0, fill=SAGE_TINT, stroke='none', opacity=0.55)
    svg.rect(xb, y_top, x1 - xb - 4, y_bot - y_top, rx=0, fill=CRIMSON_TINT, stroke='none', opacity=0.72)

    # Switch-cost horizontal dashed band
    svg.line(x0, y_sw, x1 - 4, y_sw, stroke=CRIMSON, stroke_width=1.2, dash='5 4')
    svg.text(x0 + 8, y_sw + 16, p['switch_cost'], size=10.8, bold=True, fill=CRIMSON, box=plot, text_group='p2')

    # Axes
    svg.line(x0, y_top - 6, x0, y_bot, stroke=MUTED, stroke_width=1.3)
    svg.line(x0, y_bot, x1, y_bot, stroke=MUTED, stroke_width=1.3, marker_end='arrow-muted')
    svg.text(x0 - 4, y_top - 12, p['reserve_axis'], size=11.0, bold=True, fill=MUTED, box=plot, pad_x=6, text_group='p2')

    # Reserve draining line from (x0+4, y_top+10) through (xb, y_sw) to (xc, y_bot)
    # Compute exact y at xa along linear slope from (x0+4, y_top+10) to (xc, y_bot)
    rx0, ry0 = x0 + 4, y_top + 10
    # Make line pass right through (xb, y_sw) cleanly
    # Let slope m = (y_bot - y_sw) / (xc - xb) -> check ry0 = y_sw - m * (xb - rx0)
    slope = (y_bot - y_sw) / (xc - xb)
    ry0 = y_sw - slope * (xb - rx0)
    ya = y_sw + slope * (xa - xb)

    # Green recoverable segment + recovery branch at xb
    svg.line(rx0, ry0, xb, y_sw, stroke=SAGE, stroke_width=2.8)
    # Dashed green recovery arc from (xb, y_sw) showing switch succeeds when triggered by (b)
    svg.path(
        f'M {fnum(xb)},{fnum(y_sw)} Q {fnum(xb + 36)},{fnum(y_sw - 34)} {fnum(xb + 96)},{fnum(y_sw - 32)}',
        stroke=SAGE,
        stroke_width=2.0,
        dash='5 3',
        marker_end='arrow-sage',
    )
    svg.text(xb + 14, y_sw - 40, p['safe_arc'], size=10.8, bold=True, fill=SAGE, box=plot, text_group='p2')

    # Crimson unrecoverable segment from xb to xc
    svg.line(xb, y_sw, xc, y_bot, stroke=CRIMSON, stroke_width=2.8)

    # Vertical dashed marker for (b) last recoverable step
    svg.line(xb, y_top, xb, y_bot, stroke=SAGE, stroke_width=1.4, dash='4 3')
    svg.circle(xb, y_sw, 5.0, fill=SAGE, stroke=WHITE, stroke_width=1.4)
    svg.text(xb - 6, y_top + 14, p['b_tag'], size=11.0, bold=True, anchor='end', fill=SAGE, box=plot, text_group='p2')
    svg.text(xb - 6, y_top + 28, p['b_sub'], size=10.5, anchor='end', fill=MUTED, box=plot, text_group='p2')

    # Marker (c) Point of no return (right past b, at top of crimson zone)
    svg.text(xb + 10, y_top + 14, p['c_tag'], size=11.0, bold=True, fill=CRIMSON, box=plot, text_group='p2')

    # Vertical dashed marker for (a) first distinguishable evidence (after b!)
    svg.line(xa, y_top + 26, xa, y_bot, stroke=CRIMSON, stroke_width=1.5, dash='3 3')
    svg.circle(xa, ya, 5.2, fill=CRIMSON, stroke=WHITE, stroke_width=1.4)
    svg.text(xa + 7, y_top + 46, p['a_tag'], size=11.0, bold=True, fill=CRIMSON, box=plot, pad_x=4, text_group='p2')
    svg.text(xa + 7, y_top + 61, p['a_sub'], size=10.5, fill=MUTED, box=plot, pad_x=4, text_group='p2')

    # Collapse dot at R = 0
    svg.circle(xc, y_bot, 4.5, fill=CRIMSON, stroke=WHITE, stroke_width=1.2)
    svg.text(xc, y_bot + 16, p['zero'], size=10.8, bold=True, anchor='middle', fill=CRIMSON, box=plot, text_group='p2')


def draw_panel3(svg: SvgBuilder, plot: Box, p: dict[str, object]) -> None:
    """Panel 3: Four cards (2x2 XOR table) and two witnesses screening comparison."""
    # Left 2x2 XOR card grid
    gx0 = plot.x + 48
    gy0 = plot.y + 34
    cw = 68
    ch = 58
    gap = 8

    # Column and row headers
    svg.text(gx0 + cw / 2, gy0 - 9, 'B = 0', size=11.0, bold=True, anchor='middle', fill=MUTED, box=plot)
    svg.text(gx0 + cw + gap + cw / 2, gy0 - 9, 'B = 1', size=11.0, bold=True, anchor='middle', fill=MUTED, box=plot)
    svg.text(gx0 - 8, gy0 + ch / 2 + 4, 'A=0', size=11.0, bold=True, anchor='end', fill=MUTED, box=plot, pad_x=4)
    svg.text(gx0 - 8, gy0 + ch + gap + ch / 2 + 4, 'A=1', size=11.0, bold=True, anchor='end', fill=MUTED, box=plot, pad_x=4)

    cards = [
        (0, 0, '00', True),
        (0, 1, '01', False),
        (1, 0, '10', False),
        (1, 1, '11', True),
    ]
    for r, c, bits, is_safe in cards:
        cx = gx0 + c * (cw + gap)
        cy = gy0 + r * (ch + gap)
        fill = SAGE_TINT if is_safe else CRIMSON_TINT
        stroke = SAGE if is_safe else CRIMSON
        lbl = str(p['safe']) if is_safe else str(p['hazard'])
        cb = svg.rect(cx, cy, cw, ch, rx=6, fill=fill, stroke=stroke, stroke_width=1.4, peer_group='p3_cards', parent=plot, box_name=f'card_{bits}')
        svg.text(cx + cw / 2, cy + 25, bits, size=14.0, bold=True, anchor='middle', fill=stroke, box=cb)
        svg.text(cx + cw / 2, cy + 45, lbl, size=11.2, bold=True, anchor='middle', fill=INK, box=cb)

    # Right screening rows
    rx = plot.x + 214
    rw = plot.w - 226
    row_h = 33
    row_gap = 7
    ry0 = plot.y + 14

    rows: list[tuple[str, str, bool, bool]] = p['rows']  # type: ignore[assignment]
    for idx, (label, score, is_full, is_dup) in enumerate(rows):
        ry = ry0 + idx * (row_h + row_gap)
        bg = SAGE_TINT if is_full else (CRIMSON_TINT if is_dup else WHITE)
        st = SAGE if is_full else (CRIMSON if is_dup else BORDER)
        rb = svg.rect(rx, ry, rw, row_h, rx=5, fill=bg, stroke=st, stroke_width=1.2 if (is_full or is_dup) else 1.0, peer_group='p3_rows', parent=plot, box_name=f'p3_row_{idx}')
        svg.text(rx + 10, ry + 21, label, size=11.4, bold=is_full or is_dup, fill=SAGE if is_full else (CRIMSON if is_dup else INK), box=rb)

        # Mini separation bar
        bar_x = rx + rw - 118
        bar_y = ry + 10
        bar_w = 54
        bar_h = 13
        if is_full:
            svg.rect(bar_x, bar_y, bar_w, bar_h, rx=3, fill=SAGE, stroke='none')
        else:
            svg.rect(bar_x, bar_y, bar_w / 2, bar_h, rx=2, fill=SAGE, stroke='none', opacity=0.55)
            svg.rect(bar_x + bar_w / 2, bar_y, bar_w / 2, bar_h, rx=2, fill=CRIMSON, stroke='none', opacity=0.65)
        svg.text(rx + rw - 10, ry + 21, score, size=11.5, bold=True, anchor='end', fill=SAGE if is_full else (CRIMSON if is_dup else MUTED), box=rb)


def draw_panel4(svg: SvgBuilder, plot: Box, p: dict[str, str]) -> None:
    """Panel 4: Stop the tape at any step T — finite green checks branch into safe vs T+1 collapse."""
    # Timeline spine on left half
    y_mid = plot.y + 96
    x_start = plot.x + 28
    x_stop = plot.x + 258
    xp = x_stop + 12

    svg.text((x_start + xp - 56) / 2, plot.y + 30, p['prefix_head'], size=11.4, bold=True, anchor='middle', fill=SAGE, box=plot, text_group='p4')

    # Connecting line across prefix nodes
    svg.line(x_start, y_mid, x_stop, y_mid, stroke=SAGE, stroke_width=2.2)

    nodes = [
        (x_start + 12, 't=0', True),
        (x_start + 66, 't=1', True),
        (x_start + 120, 't=2', True),
        (x_start + 172, '...', False),
        (x_stop - 10, 't=T', True),
    ]
    for nx, nlbl, is_check in nodes:
        if is_check:
            svg.circle(nx, y_mid, 12, fill=SAGE_TINT, stroke=SAGE, stroke_width=1.6)
            # Crisp vector checkmark inside circle
            svg.polyline([(nx - 5, y_mid), (nx - 1.5, y_mid + 4), (nx + 5.5, y_mid - 4.5)], stroke=SAGE, stroke_width=2.0)
            svg.text(nx, y_mid + 27, nlbl, size=10.8, bold=True, anchor='middle', fill=INK, box=plot, text_group='p4')
        else:
            svg.rect(nx - 14, y_mid - 8, 28, 16, rx=4, fill=PAPER, stroke='none')
            svg.text(nx, y_mid + 4, '···', size=14.0, bold=True, anchor='middle', fill=MUTED, box=plot, text_group='p4')

    # Indistinguishable prefix note below nodes
    svg.text((x_start + x_stop) / 2, plot.y + 158, p['indist'], size=10.8, anchor='middle', fill=MUTED, box=plot, text_group='p4')

    # Vertical dashed pause line at xp
    svg.line(xp, plot.y + 38, xp, plot.y + 162, stroke=INK, stroke_width=1.5, dash='5 4')
    stop_pill = svg.rect(xp - 48, plot.y + 14, 96, 22, rx=11, fill=SAND, stroke=INK, stroke_width=1.1, parent=plot, box_name='p4_stop')
    svg.text(xp, stop_pill.y + 15, p['stop_badge'], size=10.6, bold=True, anchor='middle', fill=INK, box=stop_pill, pad_x=4)

    # Two diverging branches after T
    bx = xp + 54
    bw = plot.x + plot.w - bx - 14
    bh = 52
    top_y = plot.y + 30
    bot_y = plot.y + 106

    # Curves from (x_stop + 2, y_mid) to upper and lower branch boxes
    svg.path(
        f'M {fnum(x_stop + 2)},{fnum(y_mid)} C {fnum(xp + 22)},{fnum(y_mid)} {fnum(xp + 24)},{fnum(top_y + bh / 2)} {fnum(bx - 4)},{fnum(top_y + bh / 2)}',
        stroke=SAGE,
        stroke_width=2.2,
        marker_end='arrow-sage',
    )
    svg.path(
        f'M {fnum(x_stop + 2)},{fnum(y_mid)} C {fnum(xp + 22)},{fnum(y_mid)} {fnum(xp + 24)},{fnum(bot_y + bh / 2)} {fnum(bx - 4)},{fnum(bot_y + bh / 2)}',
        stroke=CRIMSON,
        stroke_width=2.2,
        marker_end='arrow-crimson',
    )

    safe_box = svg.rect(bx, top_y, bw, bh, rx=6, fill=SAGE_TINT, stroke=SAGE, stroke_width=1.4, peer_group='p4_branches', parent=plot, box_name='p4_safe')
    svg.text(bx + bw / 2, top_y + 22, p['safe_branch'], size=11.8, bold=True, anchor='middle', fill=SAGE, box=safe_box)
    svg.text(bx + bw / 2, top_y + 40, p['safe_sub'], size=10.8, anchor='middle', fill=MUTED, box=safe_box)

    fail_box = svg.rect(bx, bot_y, bw, bh, rx=6, fill=CRIMSON_TINT, stroke=CRIMSON, stroke_width=1.4, peer_group='p4_branches', parent=plot, box_name='p4_fail')
    svg.text(bx + bw / 2, bot_y + 22, p['fail_branch'], size=11.8, bold=True, anchor='middle', fill=CRIMSON, box=fail_box)
    svg.text(bx + bw / 2, bot_y + 40, p['fail_sub'], size=10.8, anchor='middle', fill=MUTED, box=fail_box)


def build_svg(lang: str) -> str:
    s = SPEC[lang]
    svg = SvgBuilder(W, lang, s['title'], s['desc'], id_prefix='intuit')
    mx = 24
    gx = 18
    gy = 18
    pw = (W - 2 * mx - gx) / 2
    ph = 294

    # Header
    svg.text(mx, 36, s['title'], size=21.0, bold=True, fill=INK)
    svg.text(mx, 58, s['subtitle'], size=12.0, fill=MUTED)

    y_row1 = 76
    y_row2 = y_row1 + ph + gy
    x_col1 = mx
    x_col2 = mx + pw + gx

    # Panel 1
    p1 = s['p1']
    _, plot1 = draw_panel_shell(svg, x_col1, y_row1, pw, ph, p1['title'], p1['caption'], p1['footer'], 'panel_1')
    draw_panel1(svg, plot1, p1)

    # Panel 2
    p2 = s['p2']
    _, plot2 = draw_panel_shell(svg, x_col2, y_row1, pw, ph, p2['title'], p2['caption'], p2['footer'], 'panel_2')
    draw_panel2(svg, plot2, p2)

    # Panel 3
    p3 = s['p3']
    _, plot3 = draw_panel_shell(svg, x_col1, y_row2, pw, ph, p3['title'], p3['caption'], p3['footer'], 'panel_3')
    draw_panel3(svg, plot3, p3)

    # Panel 4
    p4 = s['p4']
    _, plot4 = draw_panel_shell(svg, x_col2, y_row2, pw, ph, p4['title'], p4['caption'], p4['footer'], 'panel_4')
    draw_panel4(svg, plot4, p4)

    # Footer
    footer_y = y_row2 + ph + 24
    svg.text(mx, footer_y, s['footer'], size=10.6, fill=MUTED)
    total_height = int(footer_y + 16)
    return svg.render(total_height)


def check_or_write(check_only: bool) -> int:
    errors: list[str] = []
    for lang, path in OUT_PATHS.items():
        rendered = build_svg(lang)
        if check_only:
            if not path.is_file():
                errors.append(f'missing generated SVG: {path}')
            else:
                current = path.read_text(encoding='utf-8')
                if current != rendered:
                    errors.append(f'out-of-date SVG: {path} (run python3 -B tools/research/intuition_diagrams.py)')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(rendered, encoding='utf-8')
            print(f'wrote {path.relative_to(ROOT)} ({len(rendered.encode("utf-8"))} bytes)')
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    if check_only:
        print('intuition_diagrams.py --check: OK (both SVGs match generator)')
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Generate or check bilingual Becoming human-intuition SVGs.')
    parser.add_argument('--check', action='store_true', help='verify existing SVGs match deterministic output')
    args = parser.parse_args(argv)
    return check_or_write(args.check)


if __name__ == '__main__':
    raise SystemExit(main())
