#!/usr/bin/env python3
"""Generate reproducible bilingual Cross-Seam Unification Loop diagrams for Becoming.SeamLoop.

Outputs:
  - theories/becoming/results/seam-loop.svg
  - theories/becoming/results/seam-loop.zh.svg

Visual and technical invariants (aligned with tools/research/architecture_map.py):
  - Python standard library only, 100% deterministic output.
  - Editorial palette: paper #fcfcfb, white #ffffff, sand #f5f3ef, sand-alt #f5f5f4,
    ink #1c1917, muted #57534e, faint #a8a29e, border #d6d3d1, crimson #8c2f1e,
    crimson-tint #fdf6f5, plus restrained sage #2f5d44 / tint #f2f7f4 for surviving orbits.
  - Generic system sans fonts only; zero <script>, zero external URLs,
    zero local machine paths; explicit width, height, and viewBox; min font >= 10.5px.
  - Built-in box-fit, peer-group non-overlap, and parent-containment checks.

Usage:
  python3 -B tools/research/seam_loop_diagram.py          # write both SVGs
  python3 -B tools/research/seam_loop_diagram.py --check  # verify files match generator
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
    'en': ROOT / 'theories' / 'becoming' / 'results' / 'seam-loop.svg',
    'zh': ROOT / 'theories' / 'becoming' / 'results' / 'seam-loop.zh.svg',
}

W = 1160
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

    def __init__(self, width: int, lang: str, title: str, desc: str, id_prefix: str = 'seamloop') -> None:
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
    ) -> None:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ''
        end_attr = f' marker-end="url(#{marker_end})"' if marker_end else ''
        self.elements.append(Elem('polyline', {'points': list(points)}, lambda g: (
            f'<polyline points="{" ".join(f"{fnum(px)},{fnum(py)}" for px, py in g["points"])}" fill="{fill}" stroke="{stroke}" '
            f'stroke-width="{fnum(stroke_width)}" stroke-linejoin="round" '
            f'stroke-linecap="round"{dash_attr}{end_attr}/>')))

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
        'title': 'Cross-Seam Unification Loop — Becoming.SeamLoop (0 Axioms)',
        'subtitle': 'Five checked bridges on one indistinguishability bus, joined to the same-plant 6-unit closed-loop witness',
        'desc': (
            'Two-part diagram of Becoming.SeamLoop (0 axioms, Lean v4.30.0-rc2): '
            'Top half shows the common indistinguishability bus agree_refutes_factorizing_cert connecting five checked bridges: '
            '(1) one-way causal cone blocking upstream monitors given a premise-satisfying comparison run; '
            '(2) residual detection triggering gated epoch upgrade via RelSpan.mapTrace at step 2 vs silent breach at step 7; '
            '(3) coarse M-code epoch summary forcing B/M - sigma loss or fiber split; '
            '(4) shared-plant closed-loop recognition back-edge needing switch headroom and floor-preserving safe step; '
            '(5) unified not_entails firewall (given p:Pos, f:F, and a satisfiable dynamics-only law, never entails Unrestricted). '
            'Bottom half compares the 4-step 6-unit witness recognition_backedge_witness on sharedFacadePlant '
            '(R0=6, drain=2/step, switch cost=2): reserve-reading monitor refutes at t=1 and holds R=2 >= floor 1 eternally, '
            'while every sound obs-only monitor stays undecided (.u) through t=3 collapse (R=0).'
        ),
        'top_head': 'TOP  ·  THE FIVE CHECKED BRIDGES ON ONE INDISTINGUISHABILITY BUS',
        'bus_title': 'Common Indistinguishability Bus: agree_refutes_factorizing_cert',
        'bus_sub': 'Factors FiberViabilitySplit · PremiseMonitor · Run.AgreeUpTo  —  an Agree-invariant cert cannot be both sound and complete',
        'bridges': [
            {
                'tag': '1 · Seam 5 → 6',
                'title1': 'Causal Cone Blocks',
                'title2': 'Upstream Monitor',
                'tone': 'crimson',
                'lines': [
                    'One-way cone keeps every',
                    'sound upstream monitor .u',
                    'Premise: viable twin run',
                    'd₁ viable vs d₂→0 at t=2',
                ],
                'thm': 'CausalConeDownstream · §2',
            },
            {
                'tag': '2 · Seam 2 → 3',
                'title1': 'Residual Detection',
                'title2': '→ Epoch Upgrade',
                'tone': 'sage',
                'lines': [
                    'Gated via RelSpan.mapTrace',
                    'into Viability.Kernel',
                    'obsResidual: fires at t=2',
                    'obsSilent: breach at t=7',
                ],
                'thm': 'RelSpan.mapTrace · §3',
            },
            {
                'tag': '3 · Seam 3 ↔ 4b',
                'title1': 'Coarse M-Code',
                'title2': 'Summary Loss',
                'tone': 'ink',
                'lines': [
                    'σ < B/M forces loss ≥',
                    'B/M − σ or fiber split',
                    'optVal strictly drops (0<1)',
                    'B=30, M=8, σ=1 → loss ≥ 2',
                ],
                'thm': 'SlackSafeHandoff · §4',
            },
            {
                'tag': '4 · Seam 6 → 1/2',
                'title1': 'Closed-Loop',
                'title2': 'Back-Edge',
                'tone': 'sage',
                'lines': [
                    'Same plant (expanded below):',
                    'early refute saves all t',
                    'Needs switch headroom +',
                    'floor-preserving safe step',
                ],
                'thm': 'monitorControlledOrbit · §5',
            },
            {
                'tag': '5 · Tier D',
                'title1': 'Unified not_entails',
                'title2': 'Firewall',
                'tone': 'firewall',
                'lines': [
                    'Given p:Pos, f:F, and a',
                    'satisfiable dynamics law,',
                    'never entails Unrestricted',
                    'Rival bounds stay valid',
                ],
                'thm': 'Clearing.center_not_derived',
            },
        ],
        'bot_head': 'BOTTOM  ·  SAME-PLANT 6-UNIT WITNESS (recognition_backedge_witness)',
        'plant_pill': 'Same plant (sharedFacadePlant): R₀ = 6 · draw 2/step · switch cost 2 · floor = 1',
        'left_title': 'Reserve-Reading Monitor  (stepViolationMonitor 1 · BoundedLinearReserve 1)',
        'right_title': 'Any Sound obs-Only Monitor  (reads s.obs · PlantPremise)',
        'floor_lbl': 'floor = 1',
        'left_action': 'REFUTES & switches (−2)',
        'left_safe': 'R = 2 held (≥ 1) · eternal safety',
        'right_obs': 'obs = 1 matches honest run',
        'right_fail': 'COLLAPSE (R = 0, still .u)',
        'left_steps': [
            ('t=0', 'R=6 · .u', 'drain −2'),
            ('t=1', 'R=4 · REFUTES', 'switch −2'),
            ('t=2', 'R=2 · switched', 'safe (.keep)'),
            ('t=3+', 'R≥2 (≥1)', 'eternal safety'),
        ],
        'right_steps': [
            ('t=0', 'R=6 · obs=1', 'matches honest'),
            ('t=1', 'R=4 · obs=1', 'undecided (.u)'),
            ('t=2', 'R=2 · obs=1', 'undecided (.u)'),
            ('t=3', 'R=0 · COLLAPSE', 'still .u'),
        ],
        'footer': 'Generated deterministically by tools/research/seam_loop_diagram.py (stdlib only, zero scripts, zero external URLs). Lean source: Becoming.SeamLoop (0 axioms); empirical match stays fallible (Rule 2).',
    },
    'zh': {
        'title': '跨缝统一闭环 —— Becoming.SeamLoop（0 公理）',
        'subtitle': '一条不可区分总线串联五座核验桥梁，并接同厂 6 单位储备闭环见证',
        'desc': (
            'Becoming.SeamLoop（0 公理，Lean v4.30.0-rc2）双层结构图：'
            '上半部分展示公共不可区分总线 agree_refutes_factorizing_cert 连接的五座核验桥梁：'
            '(1) 给定合规对照轨，单向因果锥阻塞任意可靠上游监视器；'
            '(2) 残差检测经 RelSpan.mapTrace 触发门控跨代升级（t=2 触发对静默 t=7 破底）；'
            '(3) 粗粒度 M 码摘要强制产生 B/M - sigma 损失或纤维分裂；'
            '(4) 同厂闭环辨识回边（需切换后储备余量与保底安全步）；'
            '(5) 统一 not_entails 防火墙（给定 p:Pos, f:F 与可满足的纯动力学律，永不蕴涵 Unrestricted）。'
            '下半部分并列展示同一装置 sharedFacadePlant（R0=6、耗损 2/步、切换成本 2）上的 4 步见证 recognition_backedge_witness：'
            '读储备监视器于 t=1 反驳并切换后恒保 R=2 ≥ 底线 1；任意可靠仅观表象监视器直至 t=3 崩塌（R=0）仍停在未决 .u。'
        ),
        'top_head': '上半部  ·  一条不可区分总线上的五座核验桥梁',
        'bus_title': '公共不可区分总线：agree_refutes_factorizing_cert',
        'bus_sub': '统一分解 FiberViabilitySplit · PremiseMonitor · Run.AgreeUpTo —— 沿 Agree 不变之证书不能兼具可靠与完备',
        'bridges': [
            {
                'tag': '1 · 缝 5 → 6',
                'title1': '因果锥阻塞',
                'title2': '上游监视器',
                'tone': 'crimson',
                'lines': [
                    '单向锥令可靠上游',
                    '监视器恒停未决 .u',
                    '前提：存在合规对照轨',
                    'd₁ 存续 vs d₂ 在 t=2 归零',
                ],
                'thm': 'CausalConeDownstream · §2',
            },
            {
                'tag': '2 · 缝 2 → 3',
                'title1': '残差检测触发',
                'title2': '门控跨代升级',
                'tone': 'sage',
                'lines': [
                    '经 RelSpan.mapTrace',
                    '迁入 Viability.Kernel',
                    '残差观测：t=2 触发升级',
                    '静默观测：t=7 破底',
                ],
                'thm': 'RelSpan.mapTrace · §3',
            },
            {
                'tag': '3 · 缝 3 ↔ 4b',
                'title1': '粗粒度 M 码',
                'title2': '摘要必致损失',
                'tone': 'ink',
                'lines': [
                    'σ < B/M 强制损失',
                    '≥ B/M − σ 或纤维分裂',
                    'optVal 严格跌落 (0<1)',
                    'B=30, M=8, σ=1 → 损失≥2',
                ],
                'thm': 'SlackSafeHandoff · §4',
            },
            {
                'tag': '4 · 缝 6 → 1/2',
                'title1': '同厂闭环辨识',
                'title2': '反馈回边',
                'tone': 'sage',
                'lines': [
                    '同一装置（见下半部）：',
                    '早反驳保永续存活',
                    '需切换后储备余量',
                    '+ 保底安全步',
                ],
                'thm': 'monitorControlledOrbit · §5',
            },
            {
                'tag': '5 · 层级 D',
                'title1': '统一 not_entails',
                'title2': '元伦理防火墙',
                'tone': 'firewall',
                'lines': [
                    '给定 p:Pos, f:F 与可满足',
                    '纯动力学律，永不蕴涵',
                    'Unrestricted（无限制）',
                    '有界竞合意义仍可存',
                ],
                'thm': 'Clearing.center_not_derived',
            },
        ],
        'bot_head': '下半部  ·  同厂 6 单位储备见证（recognition_backedge_witness）',
        'plant_pill': '同一装置 (sharedFacadePlant)：R₀ = 6 · 耗损 2/步 · 切换成本 2 · 底线 1',
        'left_title': '读储备监视器（stepViolationMonitor 1 · BoundedLinearReserve 1）',
        'right_title': '任意可靠仅观表象监视器（读 s.obs · PlantPremise）',
        'floor_lbl': '底线 = 1',
        'left_action': '反驳并切换 (−2)',
        'left_safe': 'R = 2 守住底线 · 永续安全',
        'right_obs': 'obs = 1 与诚实运行一致',
        'right_fail': '崩塌（R = 0，仍未决 .u）',
        'left_steps': [
            ('t=0', 'R=6 · .u', '耗损 −2'),
            ('t=1', 'R=4 · 反驳', '切换 −2'),
            ('t=2', 'R=2 · 已切换', '安全保底'),
            ('t=3+', 'R≥2 (≥1)', '永续安全'),
        ],
        'right_steps': [
            ('t=0', 'R=6 · obs=1', '与诚实一致'),
            ('t=1', 'R=4 · obs=1', '未决 (.u)'),
            ('t=2', 'R=2 · obs=1', '未决 (.u)'),
            ('t=3', 'R=0 · 崩塌', '仍未决 .u'),
        ],
        'footer': '由 tools/research/seam_loop_diagram.py 确定性生成（仅用 Python 标准库，无脚本，无外部链接）。对应 Lean：Becoming.SeamLoop（0 公理）；现实对照仍属可错辨识（规则 2）。',
    },
}


def draw_witness_track(
    svg: SvgBuilder,
    x: float,
    y: float,
    w: float,
    h: float,
    *,
    is_safe: bool,
    title: str,
    floor_lbl: str,
    steps: list[tuple[str, str, str]],
    callout_mid: str,
    callout_end: str,
    prefix: str,
    parent: Box,
) -> None:
    """Draw one side of the 4-step 6-unit reserve comparison on an identical R=0..6 axis."""
    accent = SAGE if is_safe else CRIMSON
    tint = SAGE_TINT if is_safe else CRIMSON_TINT

    card = svg.rect(x, y, w, h, rx=7, fill=WHITE, stroke=accent, stroke_width=1.4, peer_group='tracks', parent=parent, box_name=f'{prefix}_card')
    hdr = svg.rect(x + 2, y + 2, w - 4, 28, rx=5, fill=tint, stroke='none', parent=card, box_name=f'{prefix}_hdr')
    svg.line(x + 2, y + 30, x + w - 2, y + 30, stroke=accent, stroke_width=0.9)
    svg.text(x + 12, y + 20, title, size=11.4, bold=True, fill=accent, box=hdr)

    # Mini reserve trajectory plot (R = 0..6, t = 0..3)
    px0 = x + 44
    px1 = x + w - 22
    py_top = y + 44   # R = 6
    py_bot = y + 128  # R = 0
    step_y = (py_bot - py_top) / 6.0  # 14 px per reserve unit

    def ry(r_val: float) -> float:
        return py_bot - r_val * step_y

    # Subtle gridlines at R = 0, 2, 4, 6 and floor = 1
    for rv in (0, 2, 4, 6):
        gy = ry(rv)
        svg.line(px0, gy, px1, gy, stroke=BORDER if rv > 0 else MUTED, stroke_width=0.8 if rv > 0 else 1.2)
        svg.text(px0 - 8, gy + 4, str(rv), size=10.5, anchor='end', fill=MUTED, box=card, pad_x=4)

    # Floor = 1 dashed green reference line
    y_floor = ry(1)
    svg.line(px0, y_floor, px1, y_floor, stroke=SAGE, stroke_width=1.1, dash='4 3')
    svg.text(px0 + 4, y_floor + 11, floor_lbl, size=10.5, fill=SAGE, box=card, text_group=f'{prefix}_plot')

    # Y axis
    svg.line(px0, py_top - 4, px0, py_bot, stroke=MUTED, stroke_width=1.2)
    svg.text(px0 - 24, py_top + 4, 'R', size=10.8, bold=True, anchor='middle', fill=MUTED, box=card, pad_x=4)

    # X positions for t=0, 1, 2, 3 (and extension on safe side)
    xs = [px0 + 26, px0 + 148, px0 + 270, px0 + 392]
    if is_safe:
        vals = [6, 4, 2, 2]
        pts = [(xs[i], ry(vals[i])) for i in range(4)]
        # Drain segment t=0..1 (muted/crimson), switch segment t=1..2 (ink/sage), safe hold t=2..3+ (sage)
        svg.line(pts[0][0], pts[0][1], pts[1][0], pts[1][1], stroke=CRIMSON, stroke_width=2.6)
        svg.line(pts[1][0], pts[1][1], pts[2][0], pts[2][1], stroke=INK, stroke_width=2.6, dash='5 3')
        svg.line(pts[2][0], pts[2][1], xs[3] + 42, pts[3][1], stroke=SAGE, stroke_width=3.0, marker_end='arrow-sage')

        # Nodes
        svg.circle(pts[0][0], pts[0][1], 4.5, fill=MUTED, stroke=WHITE, stroke_width=1.3)
        svg.circle(pts[1][0], pts[1][1], 6.0, fill=CRIMSON, stroke=WHITE, stroke_width=1.5)
        svg.circle(pts[2][0], pts[2][1], 5.0, fill=SAGE, stroke=WHITE, stroke_width=1.4)
        svg.circle(pts[3][0], pts[3][1], 5.0, fill=SAGE, stroke=WHITE, stroke_width=1.4)

        # Callouts
        svg.text(pts[1][0] + 10, pts[1][1] - 12, callout_mid, size=10.8, bold=True, fill=CRIMSON, box=card, text_group=f'{prefix}_plot')
        svg.text(pts[2][0] + 6, pts[2][1] - 12, callout_end, size=10.8, bold=True, fill=SAGE, box=card, text_group=f'{prefix}_plot')
    else:
        vals = [6, 4, 2, 0]
        pts = [(xs[i], ry(vals[i])) for i in range(4)]
        svg.polyline(pts, stroke=CRIMSON, stroke_width=2.8)
        for i in range(3):
            svg.circle(pts[i][0], pts[i][1], 4.5, fill=CRIMSON, stroke=WHITE, stroke_width=1.3)
        # Bold X marker at collapse (t=3, R=0)
        cx, cy = pts[3]
        svg.circle(cx, cy, 6.5, fill=CRIMSON, stroke=WHITE, stroke_width=1.4)
        svg.line(cx - 3.2, cy - 3.2, cx + 3.2, cy + 3.2, stroke=WHITE, stroke_width=1.8)
        svg.line(cx - 3.2, cy + 3.2, cx + 3.2, cy - 3.2, stroke=WHITE, stroke_width=1.8)

        # Callouts (placed cleanly in open space above the descent with a leader arrow to R=0)
        svg.text(pts[1][0] + 12, pts[0][1] + 6, callout_mid, size=10.8, bold=True, fill=MUTED, box=card, text_group=f'{prefix}_plot')
        svg.text(px1 - 2, ry(2.7), callout_end, size=10.8, bold=True, anchor='end', fill=CRIMSON, box=card, text_group=f'{prefix}_plot')
        svg.line(cx, ry(2.2), cx, cy - 9, stroke=CRIMSON, stroke_width=1.2, dash='3 2', marker_end='arrow-crimson')

    # 4-step strip below the chart
    sy = y + 142
    sh = 56
    sgap = 6
    sw = (w - 20 - 3 * sgap) / 4
    for idx, (t_lbl, r_lbl, d_lbl) in enumerate(steps):
        sx = x + 10 + idx * (sw + sgap)
        highlight = (is_safe and idx >= 2) or (not is_safe and idx == 3)
        trigger = is_safe and idx == 1
        bfill = SAGE_TINT if (is_safe and idx >= 2) else (CRIMSON_TINT if (trigger or (not is_safe and idx == 3)) else SAND_ALT)
        bstroke = SAGE if (is_safe and idx >= 2) else (CRIMSON if (trigger or (not is_safe and idx == 3)) else BORDER)
        sb = svg.rect(sx, sy, sw, sh, rx=5, fill=bfill, stroke=bstroke, stroke_width=1.2 if (highlight or trigger) else 0.9, peer_group=f'{prefix}_steps', parent=card, box_name=f'{prefix}_s{idx}')
        svg.text(sx + sw / 2, sy + 16, t_lbl, size=10.8, bold=True, anchor='middle', fill=bstroke if (highlight or trigger) else INK, box=sb, pad_x=4)
        svg.text(sx + sw / 2, sy + 33, r_lbl, size=10.6, bold=highlight or trigger, anchor='middle', fill=INK, box=sb, pad_x=4)
        svg.text(sx + sw / 2, sy + 49, d_lbl, size=10.5, anchor='middle', fill=MUTED, box=sb, pad_x=4)


def build_svg(lang: str) -> str:
    s = SPEC[lang]
    svg = SvgBuilder(W, lang, s['title'], s['desc'], id_prefix='seamloop')
    mx = 24
    inner_w = W - 2 * mx

    # Header
    svg.text(mx, 34, s['title'], size=20.0, bold=True, fill=INK)
    svg.text(mx, 55, s['subtitle'], size=11.8, fill=MUTED)

    # TOP HALF: Five Checked Bridges on One Indistinguishability Bus
    top_y = 68
    top_h = 294
    top_box = svg.rect(mx, top_y, inner_w, top_h, rx=8, fill=SAND, stroke=BORDER, stroke_width=1.2, peer_group='halves', box_name='top_half')
    svg.text(mx + 14, top_y + 21, s['top_head'], size=11.8, bold=True, fill=INK, box=top_box)

    # Central Bus bar
    bus_pad = 14
    bus_x = mx + bus_pad
    bus_w = inner_w - 2 * bus_pad
    bus_y = top_y + 30
    bus_h = 46
    bus_box = svg.rect(bus_x, bus_y, bus_w, bus_h, rx=6, fill=WHITE, stroke=INK, stroke_width=1.6, parent=top_box, box_name='indist_bus')
    svg.text(W / 2, bus_y + 19, s['bus_title'], size=12.6, bold=True, anchor='middle', fill=INK, box=bus_box)
    svg.text(W / 2, bus_y + 37, s['bus_sub'], size=10.8, anchor='middle', fill=MUTED, box=bus_box)

    # 5 Bridge cards dropping from bus
    card_gap = 10
    card_w = (bus_w - 4 * card_gap) / 5
    card_y = bus_y + bus_h + 22
    card_h = 184
    bridge4_cx = 0.0

    for idx, br in enumerate(s['bridges']):
        cx = bus_x + idx * (card_w + card_gap)
        mid_x = cx + card_w / 2
        if idx == 3:
            bridge4_cx = mid_x
        tone = br['tone']
        if tone == 'crimson':
            cfill, cstroke, tag_fill, tag_txt, arr = WHITE, CRIMSON, CRIMSON_TINT, CRIMSON, 'arrow-crimson'
            dash = ''
        elif tone == 'sage':
            cfill, cstroke, tag_fill, tag_txt, arr = WHITE, SAGE, SAGE_TINT, SAGE, 'arrow-sage'
            dash = ''
        elif tone == 'firewall':
            cfill, cstroke, tag_fill, tag_txt, arr = CRIMSON_TINT, CRIMSON, WHITE, CRIMSON, 'arrow-crimson'
            dash = '6 4'
        else:
            cfill, cstroke, tag_fill, tag_txt, arr = WHITE, INK, SAND_ALT, INK, 'arrow-ink'
            dash = ''

        # Arrow from bus down to card
        svg.line(mid_x, bus_y + bus_h, mid_x, card_y - 2, stroke=cstroke, stroke_width=1.5, dash='4 3' if tone == 'firewall' else '', marker_end=arr)

        cb = svg.rect(cx, card_y, card_w, card_h, rx=6, fill=cfill, stroke=cstroke, stroke_width=1.3 if tone != 'ink' else 1.1, dash=dash, peer_group='bridges', parent=top_box, box_name=f'bridge_{idx}')

        # Top seam pill
        pill = svg.rect(cx + 8, card_y + 8, card_w - 16, 20, rx=10, fill=tag_fill, stroke=cstroke, stroke_width=0.8, parent=cb, box_name=f'br_pill_{idx}')
        svg.text(mid_x, card_y + 22, br['tag'], size=10.5, bold=True, anchor='middle', fill=tag_txt, box=pill, pad_x=4)

        # 2-line title
        svg.text(mid_x, card_y + 46, br['title1'], size=11.8, bold=True, anchor='middle', fill=CRIMSON if tone == 'firewall' else INK, box=cb, pad_x=6)
        svg.text(mid_x, card_y + 62, br['title2'], size=11.8, bold=True, anchor='middle', fill=CRIMSON if tone == 'firewall' else INK, box=cb, pad_x=6)
        svg.line(cx + 12, card_y + 70, cx + card_w - 12, card_y + 70, stroke=BORDER, stroke_width=0.8)

        # Body lines
        for li, line in enumerate(br['lines']):
            svg.text(mid_x, card_y + 88 + li * 18, line, size=10.6, anchor='middle', fill=INK if li < 2 else MUTED, box=cb, pad_x=6)

        # Bottom theorem tag
        thm_box = svg.rect(cx + 6, card_y + card_h - 24, card_w - 12, 18, rx=4, fill=SAND_ALT if tone != 'firewall' else WHITE, stroke='none', parent=cb, box_name=f'br_thm_{idx}')
        svg.text(mid_x, card_y + card_h - 11, br['thm'], size=10.5, anchor='middle', fill=MUTED, box=thm_box, pad_x=3)

    # Connector from Bridge 4 down to Bottom Half
    bot_y = top_y + top_h + 18
    svg.line(bridge4_cx, top_y + top_h, bridge4_cx, bot_y - 2, stroke=SAGE, stroke_width=1.8, marker_end='arrow-sage')

    # BOTTOM HALF: Side-by-Side 6-Unit Reserve Witness
    bot_h = 266
    bot_box = svg.rect(mx, bot_y, inner_w, bot_h, rx=8, fill=SAND, stroke=BORDER, stroke_width=1.2, peer_group='halves', box_name='bot_half')
    svg.text(mx + 14, bot_y + 22, s['bot_head'], size=11.8, bold=True, fill=INK, box=bot_box)

    # Plant spec pill aligned on right of header row
    pill_w = 540
    pill_x = mx + inner_w - 14 - pill_w
    plant_pill = svg.rect(pill_x, bot_y + 7, pill_w, 24, rx=12, fill=WHITE, stroke=INK, stroke_width=1.0, parent=bot_box, box_name='plant_pill')
    svg.text(pill_x + pill_w / 2, bot_y + 23, s['plant_pill'], size=10.8, bold=True, anchor='middle', fill=INK, box=plant_pill, pad_x=6)

    # Two tracks side by side
    track_gap = 16
    track_w = (inner_w - 2 * bus_pad - track_gap) / 2
    track_y = bot_y + 40
    track_h = 212

    draw_witness_track(
        svg,
        bus_x,
        track_y,
        track_w,
        track_h,
        is_safe=True,
        title=s['left_title'],
        floor_lbl=s['floor_lbl'],
        steps=s['left_steps'],
        callout_mid=s['left_action'],
        callout_end=s['left_safe'],
        prefix='left',
        parent=bot_box,
    )
    draw_witness_track(
        svg,
        bus_x + track_w + track_gap,
        track_y,
        track_w,
        track_h,
        is_safe=False,
        title=s['right_title'],
        floor_lbl=s['floor_lbl'],
        steps=s['right_steps'],
        callout_mid=s['right_obs'],
        callout_end=s['right_fail'],
        prefix='right',
        parent=bot_box,
    )

    # Footer
    footer_y = bot_y + bot_h + 22
    svg.text(mx, footer_y, s['footer'], size=10.5, fill=MUTED)
    total_height = int(footer_y + 14)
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
                    errors.append(f'out-of-date SVG: {path} (run python3 -B tools/research/seam_loop_diagram.py)')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(rendered, encoding='utf-8')
            print(f'wrote {path.relative_to(ROOT)} ({len(rendered.encode("utf-8"))} bytes)')
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    if check_only:
        print('seam_loop_diagram.py --check: OK (both SVGs match generator)')
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Generate or check bilingual Becoming.SeamLoop SVGs.')
    parser.add_argument('--check', action='store_true', help='verify existing SVGs match deterministic output')
    args = parser.parse_args(argv)
    return check_or_write(args.check)


if __name__ == '__main__':
    raise SystemExit(main())
