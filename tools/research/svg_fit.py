"""Fitting longer text into the hand-laid diagrams (architecture_map, intuition_diagrams, seam_loop_diagram).

AI-written (30 November 2026, board row NW: no hard limit on how many words a thing needs, Ren's word; at his word
after the first round, the diagram boxes take longer text instead of stopping the render).

The three diagrams place every element by hand. A label wider than the room it has is wrapped at words (at characters
in Chinese, and inside a word only where one word is wider than the room), never cut, and its extra lines get room by
inserting vertical space just below its first line: every element below that height moves down by the same amount,
every box that spans it grows, and the canvas grows with it. Such an insertion keeps the order of all heights, so boxes
and texts that did not overlap still do not; widths and horizontal positions never change. A label that fits is left as
it is, so today's pictures come out byte for byte as before. Where the height under the first line would cut a box in
another column (a row of a grid beside it), the room goes in at that box's foot instead, while still inside the label's
own box; labels side by side on one row share the room inserted under it.

An insertion would stretch a drawn curve, polyline, circle or slanted line that crosses the inserted height (the plots
inside the panels). There the label is not wrapped and `Unfittable` is raised, naming the label: such a label must be
placed by hand. Headers, captions, cards, rows and footers have nothing drawn across them and take any length.
"""
from __future__ import annotations

import math
import re


def fnum(x: float) -> str:
    return f'{x:.1f}'.rstrip('0').rstrip('.')


class Unfittable(ValueError):
    """A label too wide for its room where inserting space would stretch a drawn curve."""


class Elem:
    """One SVG element: `kind` (rect, line, text, circle, polyline, path), its geometry `g` (a Box for a rect, the text's
    check list for a text, a dict otherwise) and `fmt`, which writes it from `g`."""

    __slots__ = ('kind', 'g', 'fmt')

    def __init__(self, kind: str, g, fmt) -> None:
        self.kind, self.g, self.fmt = kind, g, fmt

    def render(self) -> str:
        return self.fmt(self.g)


PAIR = re.compile(r'(-?\d+(?:\.\d+)?),(-?\d+(?:\.\d+)?)')


def _path_ys(d: str) -> list[float]:
    return [float(m.group(2)) for m in PAIR.finditer(d)]


def _span(e: Elem) -> tuple[float, float] | None:
    """The heights a rigid element covers, or None for an element that may stretch (rects, texts, vertical lines)."""
    g = e.g
    if e.kind == 'line':
        return None if g['x1'] == g['x2'] else (min(g['y1'], g['y2']), max(g['y1'], g['y2']))
    if e.kind == 'circle':
        return g['cy'] - g['r'], g['cy'] + g['r']
    if e.kind == 'polyline':
        ys = [p[1] for p in g['points']]
        return min(ys), max(ys)
    if e.kind == 'path':
        ys = _path_ys(g['d'])
        return (min(ys), max(ys)) if ys else None
    return None


def _shift(e: Elem, y0: float, dy: float) -> None:
    g = e.g
    if e.kind == 'line':
        for k in ('y1', 'y2'):
            if g[k] > y0:
                g[k] += dy
    elif e.kind == 'circle':
        if g['cy'] > y0:
            g['cy'] += dy
    elif e.kind == 'polyline':
        g['points'] = [(px, py + dy if py > y0 else py) for px, py in g['points']]
    elif e.kind == 'path':
        g['d'] = PAIR.sub(lambda m: m.group(0) if float(m.group(2)) <= y0 else f'{m.group(1)},{fnum(float(m.group(2)) + dy)}', g['d'])


def _shift_box(b, y0: float, dy: float) -> None:
    if b.y > y0:
        b.y += dy
    elif b.y + b.h > y0:
        b.h += dy


TOKEN = re.compile(r'\s+|[⺀-\U0002ffff]|[^\s⺀-\U0002ffff]+')


def wrap(body: str, room: float, width) -> list[str]:
    """`body` in lines no wider than `room` by `width(text)`: broken at spaces, between Chinese characters, and inside a
    word only where the word alone is wider than the room. The lines joined (with a space where the text had one) are
    the text; nothing is dropped."""
    lines: list[str] = []
    cur, space = '', False
    for tok in TOKEN.findall(body):
        if tok.isspace():
            space = bool(cur)
            continue
        cand = cur + (' ' if space else '') + tok
        if width(cand) <= room or not cur:
            cur = cand
        else:
            lines.append(cur)
            cur = tok
        space = False
        while width(cur) > room and len(cur) > 1:  # one word wider than the room: break it by characters
            k = len(cur) - 1
            while k > 1 and width(cur[:k]) > room:
                k -= 1
            lines.append(cur[:k])
            cur = cur[k:]
    if cur or not lines:
        lines.append(cur)
    return lines


def room(check, width: float) -> float:
    """The width a text has: inside its box less the padding, or inside the canvas's 12-pixel margin."""
    _, x, _, anchor, _, _, box, pad_x = check[:8]
    lo, hi = (box.x + pad_x, box.x + box.w - pad_x) if box is not None else (12.0, width - 12.0)
    if anchor == 'start':
        return hi - x
    if anchor == 'middle':
        return 2 * min(x - lo, hi - x)
    return x - lo


def _contains(outer, inner, eps: float = 0.01) -> bool:
    return (outer.x <= inner.x + eps and outer.y <= inner.y + eps
            and outer.x + outer.w >= inner.x + inner.w - eps and outer.y + outer.h >= inner.y + inner.h - eps)


def _point(svg, boxes, check, y0: float) -> float:
    """Where to insert room for `check`'s extra lines: just under its first line (`y0`), or lower, at the foot of a box
    in another column that `y0` would cut (a row of a grid beside it), so that box keeps its shape. Lower only while it
    stays inside the text's own box and nothing else in that box lies between the two heights; otherwise `y0`."""
    own = check[6]
    if own is None:
        return y0
    foot = own.y + own.h
    at = y0
    for _ in range(len(boxes)):
        cut = [b for b in boxes.values() if b.y < at < b.y + b.h and b is not own and not _contains(b, own)
               and b.y + b.h < foot - 1.0]
        if not cut:
            break
        at = max(b.y + b.h for b in cut)
    if at == y0 or at >= foot - 1.0:
        return y0
    lo, hi = own.x, own.x + own.w
    for c in svg.text_checks:
        if c is not check and y0 < c[2] <= at + c[4] * 0.85 and lo <= c[1] <= hi:
            return y0
    for b in boxes.values():
        if b is not own and _contains(own, b) and y0 < b.y + b.h and b.y < at:
            return y0
    return at


def fit(svg, total_height: float, text_width) -> float:
    """Wrap every text of `svg` (a builder with `elements`, `text_checks`, `width`, `peer_groups`, `parent_checks`) that
    is wider than its room, inserting the room its extra lines need; return the canvas height. `text_width(body, size,
    bold)` is the builder's conservative width. A text that fits is not touched. Texts side by side on one row share the
    room inserted under that row: each adds only what it needs beyond what is already there."""
    boxes = {}
    for e in svg.elements:
        if e.kind == 'rect':
            boxes[id(e.g)] = e.g
    for items in svg.peer_groups.values():
        for _, b in items:
            boxes[id(b)] = b
    for _, child, parent in svg.parent_checks:
        boxes[id(child)], boxes[id(parent)] = child, parent
    for c in svg.text_checks:  # a box drawn by no rect (a footer's room) still frames its text
        if c[6] is not None:
            boxes[id(c[6])] = c[6]
    rows: list[list[float]] = []  # [insertion point, room inserted there], in current heights
    grown = False
    i = 0
    while i < len(svg.text_checks):
        check = svg.text_checks[i]
        body, size, bold = check[0], check[4], check[5]
        r = room(check, svg.width)
        width = lambda t: text_width(t, size, bold)  # noqa: E731
        if width(body) <= r + 0.5:
            i += 1
            continue
        lines = wrap(body, r, width)
        if len(lines) == 1:  # one glyph wider than the room: nothing to wrap; the check reports it
            i += 1
            continue
        y = check[2]
        # just under the first line's baseline and still inside its box (the box's check asks for 0.2 of the size)
        y0, lh = y + size * 0.2, round(size * 1.3, 1)
        need = lh * (len(lines) - 1)
        at = _point(svg, boxes, check, y0)
        row = next((rw for rw in rows if abs(rw[0] - at) < 0.01), None)
        have = row[1] if row else 0.0
        dy = max(0.0, need - have)
        y_ins = at + have  # below the room a text beside it already took
        if dy:
            crossing = [e for e in svg.elements if (s := _span(e)) is not None and s[0] < y_ins < s[1]]
            if crossing:
                raise Unfittable(f'{body!r} is wider than its room and sits across a drawn curve or line; place it by hand')
            for e in svg.elements:
                if e.kind != 'rect' and e.kind != 'text':
                    _shift(e, y_ins, dy)
            for b in boxes.values():
                _shift_box(b, y_ins, dy)
            for c in svg.text_checks:
                if c[2] > y_ins:
                    c[2] += dy
            for rw in rows:
                if rw[0] > y_ins:
                    rw[0] += dy
            if total_height > y_ins:
                total_height += dy
            grown = True
            if row:
                row[1] += dy
            else:
                rows.append([at, dy])
        at_elem = next(k for k, e in enumerate(svg.elements) if e.kind == 'text' and e.g is check)
        elem = svg.elements[at_elem]
        new_checks, new_elems = [], []
        for n, line in enumerate(lines):
            c = list(check)
            c[0], c[2] = line, y + n * lh
            new_checks.append(c)
            new_elems.append(Elem('text', c, elem.fmt))
        svg.text_checks[i:i + 1] = new_checks
        svg.elements[at_elem:at_elem + 1] = new_elems
        i += len(new_checks)
    return math.ceil(total_height) if grown else total_height
