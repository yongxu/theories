"""Fitting longer text into the hand-laid diagrams (architecture_map, intuition_diagrams, seam_loop_diagram).

AI-written (30 November 2026, board row NW: no hard limit on how many words a thing needs, Ren's word; at his word
after the first round the diagram boxes take longer text instead of stopping the render, and after the second the
labels inside the plots too).

The three diagrams place every element by hand. A label that fits its room is left exactly as it is, so today's
pictures come out byte for byte as before. A label wider than its room (its box less the padding, or the canvas margin,
and no further than the texts of its group beside it) is fitted in one of three ways, tried in this order:

1. **Wrapped, with room in its own column.** The label is wrapped at words (between characters in Chinese; inside a
   word only where one word is wider than the room) and its extra lines get room by inserting height under its first
   line, only within its column: the largest box holding it that has another box beside it (a panel, a track, a card,
   a law). Inside the column everything below that height moves down and every box spanning it grows. The column's
   neighbours then grow by the same amount at their foot, below everything drawn in them, and everything below the row
   moves down, so the panels of a row stay one height. Room a neighbour was already given at its foot is used first.
   Where the height under the first line would cut a box beside the label inside its column (a row of a grid), the room
   goes in at that box's foot instead.
2. **Wrapped, with room across the picture**, for a label in no column (a title, a pill, a footer): the same insertion
   across the whole width; labels on one row share it.
3. **A key and a legend band.** Where the insertion would cross a drawn curve, polyline, circle or slanted line in the
   column (a label inside a plot), the plot stays rigid: the label is replaced in place by a key (①, ②, … in its own
   style) and its full text, after the same key, is written in a band inserted under the plot's drawing, inside the
   plot's box, where nothing is drawn across; the band grows with the wrapped text and the column grows as in 1. The
   keyed labels of one plot share its band, one entry each.

Every insertion keeps the order of heights within what it moves, so boxes and texts that did not overlap still do not;
nothing is cut, dropped or made smaller. `Unfittable` remains only as an assertion for a layout these rules cannot
read (a label in no column whose insertion would cross a curve); none of the three diagrams has one.
"""
from __future__ import annotations

import math
import re


def fnum(x: float) -> str:
    return f'{x:.1f}'.rstrip('0').rstrip('.')


class Unfittable(ValueError):
    """A layout the fitting cannot read: an assertion, not a limit on length."""


class Elem:
    """One SVG element: `kind` (rect, line, text, circle, polyline, path), its geometry `g` (a Box for a rect, the text's
    check list for a text, a dict otherwise) and `fmt`, which writes it from `g`."""

    __slots__ = ('kind', 'g', 'fmt')

    def __init__(self, kind: str, g, fmt) -> None:
        self.kind, self.g, self.fmt = kind, g, fmt

    def render(self) -> str:
        return self.fmt(self.g)


PAIR = re.compile(r'(-?\d+(?:\.\d+)?),(-?\d+(?:\.\d+)?)')
KEYS = '①②③④⑤⑥⑦⑧⑨⑩⑪⑫⑬⑭⑮⑯⑰⑱⑲⑳'
EPS = 0.5


def _points(e: Elem) -> list[tuple[float, float]]:
    """The points that place a non-rect, non-text element."""
    g = e.g
    if e.kind == 'line':
        return [(g['x1'], g['y1']), (g['x2'], g['y2'])]
    if e.kind == 'circle':
        return [(g['cx'] - g['r'], g['cy'] - g['r']), (g['cx'] + g['r'], g['cy'] + g['r'])]
    if e.kind == 'polyline':
        return list(g['points'])
    if e.kind == 'path':
        return [(float(m.group(1)), float(m.group(2))) for m in PAIR.finditer(g['d'])]
    return []


def _rigid(e: Elem) -> bool:
    """A drawn shape that an insertion across it would distort: everything but rects, texts and vertical lines."""
    return e.kind in ('circle', 'polyline', 'path') or (e.kind == 'line' and e.g['x1'] != e.g['x2'])


def _zones(elems) -> list[tuple[float, float]]:
    """The heights a drawing occupies: each drawn shape (a curve, a slanted line, a circle), joined with every line and
    shape that overlaps it (its axes, its gridlines, its markers). Room inserted inside a zone would stretch a plot."""
    spans = []
    seeds = []
    for e in elems:
        if e.kind in ('rect', 'text'):
            continue
        ys = [p[1] for p in _points(e)]
        if not ys:
            continue
        span = (min(ys), max(ys))
        spans.append(span)
        if _rigid(e) and span[1] > span[0]:
            seeds.append(span)
    zones = []
    for top, bot in seeds:
        changed = True
        while changed:
            changed = False
            for lo, hi in spans:
                if lo < bot and hi > top and (lo < top or hi > bot):
                    top, bot, changed = min(top, lo), max(bot, hi), True
        zones.append((top, bot))
    return zones


def _inside_zone(zones, y: float) -> bool:
    return any(top < y < bot for top, bot in zones)


def _shift(e: Elem, y0: float, dy: float, keep=None) -> None:
    """Move the points of `e` below `y0` down by `dy`; with `keep`, only the points `keep(x, y)` accepts."""
    ok = (lambda px, py: py > y0) if keep is None else (lambda px, py: py > y0 and keep(px, py))
    g = e.g
    if e.kind == 'line':
        for kx, ky in (('x1', 'y1'), ('x2', 'y2')):
            if ok(g[kx], g[ky]):
                g[ky] += dy
    elif e.kind == 'circle':
        if ok(g['cx'], g['cy']):
            g['cy'] += dy
    elif e.kind == 'polyline':
        g['points'] = [(px, py + dy if ok(px, py) else py) for px, py in g['points']]
    elif e.kind == 'path':
        def move(m):
            px, py = float(m.group(1)), float(m.group(2))
            return f'{m.group(1)},{fnum(py + dy)}' if ok(px, py) else m.group(0)
        g['d'] = PAIR.sub(move, g['d'])


def _shift_box(b, y0: float, dy: float) -> bool:
    """Move a box below `y0` down, or grow one that spans it; True where it grew."""
    if b.y > y0:
        b.y += dy
    elif b.y + b.h > y0:
        b.h += dy
        return True
    return False


def _contains(outer, inner, eps: float = 0.01) -> bool:
    return (outer.x <= inner.x + eps and outer.y <= inner.y + eps
            and outer.x + outer.w >= inner.x + inner.w - eps and outer.y + outer.h >= inner.y + inner.h - eps)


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


def _extent(c, text_width) -> tuple[float, float]:
    """A text's left and right, as the builders' checks reckon them."""
    tw = text_width(c[0], c[4], c[5])
    x, anchor = c[1], c[3]
    return (x, x + tw) if anchor == 'start' else (x - tw / 2, x + tw / 2) if anchor == 'middle' else (x - tw, x)


def room(check, width: float, checks=(), text_width=None, boxes=()) -> float:
    """The width a text has: inside its box less the padding, or inside the canvas's 12-pixel margin; and no further
    than the texts and the boxes beside it on its line (a score beside a row's label, a display beside a plot's label),
    other than the boxes that hold it."""
    _, x, y, anchor, size, _, box, pad_x = check[:8]
    lo, hi = (box.x + pad_x, box.x + box.w - pad_x) if box is not None else (12.0, width - 12.0)
    top, bot = y - size * 0.85, y + size * 0.2

    def limit(left, right, gap):
        nonlocal lo, hi
        if right <= x + EPS:
            lo = max(lo, right + gap)
        elif left >= x - EPS:
            hi = min(hi, left - gap)
    if text_width is not None:
        for c in checks:
            if c is check or c[2] - c[4] * 0.85 >= bot - EPS or top >= c[2] + c[4] * 0.2 - EPS:
                continue  # itself, or not on the same line
            if box is not None and not (box.x - EPS <= c[1] <= box.x + box.w + EPS and box.y <= c[2] <= box.y + box.h):
                continue  # a text outside its box is not beside it
            left, right = _extent(c, text_width)
            # a neighbour that reaches toward it is held to half the way between them (it may itself be too long yet)
            mid = (x + c[1]) / 2
            if c[1] > x and c[3] != 'start':
                left = max(left, mid)
            elif c[1] < x and c[3] != 'end':
                right = min(right, mid)
            limit(left, right, -EPS)
    for b in boxes:
        if b is box or b.y >= bot - EPS or top >= b.y + b.h - EPS:
            continue  # its own box, or a box not on its line
        if box is not None and not _contains(box, b, EPS):
            continue
        if b.x <= x <= b.x + b.w:  # a box drawn under it inside its own (a zone, a pad): it stays within
            lo, hi = max(lo, b.x + 2.0), min(hi, b.x + b.w - 2.0)
        else:
            limit(b.x, b.x + b.w, 2.0)
    if anchor == 'start':
        return hi - x
    if anchor == 'middle':
        return 2 * min(x - lo, hi - x)
    return x - lo


class _Fitter:
    def __init__(self, svg, total_height: float, text_width) -> None:
        self.svg, self.total, self.text_width = svg, total_height, text_width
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
        self.boxes = boxes
        # small marks that frame nothing (a bar of a score, a pad under a glyph) move whole and are never stretched
        framing = {id(c[6]) for c in svg.text_checks if c[6] is not None}
        framing |= {id(b) for items in svg.peer_groups.values() for _, b in items}
        framing |= {id(b) for _, ch, pa in svg.parent_checks for b in (ch, pa)}
        self.marks = {k for k, b in boxes.items() if k not in framing and b.h <= 20.0}
        self.rows: list[list] = []  # [insertion point, room inserted there, its column or None]
        self.slack: dict[int, float] = {}  # room a column was given at its foot by a neighbour's growth
        self.bands: dict[int, dict] = {}  # a plot's legend band: its keyed entries
        self.grown = False

    # --- where a label stands -------------------------------------------------------------------------------------
    def column(self, box):
        """The largest box holding `box` that has another box beside it (apart in x, level in y), or None."""
        if box is None:
            return None
        best = None
        for b in self.boxes.values():
            if not _contains(b, box):
                continue
            beside = any(o is not b and (o.x >= b.x + b.w - EPS or o.x + o.w <= b.x + EPS)
                         and o.y < b.y + b.h - EPS and b.y < o.y + o.h - EPS and o.h > 0.25 * b.h
                         and not _contains(o, b) for o in self.boxes.values())
            if beside and (best is None or b.w * b.h > best.w * best.h):
                best = b
        return best

    def host(self, box, col):
        """The plot a label stands in: the largest box holding it inside its column, or the column itself."""
        best = col
        for b in self.boxes.values():
            if b is not col and _contains(b, box) and _contains(col, b) and (best is col or b.w * b.h > best.w * best.h):
                best = b
        return best

    def point(self, check, y0: float) -> float:
        """Just under the first line (`y0`), or lower, at the foot of a box beside the label that `y0` would cut (a row
        of a grid beside it), while still inside the label's own box and with nothing else of that box between."""
        own = check[6]
        if own is None:
            return y0
        foot = own.y + own.h
        at = y0
        for _ in range(len(self.boxes)):
            cut = [b for b in self.boxes.values() if b.y < at < b.y + b.h and b is not own and not _contains(b, own)
                   and b.y + b.h < foot - 1.0]
            if not cut:
                break
            at = max(b.y + b.h for b in cut)
        if at == y0 or at >= foot - 1.0:
            return y0
        lo, hi = own.x, own.x + own.w
        for c in self.svg.text_checks:
            if c is not check and y0 < c[2] <= at + c[4] * 0.85 and lo <= c[1] <= hi:
                return y0
        for b in self.boxes.values():
            if b is not own and _contains(own, b) and y0 < b.y + b.h and b.y < at:
                return y0
        return at

    def _move(self, b, y: float, dy: float) -> bool:
        if id(b) in self.marks:
            if b.y + b.h / 2 > y:
                b.y += dy
            return False
        return _shift_box(b, y, dy)

    # --- inserting room ---------------------------------------------------------------------------------------------
    def _in_col(self, col):
        lo, hi, top, foot = col.x - EPS, col.x + col.w + EPS, col.y - EPS, col.y + col.h - EPS
        return lambda px, py: lo <= px <= hi and top <= py < foot

    def column_safe(self, col, y: float) -> bool:
        """Room at `y` in `col` stretches no drawing: `y` lies in no drawing's zone inside the column, no shape reaches
        both into the column below `y` and out of it, and the column's foot lies in no drawing's zone outside it."""
        inside = self._in_col(col)
        foot = col.y + col.h - 1.0
        within, without = [], []
        for e in self.svg.elements:
            if e.kind in ('rect', 'text'):
                continue
            pts = _points(e)
            ins = [inside(px, py) for px, py in pts]
            if all(ins):
                within.append(e)
            elif any(i and py > y for i, (px, py) in zip(ins, pts)):
                return False  # a shape reaching from below the insertion out of the column
            else:
                without.append(e)
        return not _inside_zone(_zones(within), y) and not _inside_zone(_zones(without), foot)

    def insert_column(self, col, y: float, dy: float) -> None:
        """`dy` of room at `y` inside `col`; its neighbours grow at their foot and what lies below moves down."""
        inside = self._in_col(col)
        foot_before = col.y + col.h
        use = min(self.slack.get(id(col), 0.0), dy)
        extra = dy - use
        y_f = foot_before - 1.0
        for e in self.svg.elements:
            if e.kind in ('rect', 'text'):
                continue
            pts = _points(e)
            if pts and all(inside(px, py) for px, py in pts):
                _shift(e, y, dy)
            elif extra:
                _shift(e, y_f, extra, keep=lambda px, py: not inside(px, py))
        for b in self.boxes.values():
            if b is col:
                continue
            if _contains(col, b, EPS):
                self._move(b, y, dy)
            elif extra and self._move(b, y_f, extra):
                self.slack[id(b)] = self.slack.get(id(b), 0.0) + extra
        for c in self.svg.text_checks:
            if inside(c[1], c[2]):
                if c[2] > y:
                    c[2] += dy
            elif extra and c[2] > y_f:
                c[2] += extra
        col.h += extra  # the column holds its own room: what its foot had to spare, and the rest
        if use:
            self.slack[id(col)] -= use
        for rw in self.rows:
            if rw[2] is col and rw[0] > y:
                rw[0] += dy
            elif rw[2] is not col and rw[0] > y_f:
                rw[0] += extra
        if self.total > y_f:
            self.total += extra
        self.grown = True

    def global_safe(self, y: float) -> bool:
        return not _inside_zone(_zones(self.svg.elements), y)

    def insert_global(self, y: float, dy: float) -> None:
        for e in self.svg.elements:
            if e.kind not in ('rect', 'text'):
                _shift(e, y, dy)
        for b in self.boxes.values():
            self._move(b, y, dy)
        for c in self.svg.text_checks:
            if c[2] > y:
                c[2] += dy
        for rw in self.rows:
            if rw[0] > y:
                rw[0] += dy
        if self.total > y:
            self.total += dy
        self.grown = True

    # --- the three ways ----------------------------------------------------------------------------------------------
    def replace(self, check, new_checks, fmts=None) -> int:
        """Put `new_checks` (and their text elements) where `check` stood; return how many."""
        svg = self.svg
        i = next(k for k, c in enumerate(svg.text_checks) if c is check)
        at = next(k for k, e in enumerate(svg.elements) if e.kind == 'text' and e.g is check)
        fmt = svg.elements[at].fmt
        svg.text_checks[i:i + 1] = new_checks
        svg.elements[at:at + 1] = [Elem('text', c, (fmts or {}).get(id(c), fmt)) for c in new_checks]
        return len(new_checks)

    def lines_of(self, check, lines, y: float, lh: float):
        out = []
        for n, line in enumerate(lines):
            c = list(check)
            c[0], c[2] = line, y + n * lh
            out.append(c)
        return out

    def wrap_in_place(self, check, lines) -> bool:
        y, size = check[2], check[4]
        y0, lh = y + size * 0.2, round(size * 1.3, 1)
        need = lh * (len(lines) - 1)
        at = self.point(check, y0)
        col = self.column(check[6])
        # labels on one line share the room inserted under it: each adds only what it needs beyond what is there
        # (a label on that line: its first line stands above the room, so the room did not move it)
        row = next((rw for rw in self.rows if rw[2] is col and y <= rw[0] + EPS and at > rw[0] - size * 0.9), None)
        have = row[1] - (at - row[0]) if row else 0.0  # a label a little lower on the line has that much less
        if row and have < 0:
            have = 0.0
        dy = max(0.0, need - have)
        if dy:
            y_ins = row[0] + row[1] if row else at
            if col is not None:
                if not self.column_safe(col, y_ins):
                    return False
                self.insert_column(col, y_ins, dy)
            else:
                if not self.global_safe(y_ins):
                    return False
                self.insert_global(y_ins, dy)
            if row:
                row[1] += dy
            else:
                self.rows.append([at, dy, col])
        self.replace(check, self.lines_of(check, lines, y, lh))
        return True

    def zone_foot(self, host, check) -> float:
        """The foot of what is drawn in `host` around the label: start from the label and close over every element of
        the host (bar the host and the boxes that hold the label) that overlaps the heights gathered so far."""
        top, bot = check[2] - check[4] * 0.85, check[2] + check[4] * 0.2
        items = []
        for e in self.svg.elements:
            if e.kind == 'rect':
                b = e.g
                if b is host or _contains(b, host) or not _contains(host, b, EPS):
                    continue
                items.append((b.y, b.y + b.h))
            elif e.kind == 'text':
                c = e.g
                if c is check or not (host.x - EPS <= c[1] <= host.x + host.w + EPS and host.y <= c[2] <= host.y + host.h):
                    continue
                items.append((c[2] - c[4] * 0.85, c[2] + c[4] * 0.5))  # the lines of one wrapped text touch
            else:
                pts = _points(e)
                if pts and all(host.x - EPS <= px <= host.x + host.w + EPS and host.y - EPS <= py <= host.y + host.h + EPS
                               for px, py in pts):
                    ys = [p[1] for p in pts]
                    items.append((min(ys), max(ys)))
        changed = True
        while changed:
            changed = False
            for lo, hi in items:
                if lo < bot and hi > top and (lo < top or hi > bot):
                    top, bot, changed = min(top, lo), max(bot, hi), True
        return bot

    def key_and_band(self, check) -> None:
        own = check[6]
        col = self.column(own)
        host = self.host(own, col) if col is not None else own
        if host is None:
            raise Unfittable(f'{check[0]!r}: a label in no box sits across a drawn shape')
        band = self.bands.setdefault(id(host), {'entries': []})
        key = KEYS[len(band['entries'])] if len(band['entries']) < len(KEYS) else f'({len(band["entries"]) + 1})'
        full = check[0]
        size, pad = check[4], max(check[7], 8.0)
        entry = list(check)
        entry[1], entry[3], entry[6], entry[7] = host.x + pad, 'start', host, pad
        entry[0] = f'{key} {full}'
        width = lambda t: self.text_width(t, size, check[5])  # noqa: E731
        lh = round(size * 1.3, 1)
        if band['entries']:
            last = band['entries'][-1]
            y = last[2] + last[4] * 0.25 + 1.0
            first = y + size * 0.95
            pad_dy = size * 1.2 + 1.0
        else:
            y = self.zone_foot(host, check) + 1.0
            first = y + 3.0 + size * 0.85
            pad_dy = size * 1.05 + 6.0
        entry[2] = first  # its room is reckoned on its own line in the band
        above = [b for b in self.boxes.values() if b.y < y]  # what lies below the band moves down out of its way
        lines = wrap(entry[0], room(entry, self.svg.width, (), None, above), width)
        dy = lh * (len(lines) - 1) + pad_dy
        if col is not None and self.column_safe(col, y):
            self.insert_column(col, y, dy)
        elif col is None and self.global_safe(y):
            self.insert_global(y, dy)
        else:
            raise Unfittable(f'{full!r}: no height under its plot is free of drawn shapes')
        check[0] = key
        new = self.lines_of(entry, lines, first, lh)
        old = next(e for e in self.svg.elements if e.kind == 'text' and e.g is check)
        anchor = check[3]
        fmt = (lambda c, f=old.fmt, a=anchor: f(c).replace(f'text-anchor="{a}"', 'text-anchor="start"', 1))
        at = next(k for k, e in enumerate(self.svg.elements) if e is old)
        self.svg.elements[at + 1:at + 1] = [Elem('text', c, fmt) for c in new]
        i = next(k for k, c in enumerate(self.svg.text_checks) if c is check)
        self.svg.text_checks[i + 1:i + 1] = new
        band['entries'].append(new[-1])


def fit(svg, total_height: float, text_width) -> float:
    """Fit every text of `svg` (a builder with `elements`, `text_checks`, `width`, `peer_groups`, `parent_checks`) that
    is wider than its room, by the three ways of the module's account; return the canvas height. `text_width(body,
    size, bold)` is the builder's conservative width. A text that fits is not touched."""
    f = _Fitter(svg, total_height, text_width)
    # Top to bottom: room a label takes moves every label below it down, so no later insertion falls between the lines
    # of one already wrapped.
    done: set[int] = set()
    while True:
        left = [c for c in svg.text_checks if id(c) not in done]
        if not left:
            break
        check = min(left, key=lambda c: (c[2], c[1]))
        before = {id(c) for c in svg.text_checks}
        done.add(id(check))
        body, size, bold = check[0], check[4], check[5]
        width = lambda t: text_width(t, size, bold)  # noqa: E731
        r = room(check, svg.width, svg.text_checks, text_width, f.boxes.values())
        if width(body) <= r + EPS:
            continue
        lines = wrap(body, r, width)
        if len(lines) == 1 and len(body) == 1:
            continue  # one glyph wider than its room: nothing to wrap or key; the builder's check reports it
        if not (len(lines) > 1 and f.wrap_in_place(check, lines)):
            f.key_and_band(check)
        done.update(id(c) for c in svg.text_checks if id(c) not in before)
    return math.ceil(f.total) if f.grown else f.total
