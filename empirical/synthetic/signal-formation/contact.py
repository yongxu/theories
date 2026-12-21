"""Two contacts followed by one common result. Synthetic, with no delay overlap.

The first implementation computes local charges with exact rationals. The
finite implementation is an auditor's reduction, also used for comparisons.
Only the auditor ever tries both jobs without changing either worker.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import product
from typing import NamedTuple

from formation import BITS, meet, score

COLD, WARM, HOT = "cold", "warm", "hot"
BANDS = {COLD: (Fraction(0), Fraction("0.2")),
         WARM: (Fraction("0.32"), Fraction("0.544")),
         HOT: (Fraction(1), Fraction("1.6"))}


class Board(NamedTuple):
    table: tuple = (0, 0)
    levels: tuple = (COLD, COLD)


class Material(NamedTuple):
    r: Fraction = Fraction(1, 3)
    threshold: Fraction = Fraction("1.1")
    q: Fraction = Fraction(1, 8)


BLANK = (Board(),) * 2
ZERO = (Board(levels=(Fraction(0),) * 2),) * 2
DEFAULT = ((Material(),) * 2,) * 2


def encounter(pair, job, crossed=False):
    """The bench can cross the wires. Neither worker gets a flag about it."""
    delivered = pair[0].table[job] ^ crossed
    return meet(pair, job, constant=delivered)


def contact(board, route, materials):
    levels = tuple(m.r * z + (i == route)
                   for i, (m, z) in enumerate(zip(materials, board.levels, strict=True)))
    return Board(board.table, levels)


def feedback(v, z, success, m):
    """One cell after withdrawal. No index, job, tray, tool or other level."""
    if not success and z >= m.threshold:
        return 1 - v, m.q * z
    return v, z


def settle(board, success, materials):
    cells = (feedback(v, z, success, m) for v, z, m in
             zip(board.table, board.levels, materials, strict=True))
    return Board(*zip(*cells))


def physical_step(pair, job, crossed=False, materials=DEFAULT):
    tray, _, success = encounter(pair, job, crossed)
    charged = (contact(pair[0], job, materials[0]),
               contact(pair[1], tray, materials[1]))
    return tuple(settle(w, success, ms)
                 for w, ms in zip(charged, materials, strict=True))


def delayed_step(pair, job, crossed=False, *, g):
    """Levels in this version are measured just BEFORE the next contact.

    Use a unit injection, then retain g up to the common receipt. The
    remaining retention to the next contact is (1/3)/g. In particular the
    feedback function gets the actual attenuated level and no address.
    """
    if not Fraction(1, 3) <= g <= 1:
        raise ValueError("the receipt must fall within the period")
    tray, _, ok = encounter(pair, job, crossed)
    material = Material(threshold=Fraction(9, 10))
    def charge(board, route):
        return Board(board.table, tuple(z + (i == route) for i, z in enumerate(board.levels)))
    def receive(board):
        after = [feedback(v, g * z, ok, material)
                 for v, z in zip(board.table, board.levels, strict=True)]
        return Board(tuple(v for v, _ in after), tuple(z * (material.r / g) for _, z in after))
    charged = charge(pair[0], job), charge(pair[1], tray)
    return tuple(map(receive, charged))


def band(z):
    for name, (low, high) in BANDS.items():
        if low <= z <= high:
            return name
    raise ValueError(f"level outside the three bands: {z}")


def abstract(pair):
    return tuple(Board(w.table, tuple(map(band, w.levels))) for w in pair)


def finite_cell(v, level, used, success, *, reset=True, erase_success=False):
    """None withholds feedback. With reset=False a flip leaves q=1."""
    if success and erase_success:
        return v, COLD  # broadcast discharge, including the idle cells
    if not used:
        return v, WARM if level == HOT else COLD
    if success is False and level != COLD:
        return 1 - v, COLD if reset else HOT
    return v, HOT


def step(pair, job, crossed=False, *, cut=None, **rules):
    """Cutting one board's feedback disables its changes from the start."""
    tray, _, success = encounter(pair, job, crossed)
    result = []
    for side, route in enumerate((job, tray)):
        board = pair[side]
        report = None if side == cut else success
        cells = (finite_cell(board.table[i], board.levels[i], i == route,
                             report, **rules) for i in BITS)
        result.append(Board(*zip(*cells)))
    return tuple(result)


class Alternator(NamedTuple):
    """A control using only the parity of past failures to choose a slot."""
    table: tuple = (0, 0)
    slot: int = 0

    def after(self, success):
        if success:
            return self
        table = list(self.table)
        table[self.slot] ^= 1
        return Alternator(tuple(table), 1 - self.slot)


def alternate(pair, job, crossed=False):
    success = encounter(pair, job, crossed)[2]
    return tuple(w.after(success) for w in pair)


def graph(*, reset=True, erase_success=False, cut=None):
    """Normal wires. Keep all edges, shortest prefixes and first-hit edges."""
    paths = {BLANK: ""}
    queue = deque([BLANK])
    edges, first = {}, {}
    while queue:
        pair = queue.popleft()
        edges[pair] = tuple(step(pair, x, reset=reset, erase_success=erase_success,
                                 cut=cut) for x in BITS)
        for x, nxt in enumerate(edges[pair]):
            word = paths[pair] + str(x)
            if nxt not in paths:
                paths[nxt] = word
                queue.append(nxt)
            if score(pair) < 2 and score(nxt) == 2:
                first.setdefault(nxt, word)
    return edges, paths, first


def distances(edges):
    """Minimum number of extra jobs if an auditor chooses the continuation."""
    dist = {p: 0 for p in edges if score(p) == 2}
    while True:
        layer = {p: 1 + min(dist[q] for q in children if q in dist)
                 for p, children in edges.items() if p not in dist
                 and any(q in dist for q in children)}
        if not layer:
            return dist
        dist.update(layer)


def fair_return(edges, root, *, misses_only=False):
    """Shortest closed walk staying imperfect and using both jobs."""
    if score(root) == 2:
        return None
    queue = deque([(root, 0, "")])
    seen = {(root, 0)}
    while queue:
        pair, mask, word = queue.popleft()
        for x, nxt in enumerate(edges[pair]):
            if score(nxt) == 2 or (misses_only and meet(pair, x)[2]):
                continue
            used = mask | (1 << x)
            if nxt == root and used == 3:
                return word + str(x)
            if (nxt, used) not in seen:
                queue.append((nxt, used, word + str(x)))
                seen.add((nxt, used))
    return None


def replay_split(edges):
    """Shortest equal-result histories requiring different tools on one tray."""
    queue = deque([(BLANK, BLANK, "", "")])
    seen = {(BLANK, BLANK)}
    while queue:
        a, b, left, right = queue.popleft()
        for x, y in product(BITS, repeat=2):
            t, u, hit = meet(a, x)
            r, v, ok = meet(b, y)
            if t == r and u != v:
                return left + str(x), right + str(y)
            nxt = edges[a][x], edges[b][y]
            if hit == ok and nxt not in seen:
                queue.append((*nxt, left + str(x), right + str(y)))
                seen.add(nxt)
    return None


if __name__ == "__main__":
    edges, paths, first = graph()
    print("scores", Counter(map(score, edges)), "first hits", list(first.values()))
    print("distance to coordination", Counter(distances(edges).values()))
    for misses_only in (False, True):
        loops = [(prefix, loop) for p, prefix in paths.items()
                 if (loop := fair_return(edges, p, misses_only=misses_only))]
        print("misses only", misses_only, "roots", len(loops),
              "shortest prefix + loop", min(loops, key=lambda w: len(w[0] + w[1])),
              "shortest loop", min(loops, key=lambda w: len(w[1])))
    print("same results and next tray", replay_split(edges))
    for options in (dict(reset=False), dict(erase_success=True),
                    dict(reset=False, erase_success=True), dict(cut=0), dict(cut=1)):
        states, _, hits = graph(**options)
        print(options, "scores", Counter(map(score, states)),
              "shortest hit", min(hits.values(), key=len, default=None))
