"""Infer a positive expression from yes/no answers about anonymous option tables.

A column is the bit mask of input predicates satisfied by one option. The
observer sees whole tables. No candidate formulas or witness groups are inputs.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import Iterable

Menu = tuple[int, ...]
Word = tuple[Menu, ...]


def bits(mask: int):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def covers(table: Menu, need: Menu) -> bool:
    """Each required group has some common witness. Witnesses need not differ."""
    return all(any(col & group == group for col in table) for group in need)


def applies(word: Word, table: Menu) -> bool:
    return any(covers(table, need) for need in word)


def normalized(n: int, columns: Iterable[int]) -> Menu:
    columns = tuple(columns)
    if not columns or any(type(c) is not int or not 0 <= c < 1 << n for c in columns):
        raise ValueError("expected a nonempty table of complete n-bit columns")
    # At least one option is always available. An all-zero table represents
    # the empty list of requirements when used as a generator.
    kept = set(columns) - {0}
    return tuple(c for c in sorted(kept) if not any(c != d and c & d == c for d in kept))


@dataclass(frozen=True)
class Space:
    tables: tuple[Menu, ...]
    below: tuple[int, ...]
    above: tuple[int, ...]

    @property
    def all(self):
        return (1 << len(self.tables)) - 1

    def generators(self, positive: int) -> Word:
        """Keep only minimal positive tables, turning each into a clause."""
        return tuple(self.tables[i] for i in bits(positive)
                     if (self.below[i] & positive) == 1 << i)


@lru_cache(maxsize=4)
def space(n: int) -> Space:
    if type(n) is not int or not 1 <= n <= 4:
        raise ValueError("exhaustive discovery supports 1 to 4 predicate inputs")
    # Enumerate the possible observations, without enumerating programs.
    menus: list[Menu] = [()]
    for mask in range(1, 1 << n):
        menus += [m + (mask,) for m in menus if all(c & mask != c for c in m)]
    tables = tuple(sorted(menus, key=lambda m: (len(m), m)))
    above = [0] * len(tables)
    below = [0] * len(tables)
    for i, need in enumerate(tables):
        for j, offer in enumerate(tables):
            if covers(offer, need):
                above[i] |= 1 << j
                below[j] |= 1 << i
    return Space(tables, tuple(below), tuple(above))


@lru_cache(maxsize=16384)
def _minimax(n: int, left: int) -> tuple[int, int]:
    """Worst remaining depth and next index. Only for n <= 3."""
    if not left:
        return 0, -1
    s = space(n)
    return min((1 + max(_minimax(n, left & ~s.above[i])[0],
                        _minimax(n, left & ~s.below[i])[0]), i) for i in bits(left))


class Conflict(ValueError):
    """Keep the two original observations that contradict preservation."""

    def __init__(self, accepted: Menu, refused: Menu):
        self.accepted, self.refused = accepted, refused
        super().__init__(f"accepted {accepted} but refused covering table {refused}")


class Inquiry:
    """Exact lower and upper bounds in the stated finite order.

    A conflict invalidates this inquiry. To change an answer replay the revised
    history, rather than silently dropping the inconvenient record.
    """
    def __init__(self, n: int):
        self.space = space(n)
        self.n = n
        self.yes = self.no = 0
        self.log: list[tuple[Menu, bool]] = []
        self.conflict: Conflict | None = None

    def _check(self):
        if self.conflict:
            raise self.conflict

    def predict(self, menu: Menu) -> bool | None:
        self._check()
        bit = 1 << self.space.tables.index(normalized(self.n, menu))
        if self.yes & bit:
            return True
        if self.no & bit:
            return False
        return None

    def hear(self, menu: Menu, answer: bool):
        if type(answer) is not bool:
            raise ValueError("missing or partial reply is not a decision")
        menu = tuple(menu)
        old = self.predict(menu)
        if old is not None and answer != old:
            for other, flag in self.log:
                good, bad = (menu, other) if answer else (other, menu)
                if flag != answer and covers(bad, good):
                    self.conflict = Conflict(good, bad)
                    raise self.conflict
            raise RuntimeError("missing source for an implied answer")
        self.log.append((menu, answer))
        i = self.space.tables.index(normalized(self.n, menu))
        if answer:
            self.yes |= self.space.above[i]
        else:
            self.no |= self.space.below[i]

    def copy_probe(self, width: int | None = None) -> tuple[Menu, ...]:
        """Challenge free reuse separately. One versus n indistinguishable options.

        Compare both even if one answer is already implied. This is a
        falsification opportunity, not a completeness test for preservation.
        """
        self._check()
        copies = self.n if width is None else min(width, self.n)
        if copies < 2:
            return ()
        one = ((1 << self.n) - 1,)
        return tuple(m for m in (one, one * copies) if not any(q == m for q, _ in self.log))

    def bounds(self) -> tuple[Word, Word]:
        self._check()
        return (self.space.generators(self.yes),
                self.space.generators(self.space.all ^ self.no))

    def word(self) -> Word:
        self._check()
        if (self.yes | self.no) != self.space.all:
            raise ValueError("underdetermined: inspect bounds() and ask again")
        return self.space.generators(self.yes)

    def ask(self, width: int | None = None, *, fixed: bool = False) -> Menu | None:
        """Choose a still open question. None at a width need not mean unique."""
        self._check()
        s = self.space
        if width is not None and (type(width) is not int or width < 1):
            raise ValueError("at least one option is required")
        left = s.all & ~(self.yes | self.no)
        allowed = [i for i in bits(left) if width is None or len(s.tables[i]) <= width]
        if not allowed:
            return None

        def score(i):
            # Maximize the guaranteed number settled by either answer (greedy).
            up = (s.above[i] & left).bit_count()
            down = (s.below[i] & left).bit_count()
            return min(up, down), up + down

        if fixed:
            i = allowed[0]
        elif self.n <= 3:
            _, i = _minimax(self.n, sum(1 << i for i in allowed))
        else:
            i = max(allowed, key=score)
        return s.tables[i] or (0,)


def transpose(square: Menu) -> Menu:
    """The same incidence matrix with the roles exchanged."""
    return tuple(sum(((col >> j) & 1) << i for i, col in enumerate(square))
                 for j in range(len(square)))


def orient(reply):
    """Three anonymous axes positions per side. Try both readings of the matrix.

    Return surviving readings and the actual questions. False means options
    were columns. True means they were rows. A shared transcript can still
    leave both readings possible.
    """
    from itertools import product

    readings = {False: Inquiry(3), True: Inquiry(3)}
    log, conflicts = [], []
    while readings:
        for flip, study in readings.items():
            menu = study.ask()
            if menu is not None:
                padded = menu + (0,) * (3 - len(menu))
                table = transpose(padded) if flip else padded
                break
        else:
            # Both orientations may be internally decided but disagree on a
            # matrix neither side actually asked about.
            if len(readings) == 1:
                break
            table = next((m for m in product(range(8), repeat=3)
                          if readings[False].predict(m) != readings[True].predict(transpose(m))), None)
            if table is None:
                break
        answer = reply(table)
        log.append((table, answer))
        for flip, study in list(readings.items()):
            try:
                study.hear(transpose(table) if flip else table, answer)
            except Conflict as exc:
                conflicts.append((flip, exc))
                del readings[flip]
    return {flip: s.word() for flip, s in readings.items()}, log, conflicts
