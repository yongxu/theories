"""Infer a positive expression from yes/no answers about anonymous option tables.

A column is the bit mask of input predicates satisfied by one option. The
observer sees whole tables. No candidate formulas or witness groups are inputs.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from typing import Iterable

Menu = tuple[int, ...]
Word = tuple[Menu, ...]


def bits(mask: int):
    if mask < 0:
        raise ValueError("negative mask")
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def covers(table: Menu, need: Menu, *, distinct=False) -> bool:
    """Require distinct option indices only when testing the revised premise."""
    if distinct:
        return any(all(c & g == g for c, g in zip(chosen, need))
                   for chosen in permutations(table, len(need)))
    return all(any(col & group == group for col in table) for group in need)


@dataclass(frozen=True)
class Matching:
    """A distinct witness for every occurrence. Never coerce this to a reusable word."""
    n: int
    choices: Word


def applies(word: Word | Matching, table: Menu) -> bool:
    if isinstance(word, Matching):
        menu = normalized(word.n, table, distinct=True)
        return any(covers(menu, need, distinct=True) for need in word.choices)
    return any(covers(table, need) for need in word)


def normalized(n: int, columns: Iterable[int], *, distinct=False) -> Menu:
    columns = tuple(columns)
    if not columns or any(type(c) is not int or not 0 <= c < 1 << n for c in columns):
        raise ValueError("expected a nonempty table of complete n-bit columns")
    if distinct:
        if len(columns) > 3:
            raise ValueError("revised model requires at most three options")
        return tuple(sorted(columns))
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


@lru_cache(maxsize=7, typed=True)
def space(n: int, *, distinct=False) -> Space:
    if type(n) is not int or not 1 <= n <= 4:
        raise ValueError("exhaustive discovery supports 1 to 4 predicate inputs")
    # Enumerate the possible observations, without enumerating programs.
    if distinct:
        if n > 3:
            raise ValueError("revised model supports at most three positions")
        menus = [m for k in range(1, 4)
                 for m in combinations_with_replacement(range(1 << n), k)]
    else:
        menus = [()]
        for mask in range(1, 1 << n):
            menus += [m + (mask,) for m in menus if all(c & mask != c for c in m)]
    tables = tuple(sorted(menus, key=lambda m: (len(m), m)))
    above = [0] * len(tables)
    below = [0] * len(tables)
    for i, need in enumerate(tables):
        for j, offer in enumerate(tables):
            if covers(offer, need, distinct=distinct):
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
    def __init__(self, n: int, *, distinct=False):
        self.distinct = distinct
        self.space = space(n, distinct=True) if distinct else space(n)
        self.n = n
        self.yes = self.no = 0
        self.log: list[tuple[Menu, bool]] = []
        self.conflict: Conflict | None = None

    def _check(self):
        if self.conflict:
            raise self.conflict

    def predict(self, menu: Menu) -> bool | None:
        self._check()
        bit = 1 << self._index(menu)
        if self.yes & bit:
            return True
        if self.no & bit:
            return False
        return None

    def _index(self, menu):
        return self.space.tables.index(normalized(self.n, menu, distinct=self.distinct))

    def reopen(self) -> Inquiry:
        """Retry the recorded collision with injective substitutions, no new labels."""
        if self.distinct or self.conflict is None:
            raise ValueError("requires a witnessed failure of the reuse assumption")
        revised = Inquiry(self.n, distinct=True)
        for menu, result in self.log:
            revised.hear(menu, result)
        return revised

    def hear(self, menu: Menu, answer: bool):
        if type(answer) is not bool:
            raise ValueError("missing or partial reply is not a decision")
        menu = tuple(menu)
        old = self.predict(menu)
        if old is not None and answer != old:
            for other, flag in self.log:
                good, bad = (menu, other) if answer else (other, menu)
                if flag != answer and covers(bad, good, distinct=self.distinct):
                    self.log.append((menu, answer))
                    self.conflict = Conflict(good, bad)
                    raise self.conflict
            raise RuntimeError("missing source for an implied answer")
        self.log.append((menu, answer))
        i = self._index(menu)
        if answer:
            self.yes |= self.space.above[i]
        else:
            self.no |= self.space.below[i]

    def audit(self) -> tuple[Menu, ...]:
        """Exactly the additional checks needed against injective-only competitors.

        If the old prediction is right, minimal successes and maximal failures
        settle everything. Flipping just one of these answers also preserves
        the weaker order, so no other check can substitute for it.
        """
        if self.distinct or self.n > 3:
            raise ValueError("the reuse audit needs one to three positions")
        word = self.word()
        weaker = Inquiry(self.n, distinct=True)
        for m, result in self.log:
            weaker.hear(m, result)
        s = weaker.space
        positive = sum(1 << i for i, m in enumerate(s.tables) if applies(word, m))
        missing = s.all & ~(weaker.yes | weaker.no)
        return tuple(s.tables[i] for i in bits(missing)
                     if s.below[i] & positive == 1 << i or s.above[i] & ~positive == 1 << i)

    def _read(self, positive):
        choices = self.space.generators(positive)
        return Matching(self.n, choices) if self.distinct else choices

    def bounds(self) -> tuple[Word | Matching, Word | Matching]:
        self._check()
        return self._read(self.yes), self._read(self.space.all ^ self.no)

    def word(self) -> Word | Matching:
        self._check()
        if (self.yes | self.no) != self.space.all:
            raise ValueError("underdetermined: inspect bounds() and ask again")
        return self._read(self.yes)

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
        elif self.n <= 3 and not self.distinct:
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
