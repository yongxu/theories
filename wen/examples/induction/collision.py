"""Infer which simultaneous identifications invalidate a witness.

The learner sees only nonempty menus and their Boolean labels. A menu has
one bit mask per option. Each branch of a word has up to three existential
slots, positive requirements on each slot and a conjunction of prohibitions
against whole groups referring to the same option. Branches are disjoined.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from itertools import combinations, combinations_with_replacement, product

if __package__:
    from .learn import Menu, bits
else:
    from learn import Menu, bits


Group = tuple[int, ...]
Branch = tuple[Menu, tuple[Group, ...]]
Word = tuple[Branch, ...]


def assignments(need, menu):
    for route in product(range(len(menu)), repeat=len(need)):
        if all(menu[i] & mask == mask for i, mask in zip(route, need)):
            yield route


def collision(route):
    """With <= 3 slots there is at most one nontrivial equality class."""
    if not 1 <= len(route) <= 3:
        raise ValueError("expected one to three slots")
    return tuple(i for i, x in enumerate(route) if route.count(x) > 1)


def holds(word: Word, menu: Menu) -> bool:
    """Interpret the actual syntax, including on menus wider than three."""
    return any(all(len({route[i] for i in group}) > 1 for group in bans)
               for need, bans in word for route in assignments(need, menu))


@dataclass(frozen=True)
class Evidence:
    step: int
    refused: Menu
    route: tuple[int, ...]


class Outside(ValueError):
    """Even the strictest branch witnessing this positive implies a refusal."""
    def __init__(self, need, witness):
        self.need, self.witness = need, witness
        super().__init__(f"{need} succeeds but {witness.refused} fails "
                         f"even with separate columns {witness.route}")


def explain(need: Menu, log) -> dict[Group, Evidence]:
    """The weakest prohibitions for this particular seed, with real witnesses."""
    forced = {}
    for step, (menu, yes) in enumerate(log, 1):
        if yes:
            continue
        for route in assignments(need, menu):
            group = collision(route)
            if not group:
                raise Outside(need, Evidence(step, menu, route))
            forced.setdefault(group, Evidence(step, menu, route))
    # If even a pair must be kept apart, a ban on the whole triple adds nothing.
    return {g: forced[g] for g in sorted(forced)
            if not any(set(h) < set(g) for h in forced)}


@dataclass(frozen=True)
class Language:
    tables: tuple[Menu, ...]
    # For each seed and collision, where does at least one such substitution work?
    images: tuple[dict[Group, int], ...]
    below: tuple[int, ...]

    def extent(self, branch):
        need, bans = branch
        result = 0
        for group, mask in self.images[self.tables.index(need)].items():
            if not any(set(g) <= set(group) for g in bans):
                result |= mask
        return result


@cache
def language(n: int) -> Language:
    if type(n) is not int or not 1 <= n <= 3:
        raise ValueError("expected one to three predicates")
    tables = tuple(m for width in (1, 2, 3)
                   for m in combinations_with_replacement(range(1 << n), width))
    images, below = [], [0] * len(tables)
    for i, need in enumerate(tables):
        mapping = {}
        for j, menu in enumerate(tables):
            for route in assignments(need, menu):
                group = collision(route)
                mapping[group] = mapping.get(group, 0) | 1 << j
        images.append(mapping)
        for j in bits(mapping[()]):
            below[j] |= 1 << i
    return Language(tables, tuple(images), tuple(below))


def lesson(n, word):
    """Minimal successes and maximal refusals of a proposed word.

    Computed from its meaning alone, without access to the responder.
    Any one of these answers may be reversed alone in the small-table order.
    """
    s = language(n)
    yes = 0
    for branch in word:
        yes |= s.extent(branch)
    return tuple((m, bool(yes & (1 << i))) for i, m in enumerate(s.tables)
                 if (s.below[i] & yes == 1 << i or s.images[i][()] & ~yes == 1 << i))


def rename(menu, mapping):
    """Apply a row permutation specified by the new one-bit masks."""
    return tuple(sorted(sum(mapping[i] for i in bits(x)) for x in menu))


def compact(n, word, group):
    """The receiver must *already* know invariance under these renamings."""
    examples = set(lesson(n, word))
    group = {tuple(p) for p in group}
    expected = {1 << i for i in range(n)}
    if (not group or any(len(p) != n or set(p) != expected
                         or any(type(x) is not int for x in p) for p in group)
            or any(tuple(p[x.bit_length() - 1] for x in q) not in group
                   for p in group for q in group)):
        raise ValueError("expected a group of row permutations")
    short = set()
    for m, y in examples:
        orbit = {(rename(m, p), y) for p in group}
        if not orbit <= examples:
            raise ValueError("the proposed renaming changes the word")
        short.add(min(orbit))
    return tuple(sorted(short))


class Study:
    """Exact bounds for the supplied language, independent of the guessed word.

    A substitution with no equal slots cannot break *any* prohibition.
    Conversely a branch forbidding all pairs realizes exactly those images.
    Thus the union of these images over successes is itself a possible word,
    and adding any seed not ruled out by a refusal gives another possible word.
    """
    def __init__(self, n, log=()):
        self.space = language(n)
        self.n = n
        self.log = []
        self.yes = self.no = 0
        self.conflict = None
        for menu, answer in log:
            self.hear(menu, answer)

    def _check(self):
        if self.conflict:
            raise self.conflict

    def _index(self, menu):
        if (not 1 <= len(menu) <= 3 or
                any(type(c) is not int or not 0 <= c < 1 << self.n for c in menu)):
            raise ValueError("requires one to three complete n-bit columns")
        return self.space.tables.index(tuple(sorted(menu)))

    def hear(self, menu, answer):
        self._check()
        if type(answer) is not bool:
            raise ValueError("requires a Boolean reply")
        menu = tuple(menu)
        i = self._index(menu)
        self.log.append((menu, answer))
        if answer:
            self.yes |= self.space.images[i][()]
        else:
            self.no |= self.space.below[i]
        if self.yes & self.no:
            try:
                for need, yes in self.log:
                    if yes:
                        explain(need, self.log)
            except Outside as error:
                self.conflict = error
                raise
            raise RuntimeError("missing conflicting observation")

    def predict(self, menu):
        self._check()
        bit = 1 << self._index(menu)
        return True if self.yes & bit else False if self.no & bit else None

    def ask(self) -> Menu | None:
        self._check()
        s = self.space
        left = ((1 << len(s.tables)) - 1) & ~(self.yes | self.no)
        if not left:
            return None

        def score(i):
            positive = (s.images[i][()] & left).bit_count()
            negative = (s.below[i] & left).bit_count()
            return min(positive, negative), positive + negative

        return s.tables[max(bits(left), key=score)]

    def guess(self) -> Word:
        """One consistent conjecture. It may still change on the next reply."""
        self._check()
        s = self.space
        seeds = [s.tables[i] for i in bits(self.yes)
                 if s.below[i] & self.yes == 1 << i]
        branches = [(seed, tuple(explain(seed, self.log))) for seed in seeds]
        # Remove a branch only if the remaining disjunction already covers it.
        extents = {b: s.extent(b) for b in branches}
        for b in reversed(branches.copy()):
            rest = 0
            for other in branches:
                if other != b:
                    rest |= extents[other]
            if not extents[b] & ~rest:
                branches.remove(b)
        return tuple(branches)

    def word(self) -> Word:
        if self.ask() is not None:
            raise ValueError("answers still diverge on a small table")
        return self.guess()


def learn(n, reply, log=()) -> Study:
    study = Study(n, log)
    while (menu := study.ask()) is not None:
        study.hear(menu, reply(menu))
    return study


def guard_questions(study: Study, seed: Menu):
    """Shortest fixed test for changing only one branch's prohibitions.

    Identify equal behaviors before planning. Return an empty set of rivals
    if keeping just this seed is already impossible. At most 3 slots give
    3 pair tests and 1 triple test before taking their conjunctions.
    """
    study._check()
    s = study.space
    seed = s.tables[study._index(seed)]
    slots = range(len(seed))
    groups = [g for k in range(2, len(seed) + 1) for g in combinations(slots, k)]
    variants = {}
    for count in range(len(groups) + 1):
        for bans in combinations(groups, count):
            branch = (seed, bans)
            mask = s.extent(branch)
            if not (study.yes & ~mask or study.no & mask):
                variants.setdefault(mask, branch)
    splits = {}
    for i, m in enumerate(s.tables):
        column = tuple(bool(mask & (1 << i)) for mask in variants)
        if len(set(column)) > 1:
            splits.setdefault(column, m)
    if len(variants) < 2:
        return tuple(variants.values()), ()
    for count in range(1, len(splits) + 1):
        for plan in combinations(splits, count):
            if len(set(zip(*plan))) == len(variants):
                return tuple(variants.values()), tuple(splits[key] for key in plan)
    raise RuntimeError("different truth tables must disagree somewhere")


def loosen(study: Study) -> Menu | None:
    """Try removing a single requirement whose removal the guess rejects."""
    word = study.guess()
    edits = {tuple(sorted(need[:i] + (mask ^ (1 << b),) + need[i+1:]))
             for need, _ in word for i, mask in enumerate(need) for b in bits(mask)}
    return next((m for m in sorted(edits)
                 if study.predict(m) is None and not holds(word, m)), None)


def confirm(study: Study, reply):
    """Check the current conjecture. Discard its schedule on a contrary answer."""
    while study.ask() is not None:
        for m, expected in lesson(study.n, study.guess()):
            if study.predict(m) is None:
                actual = reply(m)
                study.hear(m, actual)
                if actual != expected:
                    break
        else:
            if study.ask() is not None:
                raise RuntimeError("the lesson did not settle the conjecture")
    return study


def audit(study: Study, reply):
    """Independently ask the unobserved tables, including implied answers."""
    study.word()
    seen = {tuple(sorted(m)) for m, _ in study.log}
    for m in study.space.tables:
        if m not in seen:
            study.hear(m, reply(m))
    return study
