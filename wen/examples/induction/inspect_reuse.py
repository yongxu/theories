"""Challenge the old substitution rule with its own consequences.

We supply the two transformations, the responders, and the limit of three
columns. Responses are deterministic and invariant under column permutations.
Only the original Inquiry and its observed answers enter the focused plans.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cache
from itertools import combinations_with_replacement

if __package__:
    from .discover import display, fit, tickets
    from .learn import Inquiry, Menu, bits, normalized
else:
    from discover import display, fit, tickets
    from learn import Inquiry, Menu, bits, normalized


@dataclass(frozen=True)
class Substitution:
    """Each entry gives the zero-based replacement for one required column."""
    step: int
    observed: Menu
    expected: bool
    query: Menu
    route: tuple[int, ...]

    @property
    def direction(self):
        # From a refusal infer another refusal by contraposition.
        return (self.observed, self.query) if self.expected else (self.query, self.observed)

    @property
    def shared(self):
        return len(set(self.route)) < len(self.route)

    @property
    def reordered(self):
        return tuple(sorted(self.route)) != self.route

    @property
    def unused(self):
        return tuple(i for i in range(len(self.direction[1])) if i not in self.route)

    def checks(self, old: Inquiry) -> bool:
        """Replay the stated implication against the raw observation and indices."""
        need, offer = self.direction
        return (1 <= self.step <= len(old.log)
                and old.log[self.step - 1] == (self.observed, self.expected)
                and 1 <= len(self.query) <= 3
                and all(type(c) is int and 0 <= c < 1 << old.n for c in self.query)
                and len(need) == len(self.route)
                and all(type(i) is int and 0 <= i < len(offer) and offer[i] & c == c
                        for c, i in zip(need, self.route))
                and old.predict(self.query) is self.expected)


def consequences(old: Inquiry):
    """Recover a witness for each bit first settled by Inquiry.hear."""
    if old.distinct or old.n > 3 or any(len(m) > 3 for m, _ in old.log):
        raise ValueError("requires an old inquiry of at most three rows and columns")
    old.word()  # Only inspect a finished, consistent run.
    space = old.space
    settled = 0
    for step, (observed, yes) in enumerate(old.log, 1):
        i = space.tables.index(normalized(old.n, observed))
        implied = (space.above if yes else space.below)[i]
        for j in bits(implied & ~settled):
            query = space.tables[j] or (0,)
            need, offer = (observed, query) if yes else (query, observed)
            # Same left-to-right search as covers, keeping the successful indices.
            route = tuple(next(k for k, col in enumerate(offer) if col & c == c)
                          for c in need)
            yield Substitution(step, observed, yes, query, route)
        settled |= implied


def copies(refusal: Substitution):
    """Repeat a column of a predicted failure, retaining its replacement."""
    original = tuple(range(len(refusal.query)))
    for i in original:
        for extra in range(1, 4 - len(refusal.query)):
            slots = original[:i] + (i,) * extra + original[i:]
            yield replace(refusal, query=tuple(refusal.query[j] for j in slots),
                          route=tuple(refusal.route[j] for j in slots))


def focused(old: Inquiry, *, reverse: bool) -> tuple[Substitution, ...]:
    seen = {tuple(sorted(m)) for m, _ in old.log}
    probes = {}
    for proof in consequences(old):
        if proof.expected and proof.shared:
            probes[proof.query] = proof
        if reverse and not proof.expected:
            for variant in copies(proof):
                probes[variant.query] = variant
    result = tuple(probes[m] for m in sorted(probes.keys() - seen, key=lambda m: (len(m), m)))
    if not all(proof.checks(old) for proof in result):
        raise RuntimeError("invalid substitution")
    return result


def remaining(old: Inquiry):
    """Exhaustive control, keeping duplicates and empty columns."""
    seen = {tuple(sorted(m)) for m, _ in old.log}
    return tuple(m for k in range(1, 4)
                 for m in combinations_with_replacement(range(1 << old.n), k)
                 if m not in seen)


def plans(old: Inquiry):
    """Freeze all four question lists before either responder sees a new query."""
    undecided = old.ask()
    forward = focused(old, reverse=False)
    both = focused(old, reverse=True)
    return {
        "只问未决": () if undecided is None else (undecided,),
        "只合列": tuple(p.query for p in forward),
        "双向": tuple(p.query for p in both),
        "穷举": remaining(old),
    }


def first_split(questions, left, right):
    for number, query in enumerate(questions, 1):
        a, b = left(query), right(query)
        if a != b:
            return number, query, a, b
    return None


def first_refutation(questions, old, reply):
    """Compare one responder against the completed old inference."""
    old.word()
    return first_split(questions, old.predict, reply)


def describe(hit):
    if hit is None:
        return "未见"
    index, query, a, b = hit
    return f"第{index}问 {display(query)}（{'可' if a else '不可'} / {'可' if b else '不可'}）"


def pairs(m):
    return all(any(col & pair == pair for col in m) for pair in (3, 5, 6))


def has_a(m):
    return any(col & 1 for col in m)


def a_or_bs(count):
    return lambda m: has_a(m) or sum(bool(col & 2) for col in m) >= count


def compare(n, left, right):
    old = fit(Inquiry(n), left)
    other = fit(Inquiry(n), right)
    if old.log != other.log:
        raise ValueError("the original inquiries already disagreed")
    questions = plans(old)
    proofs = focused(old, reverse=True)
    print(f"旧问同答 {len(old.log)} 次，以下为追加问数")
    print("  问法 | 候选数 | 首次分开（左 / 右） | 左首次推翻（旧 / 答） | 右首次推翻（旧 / 答）")
    for name, menus in questions.items():
        # Three comparisons on the same replies, with one call per side per query.
        a, b = cache(left), cache(right)
        split = first_split(menus, a, b)
        hits = first_refutation(menus, old, a), first_refutation(menus, old, b)
        print(f"  {name}", len(menus), describe(split) if split else "未定",
              *map(describe, hits), sep=" | ")
        if name != "双向":
            continue
        for index in sorted({h[0] for h in hits if h is not None}):
            proof = proofs[index - 1]
            need, offer = proof.direction
            print(f"    据旧第 {proof.step} 答  {display(need)} → {display(offer)}  "
                  f"逐列换到 {tuple(i + 1 for i in proof.route)}，旧推断{'可' if proof.expected else '不可'}")


if __name__ == "__main__":
    print("人为提供合列、复列与两边答法。限一至三列，换序同答，按列数再按位码排序。")
    print("三对各有共用选择 / 三人各得不同票")
    compare(3, pairs, tickets)
    print("有甲 / 有甲或至少两张乙")
    compare(2, has_a, a_or_bs(2))
    print("有甲 / 有甲或至少四张乙")
    compare(2, has_a, a_or_bs(4))
    print("两边都按有甲或至少两张乙作答")
    compare(2, a_or_bs(2), a_or_bs(2))
    print("反答可以推翻旧律，尚未从中造出替代的规则。")
