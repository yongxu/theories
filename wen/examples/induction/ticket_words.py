"""Reproduce WEN-FROM-FEW. Each question starts with the same hidden pile.

A word asks whether *some* run can finish. It cannot see which tickets
were taken. The finite planner knows the possible piles and target labels
when designing the questions, but its execution only takes yes/no replies.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import combinations_with_replacement
import sys


def bags(symbols):
    return tuple(w for k in range(4) for w in combinations_with_replacement(symbols, k))


def support(ticket):
    return "".join(c for i, c in enumerate("ABC") if ticket & (1 << i))


@lru_cache(None)
def can(pile, word):
    if not word:
        return True
    return any(word[0] in t and can(pile[:i] + pile[i + 1:], word[1:])
               for i, t in enumerate(pile))


PILES = bags(tuple(map(support, range(1, 8))))
WORDS = tuple("".join(w) for w in bags("ABC") if w)
PROBES = tuple(w for w in WORDS if w != "ABC")


def capacity(ask, letters):
    """A finite pile guarantees an all-negative length, even with no known bound."""
    size = 0
    letters = sorted(letters)
    while any(three(ask) if w == ("A", "B", "C") else ask("".join(w))
              for w in combinations_with_replacement(letters, size + 1)):
        size += 1
    return size


def recover(ask):
    """Count each exact support without ever asking ABC or a permutation."""
    total = capacity(ask, "ABC")
    counts = {}
    for ticket in sorted(map(support, range(1, 8)), key=len):
        inside = total - capacity(ask, set("ABC") - set(ticket))
        counts[ticket] = inside - sum(n for t, n in counts.items() if set(t) < set(ticket))
    return tuple(sorted(t for t, n in counts.items() for _ in range(n)))


def share(ask, a, b):
    """Ask for both individual maxima at once. Requires exact feasibility replies."""
    i, j = capacity(ask, a), capacity(ask, b)
    return i > 0 and j > 0 and not ask(a * i + b * j)


def three(ask):
    """The proof in the report works on any finite pile, even over three tickets."""
    for x, y, z in ("ABC", "BAC", "CAB"):
        if ask(x + x):
            return ask(y + z) and (ask(x + x + y) or ask(x + x + z))
    return ask("AB") and ask("AC") and ask("BC")


def mask(w):
    return sum(1 << i for i, pile in enumerate(PILES) if can(pile, w))


ALL = (1 << len(PILES)) - 1
GOAL = mask("ABC")
YES = {w: mask(w) for w in PROBES}


@lru_cache(None)
def plan(left):
    """Minimize worst-case depth, without a proposed tree or list of required probes."""
    if not (left & GOAL and left & ~GOAL):
        return 0, ""
    return min((1 + max(plan(left & q)[0], plan(left & ~q)[0]), w)
               for w, q in YES.items() if left & q and left & ~q)


def run(ask):
    left = ALL
    while True:
        _, word = plan(left)
        if not word:
            return bool(left & GOAL)
        left &= YES[word] if ask(word) else ~YES[word]


def necessary():
    """Find probe deletions making opposite target labels indistinguishable."""
    rows = [(tuple(can(t, w) for w in PROBES), can(t, "ABC")) for t in PILES]
    for i, w in enumerate(PROBES):
        labels = {(row[:i] + row[i + 1:], label) for row, label in rows}
        if len(labels) > len({r for r, _ in labels}):
            yield w


def count_readings(keep):
    return len({tuple(can(t, w) for w in WORDS if keep(w)) for t in PILES})


if __name__ == "__main__":
    if sys.argv[1:] == ["--ask"]:
        print("暗选至多三张票，分别给每张写可用者 A、B、C 的非空子集。")
        print("每问用原堆。串内每次耗一张，存在一种分法即可。结论以这些约定为限。")

        def reply(word):
            while True:
                bit = input(f"{word} 能办成吗？[1/0] ").strip()
                if bit in ("1", "0"):
                    return bit == "1"

        print("ABC 可行" if run(reply) else "ABC 不可行")
    else:
        for k in (1, 2, 3):
            print(f"至多{k}步", count_readings(lambda w: len(w) <= k))
        print("只问不重复串", count_readings(lambda w: len(set(w)) == len(w)))
        print("只问单一类", count_readings(lambda w: len(set(w)) == 1))
        print("固定必问", *necessary())
        print("最坏问数与一条最优首问", *plan(ALL))
