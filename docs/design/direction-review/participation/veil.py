"""Independent search for the two adaptive savings.

A,B are target receipts. C,D both say keep. We can redact the distinction
between the latter at the earlier desk, at the later desk, or both.
Here rows are permutations of outcomes in port order (the inverse encoding
of frontier.py). No policy for a *single* question chooses a word.
"""

from itertools import permutations, product
from functools import lru_cache
import json

FILES = tuple("".join(s) for s in permutations("ABCD"))
FULL = (1 << len(FILES)) - 1
START = (0, 1, 2, 3)


def visible(letter, veil):
    return "C" if veil and letter == "D" else letter


def rows(mask):
    return tuple(i for i in range(24) if mask >> i & 1)


@lru_cache(None)
def strategies(veil, n, task, positions=START, group=FULL):
    if not task:
        return {group}
    if len(task) > n:
        return {0}
    out = set()
    for port in positions:
        by_reply = {}
        for i in rows(group):
            x = visible(FILES[i][port], veil)
            by_reply[x] = (1 << i) | by_reply.get(x, 0)
        unused = tuple(i for i in positions if i != port)
        children = [
            strategies(veil, n - 1, task.replace(x, ""), unused, sub) for x, sub in by_reply.items()
        ]
        for family in product(*children):
            out.add(sum(family))
    return out


@lru_cache(None)
def conceal(mask):
    # Old word must be identical after interchanging the neutral records.
    keep = mask
    for i in rows(mask):
        twin = FILES[i].translate(str.maketrans("CD", "DC"))
        if (mask >> FILES.index(twin)) & 1 == 0:
            keep ^= 1 << i
    return keep


def cost(old, new):
    hide = conceal if old else lambda x: x
    left = strategies(new, 2, "A")
    right = strategies(new, 2, "B")
    separate = {hide(x & y) for x, y in product(left, right)}
    maximum = max(m.bit_count() for m in separate)
    if maximum >= 12:
        raise ValueError("check two-word lower bound")
    # Word one has to cover permutation zero. Word two covers the
    # first remaining permutation. Word three must cover their complement.
    possible = False
    small = sorted(
        [x for x in separate if x.bit_count() >= 24 - 2 * maximum], key=int.bit_count, reverse=True
    )
    if maximum >= 8:
        for x in small:
            if not x & 1:
                continue
            need = FULL ^ x
            for y in small:
                if not y & (need & -need):
                    continue
                last = need & ~y
                if last.bit_count() <= maximum and any(not last & ~z for z in small):
                    possible = True
                    break
            if possible:
                break
    both = {hide(x) for x in strategies(new, 3, "AB")}
    # Two 2+2 directed cuts in each direction (four words) always suffice
    # for separate. Three fixed omissions always suffice for joint.
    return dict(
        maximum=maximum,
        either=3 if possible else 4,
        joint=2 if any((FULL ^ x) in both for x in both) else 3,
    )


def run():
    return {
        ("redacted" if a else "full") + "." + ("redacted" if b else "full"): cost(a, b)
        for a, b in product((False, True), repeat=2)
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
