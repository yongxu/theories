"""Three attempts to find the effect of a duplicate.

The two duplicate classes in a trial can be chosen independently. Only
the receiver-sensitive marks and the waiting invitations use the shared
mechanism. Test both conventions for the memory of a retained item.
"""
from collections import Counter
from itertools import product, permutations

from check_after_offer import u, v
from check_discovery import (
    a, b, d, e, g, h, k, before, together, mul, speakers, during, options,
)
from check_later_evidence import tag

group = tuple(permutations(range(4)))


def renamed(p):
    def change(x, r):
        inv = tuple(r.index(i) for i in range(4))
        return mul(mul(r, x), inv)

    return {(change(p[0], r), change(p[1], r)) for r in group}


def inspect(start, x, y, z, primary, secondary, convention):
    log, notes, answer = start, {}, []
    gone = set()
    assert mul(x, x) == tuple(range(4)) and mul(x, y) == z and mul(x, z) == y
    for turn in range(3):
        if turn == 0:
            partner = y
        elif turn == 1:
            partner = z
        else:
            partner = z if answer[-1] else y
        repeated = primary if partner == y else secondary
        mode = convention if repeated else "old"
        log, notes, hit = during(log, notes, (x, partner), mode)
        assert not notes and not options(log, notes)
        gone.update(together - log.keys())
        answer.append(hit)
    assert answer == [True, primary, True]
    assert log.keys() == together
    assert gone == (set() if primary and secondary else {y if primary else z})
    return log, gone


def test():
    family = renamed((a, h))
    for x, y, z in [(e, d, u), (b, g, u), (a, h, v)]:
        assert (x, y) in family and (x, z) not in family
        report = Counter()
        unchanged = [set(), set()]
        can = [set(), set()]
        for who, start in before().items():
            for p, q, convention in product([False, True], [False, True], ["reset", "retain"]):
                log, gone = inspect(start, x, y, z, p, q, convention)
                report[who, speakers(log) == {who}] += 1
                unchanged[int(p)].add(tag(log, x))
                can[int(p)].add(tag(log, z))
        assert unchanged == [{(True, 0)}, {(True, 0)}]
        assert can == [{(False, 0)}, {(False, 2)}]
        assert report[k, True] == 8
        assert report[g, True] == (5 if x == b else 8)
        print({e: "e", b: "b", a: "a"}[x], "K / g retained in 8 variants each",
              report[k, True], report[g, True], "left", unchanged, "product", can)


if __name__ == "__main__":
    test()
