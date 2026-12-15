"""Full-information upper bounds on any local protocol versus an
explicit named omission. Includes arbitrary terminal erasures.
"""
from functools import lru_cache
from itertools import combinations, product

from check_attempts import check

SITES = range(3)
FULL = 7


def first(mask):
    return mask & -mask


def local(visible, requests):
    return tuple(first(s & ~requests) for s in visible)


@lru_cache(maxsize=None)
def can_choose(mask, promised):
    """All inputs having the same visible projection must agree
    on some permitted outcome. 8 is the conflict outcome.
    """
    usable = {}
    for q in range(7 if promised else 8):
        out = (~q & FULL) if q != FULL else 8
        k = q & mask
        usable[k] = usable.get(k, 15) & out
    return all(usable.values())


def main():
    # Each state is an access map and the simultaneous values that
    # can be produced for every input. Reach a fixed point on contacts.
    todo = [(a, tuple(local(a, q) for q in range(8)))
            for a in product(range(8), repeat=3)]
    seen = set(todo)
    for access, replies in todo:
        for i, j in combinations(SITES, 2):
            for a, b in [(i, j), (j, i)]:
                t = list(access)
                t[a] = t[b] = t[a] | t[b]
                next_reports = []
                for r in replies:
                    s = list(r)
                    s[a] = s[b] = r[a] or r[b]
                    next_reports.append(tuple(s))
                state = (tuple(t), tuple(next_reports))
                if state not in seen:
                    seen.add(state)
                    todo.append(state)
    total = 0
    for access, replies in seen:
        for live in product((False, True), repeat=3):
            mask = 0
            for i in SITES:
                if live[i]:
                    mask |= access[i]
            for promised in [False, True]:
                possible = can_choose(mask, promised)
                check(possible == (mask.bit_count() >= 3-int(promised)), (live, access))
                if not possible:
                    continue
                for q in range(7 if promised else 8):
                    values = replies[q]
                    named = next((values[i] for i in SITES if live[i] and values[i]), 0)
                    if not named:
                        named = (FULL ^ mask) if promised else 8
                    check(named in (1, 2, 4, 8) and not named & q and
                          ((named == 8) == (q == FULL)), (named, mask, q))
                    total += 1
    print(f"Three sites: {len(seen)} joint access/report configurations at closure,"
          f" {total} answers with and without a feasibility promise")


if __name__ == "__main__":
    main()
