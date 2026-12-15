"""Try arbitrary answer-contingent plans without assuming a probe order.

The first contact is common. Both answer classes are recursively solved.
An everywhere missed contact is unnecessary at an upper deadline.
"""
from functools import lru_cache
from itertools import permutations

from check_local_choice import apply
from check_participants import act, mul
from check_unseen import origin


def choices(t):
    return {p for p in permutations(t, 2) if mul(*p) != mul(*p[::-1])}


def can_finish(initial, v, deadline, exact):
    @lru_cache(None)
    def solve(layer, remaining):
        if all((t == base | {v} if exact else v in t) for base, t in layer):
            return True
        if not remaining:
            return False
        if exact and any(len((base | {v}) ^ t) > remaining for base, t in layer):
            return False
        for pair in sorted(set.union(*(choices(t) for _, t in layer))):
            sub = [[], []]
            for base, t in layer:
                hit, mid = act(t, pair)
                if not base <= mid:
                    break
                sub[hit].append((base, mid))
            else:
                if all(solve(tuple(group), remaining - 1) for group in sub):
                    return True
        return False

    return solve(tuple((i, i) for i in initial), deadline)


def recover():
    initial, prior, intact, words, (a, h, c, f, g, k, v) = origin()
    b, = initial - {h}
    d = mul(h, mul(h, b))
    worlds = []
    for seq, missing in (([(k, b), (a, d)], c), ([(k, g), (c, b)], a)):
        end, log, hits = apply(intact, words, seq)
        assert hits == [True, True] and end == intact - {missing, k}
        for i in (f, h):
            assert words[i] == log[i]
            assert all(i not in (x, y, mul(x, y)) for x, y in seq)
        worlds.append(end)
    return initial, prior, intact, words, (a, b, c, d, f, g, h, k, v), tuple(worlds)


def check():
    _, _, _, _, (a, _, c, d, f, _, h, k, v), (left, right) = recover()
    origins = (left, left - {v}, right, right - {v})
    for t, probes, makers in ((left, {(f, v), (v, h)}, {(a, h), (f, a)}),
                              (right, {(v, f), (h, v)}, {(c, f), (h, c)})):
        assert {p for p in choices(t) if v in p and mul(*p) not in t} == probes
        assert {p for p in choices(t) if mul(*p) == v} == makers
        assert can_finish((t, t - {v}), v, 2, True)
    assert not can_finish(origins, v, 2, False)
    assert can_finish(origins, v, 3, False)
    assert not can_finish(origins, v, 3, True)
    assert can_finish(origins, v, 4, True)
    for before in origins:
        knows, changed = act(before, (a, h))
        assert before - {v} <= changed
        test = (f, v) if knows else (v, f)
        hit, mid = act(changed, test)
        assert before - {v} <= mid
        _, end = act(mid, test if hit else ((a, h) if knows else (c, f)))
        assert end == before | {v}
        for reset in (True, False):
            knows, t = act(before, (a, d))
            assert before <= t
            if reset:
                _, t = act(t, (a, d))
                assert before == t
            test = ((f if reset else k), v) if knows else (v, f)
            hit, mid = act(t, test)
            assert hit == (v in before) and before <= mid
            _, end = act(mid, test if hit else ((a, h) if knows else (c, f)))
            assert end == before | {v} | ({k} if knows and not reset else set())
    print("Two hidden exits. Minimum 2 separately, 3 with residue or a gap in v, 4 for both guarantees.")


if __name__ == "__main__":
    check()
