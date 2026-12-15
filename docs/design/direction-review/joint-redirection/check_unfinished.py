"""Reconstruct the same successful past, then enumerate one removal and
one return without restricting them to any of the six predicted contacts.
Run later requests and replacements from the records left by the repair.
"""
from itertools import product

from check_local_choice import apply as roles, start
from check_participants import act, moves, mul
from check_replacement import apply, speakers, start_of_test


def sample():
    source, making, stock, pairs = start()
    (b, g), (a, h) = pairs
    q = mul(h, b)
    d = mul(h, q)
    c, f = mul(q, d), mul(q, g)
    k, u, v = mul(f, d), mul(b, g), mul(a, h)
    e, = stock - {a, b, c, d, f, g, h}
    head = [*making, (c, f), (f, d), (f, k)]
    tail = [(f, k), (k, d), (k, d)]
    return source, head, tail, (b, g), (a, b, c, d, e, f, g, h, k, u, v)


def witness():
    source, head, tail, last, sites = sample()
    a, b, c, d, e, f, g, h, k, u, v = sites
    initial = dict.fromkeys(source, (False, ()))
    log, _ = apply(initial, head)
    assert g in log and b not in log
    assert all(g not in (*p, mul(*p)) for p in tail)
    same = None
    for spent in (False, True):
        early = head + [last] * spent + tail
        rest = [] if spent else [last]
        log, hits = apply(initial, early)
        state, words, _ = roles(source, dict.fromkeys(source, ""), early)
        seen = [p for p, hit in zip(early, hits, strict=True) if hit]
        assert seen == head + tail and state == log.keys()
        assert words[b] == "" and speakers(log) == {k} and u not in log
        if same:
            assert same == (words, log)
        same = words, log
        for act_now in (False, True):
            end, _ = apply(log, [(k, u), last] * act_now + rest)
            assert end.keys() == (state | {u} if act_now == spent else state)
        # Check both directions as real interactions.
        assert act(state, (k, g)) == (True, state - {f}) and f in state
        tmp = mul(g, k)
        assert tmp not in state
        first, tape = apply(log, [(g, k)])
        assert tape == [True] and first.keys() == state | {tmp}
        second, tape = apply(first, [(g, k)])
        assert tape == [True] and second.keys() == state
        assert speakers(second) == {k} and second[k] != log[k]  # raw histories did change
        responders = {y for (_, y), ok in zip(early, hits, strict=True) if not ok}
        assert responders == ({g} if spent else set())
        direct, _ = apply(log, [last] * bool(responders) + rest)
        assert direct.keys() == state | {u}
    return apply(log, [(k, u), last])[0], last, sites


def check():
    log, last, sites = witness()
    a, b, c, d, e, f, g, h, k, u, v = sites
    t = frozenset(log)
    _, _, _, opts = start_of_test()
    birth, left, right = opts[mul(g, f)]
    change = [last, last, (f, d), birth, left, left, right, right]
    found, kept = set(), set()
    for p in moves(t):
        _, inside = act(t, p)
        # Both versions must give the same exact final stock after q.
        other = act(inside, last)[1]
        for q in set(moves(inside)) | set(moves(other)):
            if act(inside, q)[1] != t or act(other, q)[1] != t:
                continue
            restored, _ = apply(log, [p, q])
            assert restored == apply(log, [p, last, q])[0]
            assert inside == other and t - inside in ({b}, {g})
            found.add((p, q))
            asked, _ = apply(restored, [(k, u), (k, u)])
            changed, _ = apply(restored, change)
            if (speakers(restored) == speakers(asked) == {k}
                    and speakers(changed) == {mul(g, f)}):
                kept.add((p, q))
            elif b not in inside:
                assert {k, u} <= speakers(asked)
            else:
                assert g in speakers(changed)
    assert found == (set(product([(u, e), (b, u), (c, k)], repeat=2))
                     | set(product([(u, d), (g, u), (f, k)], repeat=2)))
    assert kept == set(product([(g, u), (f, k)], repeat=2))
    print(f"Two histories, {len(found)} exact returns, {len(kept)} pass the continuation tests")


if __name__ == "__main__":
    check()
