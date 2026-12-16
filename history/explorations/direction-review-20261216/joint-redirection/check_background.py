"""Build two actual pairs of histories with another invitation already open.

Compare the agendas after their ordinary attempts have been used before
any return. This identifies reachable histories. The unsettled records
are allowed to compete in every order from there.
"""
from check_after_offer import attempted, b, g, e, f, k, u, initial
from check_standing import advance, packed, runs
from check_unfinished import sample

_, head, tail, bg, _ = sample()


def before(prefix):
    log, note = initial, {}
    for pair in prefix:
        log, note = advance(log, note, pair)
    return log, note


def check():
    for risk in (False, True):
        prefix = head + tail + [bg, (u, e)] if risk else attempted
        pair = (g, u) if risk else (u, b)
        rest = [(u, e), (f, k), bg, (f, k)] if risk else []
        end = []
        for extra in (False, True):
            log, note = before(prefix + [pair]*extra + rest)
            if not extra:
                prior = packed(log)
                assert note == {g:b}
            else:
                assert packed(log) == prior and note == {g:b, pair[1]:pair[0]}
            end.append({frozenset(out) for out, _, _ in runs(log, note, [])})
        assert len(end[0]) == 1
        if risk:
            assert end[0] < end[1] and len(end[1]) == 2
        else:
            assert len(end[1]) == 1 and end[0].isdisjoint(end[1])
        print("can lose the record" if risk else "one return enables another",
              tuple(map(len, end)), "common outcomes", len(end[0] & end[1]))


if __name__ == "__main__":
    check()
