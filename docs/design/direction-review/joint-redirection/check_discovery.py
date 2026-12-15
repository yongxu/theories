"""Shortest safe tests of the two fixed contact rules on one pair of histories.

Search over the contacts that can succeed on at least one side.
Before the first different reply, attempts with two misses can be
dropped for the stock question. The lower bound on the length leaves
no such attempt before that reply in a shortest test returning the stock.
"""
from collections import Counter
from itertools import product

from check_after_offer import (
    a, b, d, e, f, g, h, k, initial, together, attempted,
    act, mul, other_law, speakers,
)
from check_replacement import packed
from check_standing import runs


def during(log, notes, p, mode):
    hit, t = (act if mode == "old" else other_law)(frozenset(log), p)
    x, y = p
    after, owed = log.copy(), notes.copy()
    if hit:
        old, l = log[x]
        sent, r = log[y]
        after[x] = True, l
        after[y] = sent, r + (old,)
        if owed.get(y) == x:
            del owed[y]
        z = mul(x, y)
        if mode != "retain" or z not in log or z not in t:
            owed.pop(z, None)
            if z in t:
                after[z] = False, ()
            else:
                del after[z]
    elif y in log:
        owed[y] = x
    assert after.keys() == t and owed.keys() <= t
    return after, owed, hit


def options(log, notes):
    return sorted((x, y) for y, x in notes.items() if act(frozenset(log), (x, y))[0])


def histories(log, notes, work, mode, trace=()):
    live = options(log, notes)
    if not work and not live:
        yield packed(log), frozenset(notes.items()), trace, log
    if work:
        last, owed, _ = during(log, notes, work[0], mode)
        yield from histories(last, owed, work[1:], mode, trace)
    for pair in live:
        last, owed, hit = during(log, notes, pair, mode)
        assert hit and len(owed) < len(notes)
        yield from histories(last, owed, work, mode, trace + ((len(work), pair),))


def before():
    work = attempted + [(b, k)]
    expected = [(packed(log), frozenset(notes.items()), tr)
                for log, notes, tr in runs(initial, {}, work)]
    by_voice = {}
    for mode in ["old", "reset", "retain"]:
        seen = list(histories(initial, {}, work, mode))
        assert [w[:3] for w in seen] == expected
        assert len(seen) == 4
        for _, notes, trace, log in seen:
            assert not notes and trace and log.keys() == together
            who, = speakers(log)
            assert by_voice.setdefault(who, log) == log
    assert by_voice.keys() == {k, g}
    return by_voice


def plans():
    # First two hits leave exactly one unprotected item on one side.
    for p in product(sorted(together), repeat=2):
        hit, t = act(together, p)
        if not hit or not t > together:
            continue
        for q in product(sorted(t), repeat=2):
            hit, special = other_law(t, q)
            if not hit or act(t, q)[1] != together or special != t:
                continue
            for probe in product(sorted(t), repeat=2):
                if act(together, probe)[0] or not other_law(t, probe)[0]:
                    continue
                test = other_law(t, probe)[1]
                if not test >= together:
                    continue
                for clear in product(sorted(test), repeat=2):
                    if other_law(test, clear) == (True, together):
                        yield p, q, probe, clear


def outcome(log, seq, mode):
    notes = {}
    replies = []
    for p in seq:
        log, notes, hit = during(log, notes, p, mode)
        replies.append(hit)
        assert log.keys() >= together
        assert not options(log, notes)
    assert log.keys() == together
    assert replies == ([True, True, False] if mode == "old" else [True] * 4)
    return speakers(log), notes


def assess(who, log, plan):
    early, late, probe, clear = plan
    old, owed = outcome(log, (early, late, probe), "old")
    new, reset = outcome(log, plan, "reset")
    kept, retain = outcome(log, plan, "retain")
    assert not reset and not retain
    return (old == {who}, new == {who}, kept == {who}, not owed)


def wake(who, start, trial):
    # A failed third attempt has left an invitation. One fresh contact
    # later, a retry that needs no other command displaces an old item.
    notes, log = {}, start
    for p in trial[:3]:
        log, notes, _ = during(log, notes, p, "old")
    assert notes == {who: mul(e, who)} and not options(log, notes)
    assert log[who][1][-2:] == (False, True)
    log, notes, _ = during(log, notes, trial[0], "old")
    again, = options(log, notes)
    assert again == trial[2]
    end, notes, hit = during(log, notes, again, "old")
    assert hit and not notes
    assert together - end.keys() == {b if who == g else a}


def count():
    origins = before()
    bank = list(plans())
    assert len(bank) == len(set(bank)) == 3112
    actual = {}
    for who, log in origins.items():
        stats = Counter()
        z = mul(e, who)
        common = ((e, who), (e, who), (z, who), (who, mul(z, who)))
        assert common in bank
        assert not any(assess(who, log, common))
        wake(who, log, common)
        for trial in bank:
            old, new, keep, no_note = assess(who, log, trial)
            stats["no_note"] += no_note
            stats["remain"] += old and new and keep
            stats["also_clear"] += old and new and keep and no_note
            if who in trial[2]:
                stats["hear"] += 1
                stats["old"] += old
                assert not new and not keep and not no_note
            if all(who in pair for pair in trial):
                stats["all"] += 1
                assert not old
        actual[who] = tuple(stats[kind] for kind in
                            ("no_note", "remain", "also_clear", "hear", "old", "all"))
    assert actual[g] == (1976, 1939, 1375, 128, 84, 2)
    assert actual[k] == (1976, 2350, 1352, 28, 12, 2)
    print(len(bank), "short tests | no invitation, same issuer, both, witness, still live on old, joins all")
    print("g", actual[g], "K", actual[k])


if __name__ == "__main__":
    count()
