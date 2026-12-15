"""Move from an estimate of the law to a decision about the current state.

Consider exactly the two histories with one extra call, both conventions
when keeping a duplicate, and the original law. A scheduled opportunity
is not a contact. Only the sender's own tag or presence controls dispatch.
"""
from collections import Counter
from itertools import permutations

from check_discovery import (
    a, b, d, e, f, g, h, k, before, during, mul, speakers, together, options, plans,
)
from check_after_offer import c, v

B = mul(b, k)


def scene(law, trial, interruption, log):
    notes = {}
    if trial:
        for p in [(a, f), (a, f), (a, mul(a, f)), (h, a)]:
            log, notes, hit = during(log, notes, p, law)
            assert not notes
            if not hit:
                assert law == "old" and p == (a, mul(a, f))
                break
        assert log.keys() == together
        assert log[a] == (True, () if law == "old" else (True,))
    if interruption:
        log, notes, hit = during(log, notes, interruption, law)
        assert hit and not notes
    exists = interruption is None or (interruption == (c, f) and law != "old")
    assert log.keys() == (together if exists else together - {v})
    return log


def send(log, method, event):
    if method == "B":
        if event == "P":
            return B, v
        if event == "Q":
            return a, mul(B, v)
        if event == "R":
            return (B, e) if log[B][0] else None
        return None if log[a][0] else (a, h)
    if event == "P":
        return k, v
    if event == "Q":
        z = mul(k, v)
        return (z, a) if method == "outside" or z in log else None
    return (a, h) if all(log[a][1]) else None


def carry(log, law, method, order):
    before = log.keys()
    notes = {}
    flags = set()
    for event in order:
        pair = send(log, method, event)
        if pair is None:
            continue
        log, notes, hit = during(log, notes, pair, law)
        if options(log, notes):
            flags.add("debt active")
        if not before <= log.keys():
            flags.add("loss")
    if notes:
        flags.add("invitation")
    if log.keys() != together:
        flags.add("end")
    return log, notes, flags


def cases(trial):
    for who, log in before().items():
        for law in ["old", "retain", "reset"]:
            for interruption in [None, (c, f), (h, c), (f, a)]:
                start = scene(law, trial, interruption, log)
                yield who, law, interruption, start


def moves():
    for trial in [False, True]:
        rows = list(cases(trial))
        assert len(rows) == 24
        for method, schedule in [("B", "PQRPD"), ("K", "PQQPD"), ("outside", "PQQPD")]:
            results = Counter()
            for who, law, what, start in rows:
                out, notes, flags = carry(start, law, method, schedule)
                if speakers(out) != {who}:
                    flags.add("changed")
                if method == "outside":
                    assert bool(notes) == (v not in start)
                    if notes and v in out:
                        # The waiting message becomes effective when next K meets v.
                        next_out, then, hit = during(out, notes, (k, v), law)
                        assert hit
                        assert options(next_out, then) == [(mul(k, v), a)]
                results[tuple(sorted(flags))] += 1
            if method == "outside":
                assert sum(n for k0, n in results.items() if "invitation" in k0) == 14
            elif not trial:
                assert results == {(): 24}
            elif method == "B":
                assert results == {(): 10, ("end",): 12, ("changed", "end"): 2}
            else:
                assert results == {(): 20, ("end",): 2, ("changed",): 2}
            print("after trial" if trial else "direct", method, dict(results))
        for method, schedule in [("B", "PQRPD"), ("K", "PQQPD")]:
            good = []
            for seq in sorted(set(permutations(schedule))):
                for who, law, _, start in rows:
                    out, _, flags = carry(start, law, method, seq)
                    if flags or speakers(out) != {who}:
                        break
                else:
                    good.append("".join(seq))
            direct = ["PQPDR", "PQPRD", "PQRPD"] if method == "B" else ["PQQPD"]
            assert good == ([] if trial else direct)


def tag(log, x):
    sent, heard = log[x]
    return sent, min(2, len(heard)) if all(heard) else 3


def later_ok(memo, who, law, start, method):
    key = who, law, frozenset((x, tag(start, x)) for x in start), method
    if key in memo:
        return memo[key]
    for event in (None, (c, f), (h, c), (f, a)):
        initial = scene(law, False, event, start)
        end, _, flags = carry(initial, law, method, "PQRPD" if method == "B" else "PQQPD")
        if flags or speakers(end) != {who}:
            memo[key] = False
            return False
    memo[key] = True
    return True


def qualify(plan, origins):
    ends = {}
    for who, initial in origins.items():
        for law in ("old", "reset", "retain"):
            log, notes = initial, {}
            for p in plan:
                log, notes, hit = during(log, notes, p, law)
                assert log.keys() >= together and not options(log, notes)
                if not hit:
                    break
            assert log.keys() == together
            if notes or speakers(log) != {who}:
                return None
            ends[who, law] = log
    return ends


def reading(ends):
    # A single tag reader for both histories and both ways of retaining a product.
    prior = set()
    later = set()
    for (who, law), log in ends.items():
        labels = prior if law == "old" else later
        labels.update((x, tag(log, x)) for x in together)
    return together - {x for x, state in prior & later}


def measure():
    origins = before()
    stats, examples, cache = Counter(), {}, {}
    for p in plans():
        end = qualify(p, origins)
        if end is None:
            continue
        know = reading(end)
        involved = set.intersection(*map(set, p))
        tell = know & involved
        worked = {method: all(later_ok(cache, who, law, start, method)
                            for (who, law), start in end.items()) for method in ("K", "B")}
        for name, yes in (("total", True), ("B", worked["B"]), ("K", worked["K"]),
                          ("both", all(worked.values()))):
            if not yes:
                continue
            for role, group in (("total",together), ("can_read",know), ("follows",involved),
                                ("both", tell), ("a", know & {a}), ("a_both", tell & {a})):
                if group:
                    stats[name, role] += 1
                    examples.setdefault((name, role), (p, know, tell))
    roles = ("total", "can_read", "follows", "both", "a", "a_both")
    summary = {row: tuple(stats[row, kind] for kind in roles)
               for row in ("total", "B", "K", "both")}
    assert summary == {
        "total": (1014, 916, 13, 9, 285, 3),
        "B": (92, 70, 1, 1, 8, 0),
        "K": (275, 238, 4, 3, 25, 0),
        "both": (51, 43, 1, 1, 0, 0),
    }
    best, _, readers = examples["both", "both"]
    assert best == ((b, d), (b, d), (b, mul(b, d)), (g, b))
    assert readers == {b}
    print(roles, summary)


def final_choices():
    for method in ["K", "B"]:
        possible = {kind: {} for kind in ("exact", "present", "same_speaker")}
        for who, law, what, start in cases(True):
            out, notes, flags = carry(start, law, method, "PQQP" if method == "K" else "PQRP")
            idx = tag(out, a)
            assert not notes and out.keys() == start.keys() and not (flags - {"end"})
            more, owed, hit = during(out, notes, (a, h), law)
            assert hit and not owed
            for kind, table in possible.items():
                choices = set()
                for agree, after in [(False, out), (True, more)]:
                    if v not in after:
                        continue
                    if kind == "exact" and agree != (v not in out):
                        continue
                    if kind == "same_speaker" and speakers(after) != {who}:
                        continue
                    choices.add(agree)
                table.setdefault(idx, {False, True}).intersection_update(choices)
        for kind, table in possible.items():
            assert not all(table.values()), (kind, method)
        assert not possible["present"][True, 3 if method == "K" else 0]


if __name__ == "__main__":
    moves()
    final_choices()
    measure()
