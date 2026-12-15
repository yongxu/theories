"""Replay an arbitrary last attempt, including those not yet enabled."""
from collections import Counter
from itertools import permutations, product

from check_after_offer import attempted, b, g, u, initial, original
from check_participants import act, mul
from check_replacement import apply, packed, speakers
from check_standing import runs


def could_answer(tag):
    sent, heard = tag
    return sent and bool(heard) and all(heard)


def last_attempts():
    log = apply(initial, attempted)[0]
    before = frozenset(log)
    assert u not in before
    on, after = act(before, original)
    assert on and after == before | {u}
    stats = Counter()
    for p in product(permutations(range(4)), repeat=2):
        stocks, flags, orders, notes = set(), set(), set(), set()
        for end, owed, _ in runs(initial, {}, attempted + [p]):
            stocks.add(frozenset(end))
            flags.add(frozenset(speakers(end)))
            notes.add(frozenset(owed.items()))
            orders.add((packed(end), frozenset(owed.items())))
            stats["runs"] += 1
        assert 1 <= len(orders) <= 2
        first, last = act(before, p)[0], act(after, p)[0]
        x, y = p
        if first:
            stats["ready"] += 1
            same = p != original and u not in p and mul(x, y) not in original
            if same:
                assert notes == {frozenset()}
                safe = x != b or log[b][0] or not (could_answer(log[g]) or could_answer(log[y]))
                assert (len(flags) == 1) == safe
                stats["ready, together"] += 1
                stats["ready, together, changed volunteers"] += int(not safe)
        else:
            stats["early miss"] += 1
            same = y != g and (not last or y in before)
            if same and last:
                assert len(orders) == 1 and notes == {frozenset()}
                stats["newly possible, handled"] += 1
            elif y == g:
                stats["overwritten"] += 1
            elif last:
                stats["newly possible, lost"] += 1
        assert (len(stocks) == 1) == same, p
        stats["two stocks"] += int(not same)
        stats["same stock, different notes"] += int(same and len(notes) > 1)
    assert stats == {
        "runs": 2304,
        "ready": 74, "ready, together": 71, "ready, together, changed volunteers": 6,
        "early miss": 502, "overwritten": 17,
        "newly possible, handled": 4, "newly possible, lost": 5,
        "two stocks": 25, "same stock, different notes": 19,
    }
    return stats


def with_or_without():
    split = Counter()
    before = frozenset(apply(initial, attempted)[0])
    after = act(before, original)[1]
    for p in product(permutations(range(4)), repeat=2):
        ends = list(runs(initial, {}, attempted + [p]))
        if len({frozenset(log) for log, _, _ in ends}) > 1:
            continue
        l, r = p
        different = len({frozenset(n.items()) for _, n, _ in ends}) > 1
        assert different == (r in after and r not in before)
        if not different:
            continue
        waiting, note, _ = next(row for row in ends if row[1])
        idle, _, _ = next(row for row in ends if not row[1])
        assert packed(waiting) == packed(idle)
        assert r == u and note == {u: l}
        active = mul(l, r) != mul(r, l)
        found = False
        for pair in product(sorted(waiting), repeat=2):
            if mul(*pair) != l or not act(after, pair)[0]:
                continue
            yes = {frozenset(w) for w, _, _ in runs(waiting, note, [pair])}
            no = {frozenset(w) for w, _, _ in runs(idle, {}, [pair])}
            found |= yes.isdisjoint(no)
        assert active == found
        split["later matters" if found else "never triggers"] += 1
    assert split == {"later matters": 11, "never triggers": 8}
    return split


if __name__ == "__main__":
    print(dict(last_attempts()), dict(with_or_without()))
