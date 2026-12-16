"""Try all decisions by participants from their own stored tags.

In a slot each receiver may offer the pairing (e,itself) and e may
offer either or both contacts. Offers for the same pair are identified.
Two different pairs in one slot can conflict or be given either order
of priority. One completed pair at most per slot. No decision sees an
item's absence at another position, a hit bit or a past state.
"""
from functools import lru_cache
from itertools import product

from check_two_partners import e, d, u, tag, g, before, during, together, speakers


def runs(mark):
    res = []
    for who, log in before().items():
        for p, q, r in product([False, True], [False, True], mark):
            res.append((who, p, q, r, log))
    return res


def take(row, target):
    who, p, q, (reset, again), log = row
    send = d if target == 1 else u
    applied = (reset if p else "old") if target == 1 else (again if q else "old")
    result, notes, _ = during(log, {}, (e, send), applied)
    assert not notes and speakers(result) == {who} and result.keys() <= together
    return who, p, q, (reset, again), result


def known(records):
    return {x for x in together if
            {tag(log, x) for _, p, _, _, log in records if p}.isdisjoint(
                {tag(log, x) for _, p, _, _, log in records if not p})}


def finite(rows):
    # Only ever read the three active tags. For fixed initial histories
    # nobody else can change. One tuple for each possible world.
    def pack(log):
        return tuple(tag(log, x) if x in log else None for x in (e, d, u))

    base = rows[0][-1]
    assert len({row[0] for row in rows}) == 1
    assert all(pack(row[-1]) == pack(base) for row in rows)
    all_states = {pack(base): base}

    @lru_cache(None)
    def update(i, step, move):
        if not move:
            return step
        earlier, lost = step
        new = take((*rows[i][:-1], all_states[earlier]), move)[-1]
        after = pack(new)
        all_states.setdefault(after, new)
        return after, lost | (1 if d not in new else 0) | (2 if u not in new else 0)

    def choices(state):
        # With shared knowledge of the slot, identical tags of one
        # participant require identical decisions. Other participants
        # have no access to that tag.
        cols = set()
        for j in range(3):
            for x in set(row[0][j] for row in state):
                if x is None:
                    continue
                for move in ([1, 2] if j == 0 else [j]):
                    cols.add(tuple(move if row[0][j] == x else 0 for row in state))
        masks = {tuple(0 for _ in state)}
        for col in cols:
            masks.update({tuple(a | b for a, b in zip(old, col))
                          for old in masks if all((a | b) != 3 for a, b in zip(old, col))})
        return masks

    empty = tuple((pack(base), 0) for _ in rows)
    # Counts describe distinct vectors, not numbers of protocols.
    outcomes = {empty}
    counts = []
    for depth in range(1, 5):
        following = set()
        for now in outcomes:
            for move in choices(now):
                after = tuple(update(i, step, m) for i, (step, m) in enumerate(zip(now, move)))
                if any(lost == 3 for _, lost in after):
                    continue
                following.add(after)
        outcomes = following
        total = 0
        readers = set()
        for now in outcomes:
            if not all(None not in st and not any(sent and val == 2 for sent, val in st)
                       for st, _ in now):
                continue
            for j in range(3):
                if {now[i][0][j] for i, r in enumerate(rows) if r[1]}.isdisjoint(
                    {now[i][0][j] for i, r in enumerate(rows) if not r[1]}):
                    readers.add(j)
                    total += 1
        counts.append((len(outcomes), total, readers))
    return counts


def scheduled(modes, uniform):
    rows = runs(modes)
    works = []
    concurrent = []
    prefer_u = []
    assert len({tuple(tag(row[-1], x) for x in (e, d, u)) for row in rows}) == 1
    for row in rows:
        who = row[0]
        one = take(row, 1)
        # D's old 3 can be replaced by a blank record. Compare all eight-state
        # readings, not the unbounded log of past messages.
        fresh = row[-1].copy()
        fresh[d] = False, ()
        cleared = take((*row[:-1], fresh), 1)
        assert {x: tag(one[-1], x) for x in one[-1]} == {
            x: tag(cleared[-1], x) for x in cleared[-1]
        }
        two = take(one, 2)
        if u not in one[-1]:
            assert two == one and take(two, 2) == two
        t = two[-1]
        third = take(two, 2)
        now = third[-1]
        path = [one, two, third]
        if d in now and tag(now, d)[1] == 3:
            third = take(third, 1)
        assert len(set().union(*(together - r[-1].keys() for r in path + [third]))) <= 1
        works.append(third)
        assert third[-1].keys() == together and speakers(third[-1]) == {who}
        votes = []
        if d in t and tag(t, d)[1] == 3:
            votes.append(1)
        if u in t and tag(t, u)[1] == 1:
            votes.append(2)
        assert votes
        assert (len(votes) == 2) == (row[1] and row[2] and row[3][1] == "retain")
        for vote in votes:
            end = take(two, vote)
            assert end[-1].keys() == together and speakers(end[-1]) == {who}
            assert len(set().union(*(together - r[-1].keys() for r in [one, two, end]))) <= 1
            concurrent.append(end)
            if vote == max(votes):
                prefer_u.append(end)
    assert len(prefer_u) == len(rows) and known(prefer_u) == {u}
    assert len(works) == (16 if uniform else 32)
    assert len(concurrent) == (18 if uniform else 36)
    assert known(works) == known(concurrent) == ({u} if uniform else set())
    # Other sites never change and the three starting records coincide.
    counts = finite([r for r in rows if r[0] == g])
    expected = [(3, 0, set()), (9, 0, set())]
    if uniform:
        expected.extend([(28, 0, set()), (95, 1, {2})])
    else:
        expected.extend([(29, 0, set()), (116, 0, set())])
    assert counts == expected, counts
    print("uniform" if uniform else "mixed allowed", len(works), len(concurrent),
          "frontiers and (outcome, reader) counts", counts)


if __name__ == "__main__":
    kinds = ["retain", "reset"]
    scheduled([(mode, mode) for mode in kinds], True)
    scheduled(list(product(kinds, repeat=2)), False)
