"""Recheck what the local tag lost and whether fixed order was decisive.

The 1,014 tests already restore the materials and the previous single
respondent on either history. Give both later schedules *all* orders of
their own opportunities. One order must work for every case of a test.
"""
from itertools import permutations

from check_discovery import during
from check_later_evidence import (
    a, b, c, d, f, g, h, v, B, before, plans, qualify, cases, scene, carry, speakers, mul, tag, reading,
)


def records():
    origins = before()
    for method, schedule in (("B", "PQRP"), ("K", "PQQP")):
        lists = [set(), set()]
        tags = [set(), set()]
        parity, count = [set(), set()], [set(), set()]
        collisions = 0
        for who, law, event, start in cases(True):
            log, _, _ = carry(start, law, method, schedule)
            i = int(v in log)
            lists[i].add(log[a])
            tags[i].add(tag(log, a))
            if speakers(log) != {who}:
                collisions += 1
            if method == "K":
                heard = log[a][1]
                assert bool(i) == (tag(log, a)[1] == 3 and heard[-1])
            else:
                local = origins[who]
                assert not local[a][0]
                n = 0
                for p in ((a, f), (a, f), (a, mul(a, f))):
                    local, _, hit = during(local, {}, p, law)
                    n += hit
                # The optional cleanup (h,a) and all interruptions
                # have no further sends by a.
                first, _, _ = carry(start, law, method, "P")
                _, _, hit = during(first, {}, (a, mul(B, v)), law)
                n += hit
                parity[i].add((tag(log, a), n % 2))
                count[i].add((tag(log, a), n))
        assert collisions == 2
        assert tags[0] & tags[1]
        if method == "B":
            assert lists[0] & lists[1] == {(True, ()), (True, (True,))}
            assert parity[0] & parity[1] == {((True, 1), 0)}
            assert count[0].isdisjoint(count[1])
        else:
            assert lists[0].isdisjoint(lists[1])
            assert tags[0] & tags[1] == {(True, 3)}
        print(method, "incoming overlap", lists[0] & lists[1], "tags", tags[0] & tags[1],
              "collisions", collisions)


def orders():
    origins = before()
    tests = []
    for p in plans():
        end = qualify(p, origins)
        if end is not None:
            tests.append((p, end))
    assert len(tests) == 1014
    counts = {}
    for method, schedule in (("B", "PQRPD"), ("K", "PQQPD")):
        winners = {}
        for seq in sorted(set(permutations(schedule))):
            memo = {}
            worked = set()
            for plan, end in tests:
                for (who, law), start in end.items():
                    key = (who, law, frozenset((i, tag(start, i)) for i in start))
                    if key not in memo:
                        memo[key] = True
                        for event in (None, (c, f), (h, c), (f, a)):
                            first = scene(law, False, event, start)
                            out, _, flags = carry(first, law, method, seq)
                            if flags or speakers(out) != {who}:
                                memo[key] = False
                                break
                    if not memo[key]:
                        break
                else:
                    worked.add(plan)
            if worked:
                winners["".join(seq)] = worked
        print(method, {label: len(ws) for label, ws in winners.items()})
        counts[method] = set.union(*winners.values())
        assert set(winners) == ({"PQPDR", "PQPRD", "PQRPD"} if method == "B" else {"PQQPD"})
        assert all(good == counts[method] for good in winners.values())
    for name, good in [*counts.items(), ("both", counts["B"] & counts["K"])]:
        hear = 0
        solo = []
        for plan, end in tests:
            if plan in good:
                who = reading(end)
                hear += bool(who)
                if who & set.intersection(*map(set, plan)):
                    solo.append(plan)
        assert (len(good), hear, len(solo)) == {
            "B": (92, 70, 1), "K": (275, 238, 3), "both": (51, 43, 1),
        }[name]
        if name == "both":
            assert solo == [((b, d), (b, d), (b, mul(b, d)), (g, b))]
        print(name, len(good), hear, len(solo))


if __name__ == "__main__":
    records()
    orders()
