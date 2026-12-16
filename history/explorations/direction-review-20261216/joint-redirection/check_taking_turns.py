"""Explore every order of local attempts, including either order of tests."""
from functools import lru_cache
from itertools import combinations, permutations, product

from check_attempts import A, B, attempt, check, compose, make
from check_before_cut import HEIRS, before, history, issue, read
from check_objections import VOTES, CALLS
from check_partners import partner, across, r

NAMES = (2, 4, 6)


def successors(s, me, progress, i, j):
    """Only my progress, my sign and my last hit or miss advance my program."""
    if progress == "ready":
        u, hit = attempt(s, B, r(me))
        check(hit, me)
        yield u, frozenset(NAMES) - {me}
    elif isinstance(progress, frozenset) and progress:
        for other in progress:
            u, hit = attempt(s, *across(other-1, me-1))
            yield u, None if hit else progress - {other}
    elif progress == frozenset():
        c = partner(max(i, j)), partner(min(i, j))
        u, hit = attempt(s, *c)
        yield u, c if hit else across(i, j)
    elif progress == "release":
        u, hit = attempt(s, B, r(me))
        check(hit, me)
        yield u, None
    elif progress is not None:
        u, hit = attempt(s, *progress)
        check(hit, (s, progress))
        yield u, "release"


def schedules(initial, participants, i, j):
    target = initial | {partner(j)}

    @lru_cache(maxsize=None)
    def visit(s, states):
        check(initial <= s and A not in s, (initial, s, states))
        if not any(p is not None for p in states):
            check(s == target, (s, target))
            return 1, 0, 0
        count, low, high = 0, 100, 0
        for k, (me, progress) in enumerate(zip(NAMES, states)):
            for u, p in successors(s, me, progress, i, j):
                ways, m, n = visit(u, states[:k] + (p,) + states[k+1:])
                count += ways
                low, high = min(low, m+1), max(high, n+1)
        check(count and high <= 6*len(participants), (count, high))
        return count, low, high

    return visit(initial, tuple("ready" if k in participants else None for k in NAMES))


def all_orders():
    home, scenes = make(NAMES)
    answers = {}
    for i, j in permutations(NAMES, 2):
        for size in range(1, 4):
            for subset in combinations(NAMES, size):
                u = scenes[NAMES.index(i)] - {A}
                answers[i, j, subset] = schedules(u, subset, i, j)
                check(schedules(u | {partner(j)}, subset, i, j) == answers[i, j, subset], subset)
        check(home - {A} == {B, r(2), r(4), r(6)}, home)
    for size in range(1, 4):
        results = {v for (_, _, subset), v in answers.items() if len(subset) == size}
        print(f"Participants {size}, (schedules, least calls, most calls) {sorted(results)}")
    return answers


def from_field(answers):
    count = 0
    for scene, start, old, rows, w in before(3):
        tags = [4 - 2*sum(rows[i]) for i in HEIRS]
        check(tuple(tags) == NAMES, tags)
        for a, b in ((0, 0), (1, -2), (w[3], 0)):
            shares = [b, a-b, *w[:3], w[3]-a]
            for votes in VOTES:
                all_votes = [votes[0], votes[1], 1, 0, 1, votes[2]]
                t = [issue(row, 0, bit) for row, bit in zip(rows, all_votes)]
                log = history(rows, shares, t, all_votes, 3)
                for survivors in product((False, True), repeat=3):
                    if not any(survivors):
                        continue
                    decision = {read(rows[x], log[x]) for x, live in zip(HEIRS, survivors) if live}
                    check(len(decision) == 1, decision)
                    cmd = decision.pop()
                    if old or any(votes):
                        check(cmd is None, cmd)
                    else:
                        i = (4, 6)[CALLS.index(cmd)]
                        subset = tuple(x for x, live in zip(tags, survivors) if live)
                        check((i, 10-i, subset) in answers and partner(i) in start, (i, start))
                    count += 1
    print("Actual six-site readings, objections and survivor sets:", count)


def what_breaks():
    _, scenes = make(NAMES)
    start = scenes[1] - {A}
    first = attempt(start, B, r(2))[0]
    two = attempt(first, B, r(4))[0]
    lo, hi = across(3, 1), across(1, 3)

    # Each site uses the other's sign and an existing translation.
    # Withdrawals attempted one at a time leave one sign.
    u, hit = attempt(two, *lo)
    v, echo = attempt(u, *hi)
    check(hit and not echo and v == start | {partner(3)}, v)
    # If both read before either toggle commits, both withdraw.
    delayed = two
    for pair in (lo, hi):
        _, yes = attempt(two, *pair)
        check(yes, pair)
        delayed = delayed ^ {compose(*pair)}
    check(delayed == start and partner(6) not in delayed, delayed)

    # Stop the first participant immediately after it raises its sign.
    # The second one can leave, and the first must still finish.
    alone, lost = attempt(two, *hi)
    check(lost and alone == first and partner(6) not in alone, alone)

    # Extra adjacent powers need not provide fresh signs.
    _, extended = make((2, 3, 4, 6))
    s = extended[0] - {A}
    t, happened = attempt(s, B, r(3))
    check(happened and t == s - {partner(2)}, t)
    return len(delayed - start), len(alone - start), len(s - t)


if __name__ == "__main__":
    from_field(all_orders())
    print("Stale withdrawals, interrupted signs, original losses:", what_breaks())
