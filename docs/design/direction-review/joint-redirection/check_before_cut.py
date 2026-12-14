"""Last old contact, two allocations, local timing, six writers and a real final attempt."""

from itertools import product

from check_attempts import A, attempt, make
from check_field import FOUR, apply, inject
from check_objections import CALLS, SITES, VOTES, act, decide, shares, split
from check_raw import gain, path
from check_replies import strong
from check_shared_field import history

HEIRS = (0, 1, 5)
QUIET = (0, 0, 0)


def before(c, hidden=0):
    _, states = make((2, 4, 6))
    for case, scene in enumerate(states[1:]):
        end = scene
        bits = []
        for call in CALLS:
            end, hit = attempt(end, *call)
            bits.append(int(hit))
        assert bits == [1-case, case] and end == scene - {A}
        for forward in (True, False):
            move = (0, 2) if forward else (2, 0)
            steps, stock = path(FOUR, [(0, 1), move, (move[0], 3)], live=True)
            rows = split(split(stock, 3), 0)
            data = tuple(gain(row, (-hidden,)) for row in FOUR)
            data = inject(apply(data, steps[:1]), bits[0], 0)
            data = inject(apply(data, steps[1:2]), bits[1], 3)
            for old in (False, True):
                sent = inject(data, c if old else 0, move[0])
                final = apply(sent, steps[2:])
                assert final[3] == bits[1] + (-(bits[0] + c*old) if forward else c*old)
                yield scene, end, old, rows, final


def simultaneous():
    # Compare actual full command outcomes with the stricter requirement not to try.
    changed, tried, trials = set(), set(), 0
    for c in range(-12, 13):
        for scene, end, old, rows, w in before(c):
            for v, votes in product(shares(w[3]), VOTES):
                log = history([rows[i] for i in HEIRS], v, QUIET, votes)
                for own, seq in log:
                    cmd = None if own else decide(seq[-1]+2*seq[-2], False)
                    result = end if cmd is None else attempt(end, *cmd)[0]
                    if old or any(votes):
                        if cmd is not None:
                            tried.add(c)
                        if result != end:
                            changed.add(c)
                    else:
                        assert result == scene
                    trials += 1
    assert tried == set(range(-8, 9))
    assert changed == {-7, -6, -4, -3, -1, 0, 2, 3, 5, 6}
    assert 1 in tried - changed and 3 in changed
    return trials, sorted(changed)


def indistinguishable():
    # Only a single past and direction. Each failed cell must be explained
    # by an actual pair with identical local records, not by the decoder failing.
    left, right = list(before(3))[:2]
    assert not left[2] and right[2] and left[0] == right[0]
    rows = [left[3][i] for i in HEIRS]
    good = [0, 0]
    count = 0
    for t in product(range(4), repeat=3):
        for n in range(6):
            unopposed, opposed = set(), set()
            for old, w in ((False, left[-1]), (True, right[-1])):
                total = w[3]
                for x, y in [(0, 0), (total, 0), (0, -3), (0, -4)]:
                    v = (x, y, total-x-y)
                    for votes in VOTES:
                        obs = history(rows, v, t, votes, n)
                        dest = opposed if old or any(votes) else unopposed
                        dest.update(enumerate(obs))
            for same in (False, True):
                a, b = unopposed, opposed
                if same:
                    a, b = ({obs for _, obs in s} for s in (a, b))
                wait = 2 if same else 1
                possible = (wait <= t[0] <= n-2 and 2 <= t[1] <= n-1
                            and wait <= t[2] <= n-2)
                assert a.isdisjoint(b) == possible, (t, n, same, possible)
                good[same] += possible
                count += 1
    return count, good


def issue(row, available, opposed):
    if not opposed:
        return available
    return max(available, 2 if strong(3, row) else 1)


def read(row, obs):
    own, (x, y, z, *rest) = obs
    if own:
        return None
    last, previous = rest[-1], (rest[-2] if len(rest) > 1 else z)
    final = last + 2*previous
    first, second = y+2*x, z+2*y
    initial = first if strong(first-second, row) else second
    return decide(final, False) if initial == final else None


def six_writers():
    cases = 0
    clocks = list(product(range(2), range(3), range(2))) + [(3, 4, 2)]
    for hidden in (-2, 0, 2):
        for scene, end, old, rows, w in before(3, hidden):
            for first, second in ((0, 0), (1, -2), (-1, 2), (w[3], 0)):
                v = [second, first-second, *w[:3], w[3]-first]
                for votes, ready in product(VOTES, clocks):
                    n = max(3, ready[0]+2, ready[1]+1, ready[2]+2)
                    all_votes = [votes[0], votes[1], 1-votes[0], votes[2], 1, votes[2]]
                    avail = [ready[0], ready[1], 0, n, n+1, ready[2]]
                    t = [issue(*args) for args in zip(rows, avail, all_votes)]
                    log = history(rows, v, t, all_votes, n)
                    for i in HEIRS:
                        act([read(rows[i], log[i])], old or any(votes), scene, end)
                        cases += 1
    return cases


def non_amplifying():
    # No role cue or private probe at the decoder. The timetable is given.
    count = 0
    for scene, end, old, rows, w in before(3):
        for x, y in product(range(-4, 5), repeat=2):
            v = [x, y, w[3]-x-y]
            for votes in VOTES:
                stop = old or any(votes)
                if not stop and min(v) < min(0, w[3]):
                    continue
                log = history([rows[i] for i in HEIRS], v, (1, 2, 1), votes, 3)
                for own, (a, b, c, d) in log:
                    final = d+2*c
                    blocked = own or c+2*b != final or b+2*a < 3*min(0, final)
                    act([None if blocked else decide(final, False)], stop, scene, end)
                    count += 1
    return count


def no_two_round_rule():
    # These three histories each allocate everything to the right.
    basic, old = list(before(3))[:2]
    rows = [basic[3][i] for i in HEIRS]
    start, earlier = [0, 0, basic[4][3]], [0, 0, old[4][3]]
    assert (start, earlier) == ([0, 0, -1], [0, 0, -4])
    no = history(rows, start, QUIET, QUIET)
    left_only = (1, 0, 0)
    for delay in (1, 2, 3):
        if_late = history(rows, start, (delay, 0, 0), left_only)
        assert if_late[2] == no[2]
    # Left's row, initial value and opinion are unchanged, forcing the
    # same immediate decision to write when the old sender also objected.
    both = history(rows, earlier, QUIET, left_only)
    assert both[1] == no[1]
    return no[1]


if __name__ == "__main__":
    print("Commands checked and old writes allowing a wrong outcome:", simultaneous())
    print("Timetable tests, possible by position or without:", indistinguishable())
    print("Six writers, same private tests, actual restoration or abstention:", six_writers())
    print("No probe at decision under a lower bound on quiet shares:", non_amplifying())
    print("Centre's identical observations in the two-round obstruction:", no_two_round_rule())
