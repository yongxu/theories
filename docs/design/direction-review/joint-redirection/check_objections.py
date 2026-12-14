"""Replay the actual attempts, signed field, division, local votes and final command."""

from itertools import product

from check_attempts import A, attempt, make
from check_field import FOUR, apply, inject
from check_raw import gain, path
from check_turns import simulate

# The two trials are for stored powers 4 and 6. A successful trial toggles A.
CALLS = [((n, 1), (-n, -1)) for n in (4, 6)]
SITES = range(3)  # left, centre, right
VOTES = tuple(product((0, 1), repeat=3))


def split(rows, i):
    unit = (1,) + (0,)*len(rows[i])
    return [unit] + [(-int(k == i), *row) for k, row in enumerate(rows)]


def episodes():
    _, states = make((2, 4, 6))
    for case, scene in enumerate(states[1:]):
        result = scene
        bits = []
        for pair in CALLS:
            result, hit = attempt(result, *pair)
            bits.append(int(hit))
        assert result == scene - {A} and bits == [1-case, case]
        for forward in (True, False):
            pair = (0, 2) if forward else (2, 0)
            moves, after = path(FOUR, [(0, 1), pair, (pair[0], 3)], live=True)
            assert after[3] == (0,)
            both = split(split(after, 3), 0)
            rows = [both[i] for i in (0, 1, 5)]
            assert all(gain(x, y) == 0 for x in rows for y in both[2:5])
            for hidden in range(-2, 3):
                v = tuple(gain(row, (-hidden,)) for row in FOUR)
                for move, site, note in zip(moves, (0, 3, 3), (bits[0], bits[1], 0)):
                    v = inject(apply(v, [move]), note, site)
                assert v[3] == (bits[1]-bits[0] if forward else bits[1])
                yield rows, v[3], forward, scene, result


def shares(total):
    for first, second in product(range(-2, 3), repeat=2):
        yield [second, first-second, total-first]


def write(v, votes, times, n):
    return [x + (3*b if t == n else 0) for x, b, t in zip(v, votes, times)]


def collect(rows, v, trials, times, votes):
    log = [write(v, votes, times, 0)]
    for k, pair in enumerate(trials):
        _, u, _ = simulate(rows, log[-1], [pair], inward=True)
        log.append(write(u, votes, times, k+1))
    return list(zip(*log))


def decide(x, same):
    if x == -1 or (not same and x == 0):
        return CALLS[0]
    return CALLS[1] if x == 1 else None


def act(commands, veto, scene, result):
    issued = [c for c in commands if c is not None]
    if veto:
        assert not issued
        final = result
    else:
        assert len(issued) == 1
        final, hit = attempt(result, *issued[0])
        assert hit
    assert final == (result if veto else scene)


def test_objections():
    count = 0
    for rows, total, forward, scene, result in episodes():
        for v, votes in product(shares(total), VOTES):
            for x, y in ((0, 2), (2, 0)):
                times = [0, 2, 0]
                times[y] = 1
                log = collect(rows, v, ((x, 1), (y, 1)), times, votes)
                end = [a[-1] for a in log]
                assert end == [0, total+3*sum(votes), 0]
                named = [None, decide(end[1], False), None]
                act(named, any(votes), scene, result)
                if forward:
                    act([decide(z, True) for z in end], any(votes), scene, result)
                count += 1
    return count


def windows():
    # Compare the entire local histories when one vote is changed.
    rows, total, _, _, _ = next(episodes())
    v = [2, -1, total-1]
    tested = good = 0
    for schedule in product(product(SITES, repeat=2), repeat=2):
        for t in product(range(4), repeat=3):
            logs = [collect(rows, v, schedule, t, votes) for votes in VOTES]
            can = []
            for i in SITES:
                def observed(k):
                    own = VOTES[k][i] if t[i] <= 2 else None
                    return own, logs[k][i]
                can.append(all(observed(0) != observed(k) for k in range(1, len(logs))))
            expected = t[1] <= 2 and all(
                any(t[i] <= k and pair == (i, 1) for k, pair in enumerate(schedule))
                for i in (0, 2))
            assert can == [False, expected, False]
            good += int(expected)
            tested += 1
    assert (tested, good) == (5184, 12)
    return tested, good


if __name__ == "__main__":
    print("Actual restorations or abstentions:", test_objections())
    print("Two slots and private decision times, viable:", windows())
