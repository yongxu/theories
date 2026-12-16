"""Common synchronous updates using only pushes and samples. No schedule of pairs."""

from itertools import product

from check_field import FOUR
from check_objections import SITES, VOTES, act, decide, episodes, shares, split, write
from check_pulse import push, sample, star
from check_raw import gain, path


def field_step(rows, v):
    parts = [push((n, (0,)*len(x), 0), x)[1] for n, x in zip(v, rows)]
    field = tuple(map(sum, zip(*parts)))
    return [sample((0, field, n), x)[2] for n, x in zip(v, rows)]


def history(rows, v, times, votes, n=2):
    log = [write(v, votes, times, 0)]
    for k in range(n):
        log.append(write(field_step(rows, log[-1]), votes, times, k+1))
    return [(vote if t <= n else None, seq)
            for vote, t, seq in zip(votes, times, zip(*log))]


def in_time(rows, t, n, i):
    return all(t[j]+(0 if i == j else 1 if gain(x, rows[i]) else 2) <= n
               for j, x in enumerate(rows))


def common_read(obs, degree):
    own, seq = obs
    if own:
        return None
    return decide(seq[-1]+degree*seq[-2], False)


def everyone():
    count = 0
    for n in range(3, 7):
        rows = star(n)
        for v in product(range(-2, 3), repeat=n):
            w = field_step(rows, v)
            z = field_step(rows, w)
            assert sum(v) == sum(w) == sum(z)
            assert all(x+(n-1)*y == sum(v) for x, y in zip(z, w))
            count += 1
    return count


def eligible():
    # Reuse the original arithmetic trials and compare their full action outcomes.
    cases = 0
    for rows, total, _, scene, result in episodes():
        for v in shares(total):
            for votes in VOTES:
                for t in ((0, 0, 0), (0, 1, 0), (0, 1, 2), (1, 2, 1)):
                    log = history(rows, v, t, votes)
                    for i in SITES:
                        if in_time(rows, t, 2, i):
                            act([common_read(log[i], 2)], any(votes), scene, result)
                            cases += 1
    return cases


def patterns(valid):
    # All combinations of absence masks, including empty and impossible families.
    return {family for family in range(256) if any(not (family & ~works) for works in valid)}


def unknown_losses():
    # A genuine zero, first attempt hit, old reverse direction. In that history
    # any actor seeing exactly the same local sequence under a veto is ruled out.
    rows, _, _, scene, result = next(e for e in episodes() if e[1] == 0)
    v = [0, 0, 0]
    checked = 0
    for t in product(range(4), repeat=3):
        logs = [history(rows, v, t, vote) for vote in VOTES]
        live = {i for i in SITES if all(logs[0][i] != log[i] for log in logs[1:])}
        assert live == {i for i in SITES if in_time(rows, t, 2, i)}
        possible = []
        by_reading = []
        for group in range(8):
            chosen = {i for i in live if group >> i & 1}
            expected = actual = 0
            for mask in range(8):
                remaining = {i for i in SITES if not (mask >> i & 1)}
                if len(chosen & remaining) == 1:
                    expected |= 1 << mask
                for vote, log in zip(VOTES, logs):
                    actions = [common_read(log[i], 2) for i in chosen & remaining]
                    if not any(vote) and sum(a is not None for a in actions) != 1:
                        break
                    act(actions, any(vote), scene, result)
                else:
                    actual |= 1 << mask
            possible.append(expected)
            by_reading.append(actual)
        assert patterns(possible) == patterns(by_reading)
        if t == (0, 0, 0):
            masks = patterns(possible)
            assert 1 in masks                               # everyone present, assigned
            assert (1 << 3 | 1 << 5 | 1 << 6) in masks     # any single survivor
            assert (1 | 1 << 1 | 1 << 2 | 1 << 4) not in masks
        checked += 256
    return checked


def missing_timetable():
    # One shared rule before an unknown timetable. Only the centre will be lost.
    rows, *_ = next(e for e in episodes() if e[1] == 0)
    zero, surviving = [0]*3, (0, 2)
    either = ((1, 0, 0), (0, 0, 1))
    quiet = [history(rows, zero, t, VOTES[0]) for t in either]
    assert quiet[0] == quiet[1]
    possible = []
    for t, seen in zip(either, quiet):
        opposed = [history(rows, zero, t, v) for v in VOTES[1:]]
        possible.append({i for i in surviving if all(seen[i] != o[i] for o in opposed)})
    assert possible == [{0}, {2}] and not set.intersection(*possible)
    return possible


def own_time():
    two = [(1, 0, 0), (0, 0, 1)]
    three = [(2, 0, 1), (1, 0, 2), (1, 0, 1)]
    rows, *_ = next(e for e in episodes() if e[1] == 0)
    possible = {(i, j) for i in (0, 2) for j in (1, 2)}
    choices = []
    for bits in product((0, 1), repeat=len(possible)):
        use = dict(zip(sorted(possible), bits))
        works = set()
        for k, t in enumerate(three):
            quiet = history(rows, [0]*3, t, VOTES[0], 3)
            opposed = [history(rows, [0]*3, t, v, 3) for v in VOTES[1:]]
            active = [i for i in (0, 2) if use[i, t[i]]]
            if len(active) == 1 and all(quiet[active[0]] != x[active[0]] for x in opposed):
                works.add(k)
        choices.append(works)
    assert set.union(*choices) == {0, 1, 2} and max(map(len, choices)) == 2
    count = 0
    for rows, total, _, scene, result in episodes():
        for v, votes in product(shares(total), VOTES):
            for t in two + [(0, 1, 0)]:
                log = history(rows, v, t, votes)
                surviving = SITES if t[1] else (0, 2)
                commands = [common_read(log[i], 2) if t[i] == 1 else None for i in surviving]
                act(commands, any(votes), scene, result)
                count += 1
    return count


def with_six():
    ids = (0, 1, 5)

    def restrict(v):
        return [v[i] for i in ids]

    count = 0
    for move in ((0, 2), (2, 0)):
        _, after = path(FOUR, [(0, 1), move, (move[0], 3)], live=True)
        rows = split(split(after, 3), 0)
        for outside, votes in product(product((-1, 0, 2), repeat=3), product((0, 1), repeat=6)):
            initial = [2, -4, *outside, 1]
            times = [0, 1, 0, 2, 4, 0]
            log = history(rows, initial, times, votes, 4)
            small = history(*map(restrict, (rows, initial, times, votes)), n=4)
            assert restrict(log) == small
            count += 1
    return count


if __name__ == "__main__":
    print("Read the same sum after two simultaneous updates:", everyone())
    print("Timely local decisions checked against the original scene:", eligible())
    print("Release times and possible loss families:", unknown_losses())
    print("Possible actors before intersecting the two timetables:", missing_timetable())
    print("With own time remembered:", own_time())
    print("Six-site histories restricted to the three descendants:", with_six())
