"""Check changing participants by reconstructing every incoming bit.

Use full receive lists and set operations, independent of the saturating
registers used in the proof. No name occurs in the local response rule.
"""
from itertools import permutations

from check_local_choice import start, ways
from check_participants import act, mul


def apply(log, calls):
    log = log.copy()
    tape = []
    for x, y in calls:
        hit, t = act(frozenset(log), (x, y))
        tape.append(hit)
        if not hit:
            continue
        prior, a = log[x]
        other, b = log[y]
        log[x] = True, a
        log[y] = other, b + (prior,)
        z = mul(x, y)
        if z in t:
            log[z] = False, ()
        else:
            del log[z]
        assert t == log.keys()
    return log, tape


def speakers(log):
    return {x for x, (sent, heard) in log.items()
            if sent and len(heard) >= 2 and all(heard)}


def packed(log):
    return frozenset((x, sent, min(len(heard), 2) if all(heard) else 3)
                     for x, (sent, heard) in log.items())


def handle(log, pair):
    z = mul(*pair)
    first, = speakers(log)
    here, tape = apply(log, [(first, z)])
    assert tape == [z in log] and log.keys() <= here.keys()
    out, second = apply(here, [(first, z) if tape[0] else pair])
    assert all(second) and log.keys() | {z} == out.keys()
    assert speakers(out) == {first}
    return out


def replacements(stock, pairs):
    """Recover the production pairs from the old schedules."""
    options = {}
    for key, calls in ways(stock, pairs):
        birth, = [p for p in calls if mul(*p) == key]
        left, right = (key, birth[1]), (birth[0], key)
        options[key] = (birth, left, right)
    assert len(options) == 8
    return options


def alternative_orders(stock, pairs, options):
    for k, seq in ways(stock, pairs):
        birth, left, right = options[k]
        for order in sorted(set(permutations((left, left, right, right)))):
            queue = iter(order)
            yield k, [next(queue) if c in (left, right) else c for c in seq]


def start_of_test():
    source, making, s, pairs = start()
    old, tape = apply(dict.fromkeys(source, (False, ())), making)
    assert all(tape) and old.keys() == s
    return old, s, pairs, replacements(s, pairs)


def contrasting():
    old, s, pairs, options = start_of_test()
    (b, g), (a, h) = pairs
    q = mul(h, b)
    d = mul(h, q)
    c = mul(q, d)
    f = mul(q, g)
    k = mul(h, g)
    birth, left, right = options[k]
    m = mul(*right)
    other, = [p for p in [(m, x) for x in s]
              if mul(*p) == mul(*pairs[0]) and mul(p[1], p[0]) != mul(*p)]
    log, tape = apply(old, [pairs[1], other, birth, left, left, right, right])
    assert all(tape) and speakers(log) == {k}
    return log, k, (a, h), (c, f), (h, g)


def check():
    old, stock, pairs, options = start_of_test()
    schedules = 0
    states = {}
    for k, seq in alternative_orders(stock, pairs, options):
        log, _ = apply(old, seq)
        assert speakers(log) == {k}
        assert stock | {k} <= log.keys() <= stock | {k} | {mul(*p) for p in pairs}
        states[packed(log)] = (log, k)
        schedules += 1
    assert schedules == 1008
    before = len(states)
    pending = list(states.values())
    rests = {}
    while pending:
        log, k = pending.pop()
        for pair in pairs:
            changed, tape = apply(log, [pair])
            assert all(tape) and mul(*pair) in log.keys() ^ changed.keys()
            for alt in (changed, handle(log, pair)):
                x = packed(alt)
                assert speakers(alt) == {k}
                if x not in states:
                    states[x] = (alt, k)
                    pending.append((alt, k))
        rest, tape = apply(log, [options[k][0]])
        assert all(tape) and rest.keys() == log.keys() - {k} and not speakers(rest)
        if packed(rest) in rests:
            continue
        rests[packed(rest)] = rest
        for new, (birth, left, right) in options.items():
            for order in set(permutations((left, left, right, right))):
                alt, tape = apply(rest, [birth, *order])
                assert all(tape) and alt.keys() == rest.keys() | {new}
                assert speakers(alt) == {new}
                x = packed(alt)
                if x not in states:
                    states[x] = (alt, new)
                    pending.append((alt, new))
    print(f"{schedules} schedules, {before} initial configurations, "
          f"{len(states)} reachable between rounds, {len(rests)} intervening vacancies")
    log, k, p, q, _ = contrasting()
    for expected in (False, True):
        log, tape = apply(log, [p])
        if not expected:
            separate, other = apply(contrasting()[0], [q])
        else:
            separate, other = apply(separate, [q])
        assert tape == other == [True] and log.keys() == separate.keys()
        assert (mul(*p) in log) == expected
    assert speakers(log) == {k} and speakers(separate) == {k, q[1]}
    print("Same material throughout two returns. One speaker versus two.")


if __name__ == "__main__":
    check()
