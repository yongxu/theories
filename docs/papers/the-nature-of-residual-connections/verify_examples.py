"""Exact finite checks for the ruler examples. Standard library, no training."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def check(ok, name):
    if not ok:
        raise ValueError(name)


def lamp():
    # Any fixed integral shift has one of these five effects on 1,2,3,4.
    starts = range(1, 5)
    cuts = [tuple(x > k for x in starts) for k in range(5)]
    for n in (1, 2, 3):
        best = max(len(set(zip(*tests))) for tests in product(cuts, repeat=n))
        check(best == n + 1, f"fixed, {n} observations")
    replies = set()
    for x in starts:
        y = x - 2
        z = y - 1 if y > 0 else y + 1
        replies.add((y > 0, z > 0))
    check(len(replies) == 4, "adaptive second shift")
    print("Four starts: fixed shifts need three readings, feedback needs two.")


X = (0, 1, 3, 5, 7, 8)
W = {x: -3 * (x // 3) for x in X}
Y = {x: x + W[x] for x in X}
large = {x: x == max(z for z in X if Y[z] == Y[x]) for x in X}
# Integer masses, with a common denominator of 12.
P = {x: 1 if large[x] else 3 for x in X}
Q = {x: 4 - P[x] for x in X}


def experiment(record):
    """Unlabelled list of the two probability masses at each possible output."""
    counts = Counter()
    for x in X:
        counts[record[x], 0] += P[x]
        counts[record[x], 1] += Q[x]
    return sorted((counts[r, 0], counts[r, 1]) for r in set(record.values()))


def evidence(record):
    """exp(12 D(P_record || Q_record)), exactly rational."""
    return prod(Fraction(p, q) ** p for p, q in experiment(record))


def decides(record, question):
    return len(set(record.values())) == len({(record[x], question(x)) for x in X})


def codes(inputs, size):
    keys = sorted(set(inputs.values()))
    for marks in product(range(size), repeat=len(keys)):
        table = dict(zip(keys, marks))
        yield {x: (Y[x], table[inputs[x]]) for x in X}


def handoff():
    full = 3 ** 6
    partial = 3 ** 4
    identity = {x: x for x in X}
    check(evidence(identity) == full and evidence(Y) == 1, "original and endpoint KL")
    check(Counter(map(evidence, codes(W, 2))) == {1: 2, partial: 6}, "eight action codes")
    for inputs, size, count in ((W, 2, 0), (W, 3, 6), (identity, 2, 8)):
        trials = list(codes(inputs, size))
        for r in trials:
            check((evidence(r) == full) == (len(set(r.values())) == 6), "this P,Q only")
        check(sum(evidence(r) == full for r in trials) == count, "recovering codes")
        print(f"{len(set(inputs.values()))} inputs, {size} symbols: {count}/{len(trials)} recover.")
    single = {w: {x: (Y[x], W[x] == w) for x in X} for w in set(W.values())}
    check(all(experiment(r) == experiment(single[0]) for r in single.values()),
          "same binary experiment up to output permutation")
    check({w for w, r in single.items() if decides(r, lambda x: x == 7)} == {0, -6},
          "the new question")
    check(decides(single[-3], lambda x: x in (3, 5)), "the earlier question")
    # The writer can learn this one bit before moving. The transmitted bit
    # then depends only on this bit and the action.
    side = {x: (W[x], x % 3 == 0 if W[x] == -3 else None) for x in X}
    check(decides(side, large.get), "one extra observation for the writer")
    check(evidence({x: (Y[x], large[x]) for x in X}) == full, "one transmitted bit")
    # The reader requests a reply only in row 1. Its request is not charged.
    messages = {x: (int(W[x] == -3),) + ((int(W[x] != 0),) if Y[x] == 1 else ()) for x in X}
    check(evidence({x: (Y[x], messages[x]) for x in X}) == full, "second reply")
    for weights in (P, Q):
        cost = sum(Fraction(weights[x], 12) * len(messages[x]) for x in X)
        check(cost == Fraction(4, 3) and max(map(len, messages.values())) == 2, "cost")
    print("KL: best action bit = ln(3)/3, full = ln(3)/2. Replies: mean 4/3, max 2 bits.")


if __name__ == "__main__":
    lamp()
    handoff()
