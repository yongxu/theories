"""Exact finite checks, no sampling. Reuses the actual permission witness."""
import importlib.util
from itertools import product
from pathlib import Path

SPEC = importlib.util.spec_from_file_location("permission", Path(__file__).resolve().parents[1] /
                                               "permission" / "check.py")
prior = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(prior)
SLOTS = tuple(prior.questions())
BITS = (0, 1)


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def r(x):
    return sum(x) % 59


def mark(x, rule, carry=False):
    a, b = x
    return int(a > b) if rule else int(a + b >= 59) if carry else (a + b) % 2


def pick(x, u, v, family):
    other = r(x) in (11, 13) if family == "unseen" else r(x) % 3 != 0
    return v if other else u


def answer(x, y, u, v, family="unseen"):
    return (mark(x, pick(x, u, v, family), family == "thirds")
            ^ mark(y, pick(y, u, v, family), family == "thirds"))


def full_menu(tri, u, v, family):
    x, y, z = tri
    return tuple(answer(x, candidate, u, v, family) for candidate in (y, z))


def check_history():
    prior.check_slots()
    early = {point for tri in SLOTS[:39] for x in tri for point in (x, x[::-1])}
    require({r(x) for x in early}.isdisjoint({11, 13}))
    for u in BITS:
        # Pointwise equality is stronger than any combination of earlier comparisons.
        for item in early:
            require(mark(item, pick(item, u, 0, "unseen")) ==
                    mark(item, pick(item, u, 1, "unseen")))
        for family in ("unseen", "thirds"):
            for v in BITS:
                for i in range(19, 39):
                    d = full_menu(SLOTS[i], u, v, family)
                    require(d == ((1-u, u) if i == 19 else (1, 1)), family, i)
                for i in (39, 40):
                    require(full_menu(SLOTS[i], u, v, family) == (1-v, v))
        # The first version uses carry as the first column. On the actual middle
        # items, even the individual marks agree. A new reversed input can break it.
        for tri in SLOTS[20:39]:
            require(all(mark(x, 0, True) == mark(x, 1) for x in tri))
        x = SLOTS[26][0]
        require(x == (0, 26))
        for v in BITS:
            require(answer(x, x[::-1], u, v, "thirds") == v)
            require(answer(*SLOTS[0][:2], u, v, "thirds") == v)
    return len(early)


def check_probes():
    x, y = SLOTS[19][0], SLOTS[19][2]
    z, w = (0, 11), (11, 0)
    require((x, y) == ((2, 7), (6, 3)))
    for u, v in product(BITS, repeat=2):
        require(answer(x, y, u, v) == u)
        require(answer(z, w, u, v) == v)
        require(answer(x, z, u, v) == u ^ v)
        require(answer(y, z, u, v) == v)
        # For every residue-wide complement, two cross questions cancel the offsets.
        for b9, b11 in product(BITS, repeat=2):
            q1 = answer(x, z, u, v) ^ b9 ^ b11
            q2 = answer(y, w, u, v) ^ b9 ^ b11
            require(q1 ^ q2 == u ^ v)
        # Every single uncalibrated cross bit can be either answer on this same site.
        for lhs, rhs in product(BITS, repeat=2):
            require({lhs ^ rhs ^ offset for offset in BITS} == set(BITS))
    # Without a promise linking the two target residues, four choices are needed.
    optimum = set()
    for v11, v13 in product(BITS, repeat=2):
        winners = []
        for i, v in ((39, v11), (40, v13)):
            row = full_menu(SLOTS[i], 0, v, "unseen")
            winners.append(row.index(1))
            residue = r(SLOTS[i][0])
            require(answer((0, residue), (residue, 0), 0, v) == v)
        optimum.add(tuple(winners))
    require(len(optimum) == 4)
    return sorted(optimum)


def reverse_test(items):
    """The chooser needs only permission to reverse the input and the target pool."""
    return next(((x, x[::-1]) for x in items if x[0] != x[1]), None)


def check_reverse():
    # No particular probe pair or alignment is handed to the chooser.
    count = 0
    for residue in range(59):
        pool = [(a, (residue - a) % 59) for a in range(59)]
        require(reverse_test(pool) is not None)
        for x in pool:
            pair = reverse_test([x])
            if pair is None:
                require(x == x[::-1])
                continue
            a, b = pair
            for col in BITS:
                for flip in BITS:
                    inferred = (mark(a, col) ^ flip) ^ (mark(b, col) ^ flip)
                    require(inferred == col)
            count += 1
    # A symmetric rule outside the two-column family can reverse the decision.
    old, left, right = SLOTS[39]
    changed = {left, right, left[::-1], right[::-1]}

    def alternate(x):
        return mark(x, 0) ^ int(x in changed)

    require(all(alternate(x) == mark(x, 0) for tri in SLOTS[:39] for x in tri))
    for x in product(range(59), repeat=2):
        require(alternate(x) == alternate(x[::-1]))
    require(tuple(alternate(old) ^ alternate(y) for y in (left, right)) == (0, 1))
    require(full_menu(SLOTS[39], 0, 0, "unseen") == (1, 0))
    return count


if __name__ == "__main__":
    print("Earlier ordered inputs including reversals:", check_history())
    print("Optima without a shared rule for 11 and 13:", check_probes())
    print("Non-diagonal inputs whose reversal identifies the column:", check_reverse())
