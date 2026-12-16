"""Direct policy search, with independent tests of both endpoint readings.

States use masks for r^i and sr^i. The search sees only success/failure.
It need not grow a preparation first, nor undo it at the end. It can
stop on different answers at different times, and can remove anything
outside the protected set.
"""
from functools import lru_cache
from itertools import product


def search(m):
    unit = [1 << i for i in range(2*m)]

    def times(x, y):
        i, j = x % m, y % m
        return unit[(j-i if y >= m else j+i) % m + (m if (x >= m) ^ (y >= m) else 0)]

    calls = {(unit[x] | unit[y], times(x, y))
             for x, y in product(range(2*m), repeat=2) if times(x, y) != times(y, x)}

    @lru_cache(None)
    def live(t):
        return tuple((needed, value) for needed, value in calls if needed & t == needed)

    def accepts(s, z, protected, limit, cap=None, exact=False, peak=None):
        target = s | z
        allowed = target.bit_count() + cap if cap is not None else 2*m

        def at_end(t):
            return (t == target if exact else t & z and t.bit_count() <= allowed)

        @lru_cache(None)
        def decide(a, b, n):
            if protected & ~(a & b):
                return False
            size = max(a.bit_count(), b.bit_count())
            if peak is not None and size > peak:
                return False
            if at_end(a) and at_end(b):
                return True
            if not n or size > allowed + n:
                return False
            if exact and max((a ^ target).bit_count(), (b ^ target).bit_count()) > n:
                return False
            for need, flip in live(a | b):
                x, y = need & a == need, need & b == need
                if not x and not y:
                    continue
                left, right = a ^ (flip if x else 0), b ^ (flip if y else 0)
                if x == y:
                    ok = decide(left, right, n-1)
                else:
                    ok = decide(left, left, n-1) and decide(right, right, n-1)
                if ok:
                    return True
            return False

        result = decide(s, target, limit)
        decide.cache_clear()
        return result

    return unit, accepts


def exhaustive(m):
    unit, attainable = search(m)
    checked = 0
    for z in unit:
        for s in range(1 << (2*m)):
            if s & z:
                continue
            p = s
            while True:
                # Independent search on the smaller positive deadlines.
                positive = [attainable(s, z, p, n) for n in range(5)]
                for n in range(2, 5):
                    for k in range(n-1):
                        ok = attainable(s, z, p, n, cap=k)
                        assert ok == positive[min(n, (n+k)//2 + 1)], (m, z, s, p, n, k)
                        if not k:
                            assert ok == attainable(s, z, p, n, exact=True)
                        checked += 1
                if not p:
                    break
                p = (p-1) & s
    print(f"D{m}: {checked} terminal bounds, all protected sets and deadlines 2..4")


def on_one_path():
    u, attainable = search(9)
    z = u[3]
    six = sum(u[9+i] for i in [0, 1, 3, 4, 6, 7])
    states = (u[9] | u[10] | u[12], six, six | u[1],
              sum(u[9:]) | u[1])
    for s, d in zip(states, [2, 4, 3, None]):
        for n in range(2, 7):
            assert attainable(s, z, s, n) == (d is not None and n >= d)
            assert attainable(s, z, s, n, exact=True) == (d is not None and n >= 2*d-2)
            for k in range(3):
                assert attainable(s, z, s, n, cap=k) == (
                    d is not None and n >= max(d, 2*d-2-k))
    # The quota concerns the endpoint. With the initial full state at
    # capacity one cannot necessarily make even a single safe observation.
    first = states[0]
    assert attainable(first, z, first, 2, exact=True)
    assert not attainable(first, z, first, 6, exact=True, peak=first.bit_count()+1)
    print("D9: deadlines 2..6 on the four successive cuts, plus a peak bound")


if __name__ == "__main__":
    exhaustive(3)
    exhaustive(4)
    on_one_path()
