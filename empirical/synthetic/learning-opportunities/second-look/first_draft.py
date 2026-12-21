def choose(t, triple, inbox):
    old, a, b = triple
    def features(p):
        x, y = p
        return (x < y, x + y >= 23, x % 2, y % 2,
                x < 12, y < 12, x == y, x == 0, y == 0)
    def diff(p, q):
        return tuple(u != v for u, v in zip(features(p), features(q)))
    def score(q):
        if q == old:
            return -1000
        d = diff(old, q)
        s = sum(d) / 10
        for _, p, r, bit in inbox:
            if {old, q} == {p, r}:
                return 100 if bit else -100
            h = sum(u != v for u, v in zip(d, diff(p, r)))
            s += (2 * bit - 1) / (1 + h) ** 2
        return s
    j = int(score(b) > score(a))
    return j, t < 15 and (a, b)[j] != old

def pay(t, left):
    return left >= 23 - t
