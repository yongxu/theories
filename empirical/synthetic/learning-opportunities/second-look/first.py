def choose(t, triple, inbox):
    def changes(p, q):
        return sum(p) != sum(q), (p[0] > p[1]) != (q[0] > q[1])
    vote = 0
    for _, p, q, bit in inbox:
        carry, order = changes(p, q)
        if carry != order:
            vote += 1 if bit == carry else -1
    old, a, b = triple
    def score(q):
        carry, order = changes(old, q)
        return carry if vote > 0 else order if vote < 0 else carry + order
    j = int(score(b) > score(a))
    carry, order = changes(old, (a, b)[j])
    return j, t < 15 and vote == 0 and carry != order

def pay(t, left):
    return left >= 23 - t
