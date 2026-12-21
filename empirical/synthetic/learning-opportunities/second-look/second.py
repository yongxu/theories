def choose(t, triple, inbox):
    def predict(p, q):
        return sum(p) != sum(q), (p[0] > p[1]) != (q[0] > q[1])
    vote = 0
    for _, p, q, bit in inbox:
        c, o = predict(p, q)
        vote += int(c == bit) - int(o == bit)
    old, a, b = triple
    def score(q):
        c, o = predict(old, q)
        return c if vote > 0 else o if vote < 0 else c + o
    j = int(score(b) > score(a))
    c, o = predict(old, (a, b)[j])
    return j, t < 15 and vote == 0 and c != o

def pay(t, left):
    return left > 22 - t + int(t < 7)
