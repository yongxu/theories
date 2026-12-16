"""Exact finite examples for PROBE-AND-RETURN. No random samples or historical reruns."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def require(ok, example):
    if not ok:
        raise ValueError(example)


def pair(c, outer):
    return {c - 1, c + 2} if outer else {c, c + 1}


def step(s):
    return {
        x for x in range(min(s) - 2, max(s) + 3)
        if len(s.intersection((x - 2, x - 1, x + 1, x + 2))) >= 2
    }


def field(k, outer):
    return pair(7, not outer).union(*(pair(-4 * j, outer) for j in range(k + 1)))


def check_sites():
    for k, outer in product(range(1, 65), (False, True)):
        s = field(k, outer)
        require(step(s) == field(k, not outer), (k, outer, "orbit"))
        require(all((1 - 4 * j in s) != outer for j in range(1, k + 1)), (k, outer))
        c = -4 * k
        wrong = s | pair(c - 4, not outer)
        two = step(step(wrong))
        require(any({i - 1, i + 1} <= two for i in two), (k, outer, "opposite"))
        for deadline in range(25):
            opportunities = min(k, max(0, 1 + (deadline - 3) // 4))
            arrivals = [
                2 * j + (c + 1 + 4 * j - (c - 5)) // 2
                for j in range(k)
            ]
            require(sum(t <= deadline for t in arrivals) == opportunities, (k, deadline))


def values(quotas, p, reward, stock):
    """Compare optimal sequential reads with the best prepaid batch per round."""
    miss = 1 - p
    cap = stock + reward * len(quotas)
    adaptive = fixed = [Q(1)] * (cap + 1)
    for m in reversed(quotas):
        cap -= reward
        future = adaptive
        adaptive, batch = [], []
        for b in range(cap + 1):
            choices = range(min(b, m) + 1)
            # Stop after j erasures and guess, or finish on the first reveal.
            early = Q(0)
            scores = []
            for j in choices:
                scores.append(early + miss**j * future[b + reward - j] / 2)
                if j < min(b, m):
                    early += p * miss**j * future[b + reward - j - 1]
            require(scores[-1] == max(scores), (quotas, p, reward, b, scores))
            adaptive.append(scores[-1])
            batch.append(max(
                (1 - miss**j / 2) * fixed[b + reward - j] for j in choices
            ))
        fixed = batch
    return adaptive[stock], fixed[stock]


def forever_bounds():
    """Integer path counts up to round 127, then two rigorous tail bounds."""
    counts, denominator = {1: 1}, 1
    for k in range(1, 128):
        m = k.bit_length()
        new = {}
        for b, mass in counts.items():
            paid = min(b, m)
            for j in range(1, paid + 1):
                # First reveal on j has probability 3/4^j.
                z = b + 2 - j
                new[z] = new.get(z, 0) + mass * 6 * 4**(m - j)
            # All paid observations erased, followed by a correct guess.
            z = b + 2 - paid
            new[z] = new.get(z, 0) + mass * 4**(m - paid)
        counts, denominator = new, denominator * 2 * 4**m
    survival = Q(sum(counts.values()), denominator)
    # A coupling to uncapped geometric waiting times bounds future exhaustion.
    depletion = sum(Q(mass, denominator * 3**b) for b, mass in counts.items())
    lower = upper = survival
    for m in range(8, 43):
        # Without a stock constraint, 2^(m-1) rounds each have risk 1/(2*4^m).
        n, risk = 2**(m - 1), Q(1, 2 * 4**m)
        # Consecutive odd/even partial sums bound the alternating expansion.
        terms = [comb(n, j) * (-risk)**j for j in range(7)]
        lower *= sum(terms[:6])
        upper *= sum(terms)
    lower *= 1 - Q(1, 2**44)  # sum of 2^(-m-2) for m >= 43
    lower -= depletion
    require(0 < lower < upper < 1, "invalid bounds")
    scale = 10**10
    endpoints = (lower * scale // 1, -(-upper * scale // 1))
    require(endpoints == (7689712220, 7689712221), endpoints)
    print("infinite feedback probability, outward rounded:", *endpoints, "in units of 1e-10")


def old_binary_example():
    # IT12 P2_1.  Equal priors, 10 independent observations, fixed terminal loss.
    def weight(p, j):
        return comb(10, j) * p**j * (1 - p)**(10 - j)

    pairs = [(weight(Q(15, 100), j), weight(Q(23, 100), j)) for j in range(11)]
    threshold = next(j for j, (a, b) in enumerate(pairs) if b >= a)
    require(threshold == 2, threshold)
    require(Q(23, 15)**7 < 20 < Q(23, 15)**8 * Q(77, 85)**2, "alarm")
    risk = sum(min(a, b) for a, b in pairs) / 2
    print(f"IT12 P2_1 theoretical equal-prior risk {risk} = {float(risk):.8f}")


if __name__ == "__main__":
    check_sites()
    print("128 phase/length cases, 3200 deadlines")
    for ms, p, r in product(product(range(4), repeat=3),
                            (Q(0), Q(1, 4), Q(3, 4), Q(1)), range(4)):
        values(ms, p, r, 3)
    print("1024 three-round cases (including both probability endpoints)")
    print("N      feedback      prepaid")
    for n in (1, 2, 4, 8, 16, 32, 64):
        # bit_length(k) = ceil(log2(k+1)), for k >= 1.
        quotas = [k.bit_length() for k in range(1, n + 1)]
        x, y = values(quotas, Q(3, 4), 2, 1)
        require(Q(1, 3) <= x <= Q(7, 8) and y <= x, (n, x, y))
        print(f"{n:2}   {float(x):.8f}   {float(y):.8f}")
    forever_bounds()
    old_binary_example()
