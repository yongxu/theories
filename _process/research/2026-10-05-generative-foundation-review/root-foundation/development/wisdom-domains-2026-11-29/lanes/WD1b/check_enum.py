"""Re-run the scout's frozen endpoint falsifier, then check the concrete Lean cases."""
from itertools import product
from fractions import Fraction


def check_reversed_endpoints():
    checked = 0
    for p, q in product(range(1, 4), repeat=2):
        for u, d, v, z in product(range(1, 5), repeat=4):
            a, b = u**p * d**q, v**p * z**q
            if a >= b:
                continue
            k = 1
            while max(u*z, d*v) * a**k >= b**k:
                k += 1
            for n in range(13):
                for x in range(n + 1):
                    y = n - x
                    if v**x * z**y <= u**x * d**y:
                        assert n <= k * abs(q*x - p*y), (p, q, u, d, v, z, n, x)
                    checked += 1
    assert checked == 95732
    return checked


def check_zero_cases():
    checked = 0
    for p, q, u, d, v, z in product(range(3), repeat=6):
        if min(p, q, u, d, v, z) > 0:
            continue
        a, b = u**p*d**q, v**p*z**q
        if a >= b:
            continue
        k = 1
        while (max(u*z, d*v)+1)*a**k >= b**k:
            k += 1
        for n in range(9):
            for x in range(n+1):
                y = n-x
                if p**x*q**y == 0:
                    continue
                if v**x*z**y <= u**x*d**y:
                    assert n <= k*abs(q*x-p*y), (p, q, u, d, v, z, n, x)
                checked += 1
    return checked


def check_instances():
    p, q, c, a = 2, 1, 5, 4
    u, d, v, z = c+a, c-a, c, c
    assert (p*u+q*d, p*v+q*z, u**p*d**q, v**p*z**q) == (19, 15, 81, 125)
    mass = {}
    for n in range(1, 6):
        courses = list(product((False, True), repeat=n))
        def weight(i, j, w):
            return i**sum(w) * j**(n-sum(w))
        assert sum(weight(p, q, w)*weight(u, d, w) for w in courses) == 19**n
        assert sum(weight(p, q, w) for w in courses if weight(2, 0, w)>0) == p**n
        mass[n] = sum(weight(p, q, w) for w in courses if weight(u, d, w)>c**n)
    assert (mass[3], mass[4]) == (8, 48)
    assert Fraction(mass[3], 27) < Fraction(mass[4], 81)
    for p in range(1, 6):
        for q in range(1, p+1):
            s = p+q
            for c in range(1, 8):
                for a in range(c+1):
                    lhs = s**s * (c+a)**p * (c-a)**q
                    rhs = c**s * (2*p)**p * (2*q)**q
                    assert lhs <= rhs and (lhs == rhs) == (s*a == c*(p-q))
                    if q<p:
                        mean = p*(c+a)+q*(c-a)
                        assert mean <= 2*p*c and (mean == 2*p*c) == (a == c)


if __name__ == '__main__':
    print(f'{check_reversed_endpoints():,} frozen positive-factor configurations passed')
    print(f'{check_zero_cases():,} supported configurations with zero parameters passed')
    check_instances()
    print('Mean, all-in survival, Kelly, mean maximizer and the 8/27 to 48/81 wall passed')


def check_numeraire_and_fractions():
    def courses(n):
        if n == 0:
            return [()]
        return [(b,) + past for past in courses(n - 1) for b in (True, False)]

    def weight(p, q, w):
        return p**sum(w) * q**(len(w) - sum(w))

    def wealth(c, stake, w):
        if not w:
            return 1
        b, past = w[0], w[1:]
        a = stake(past)
        return (c + a if b else max(0, c - a)) * wealth(c, stake, past)

    def numeraire_mass(p, q, c, stake, r, n):
        return sum(weight(p, q, w) for w in courses(n)
                   if r * weight(2*p, 2*q, w) * c**n <= wealth(c, stake, w) * (p+q)**n)

    stake = lambda past: {(): 1, (True,): 0, (False,): 2}.get(past, 0)
    endpoints = [wealth(3, stake, w) for w in courses(2)]
    assert endpoints == [12, 12, 10, 2] and sum(endpoints) == 6**2
    assert [numeraire_mass(2, 1, 3, stake, r, 2) for r in (1, 2)] == [4, 0]
    for n in range(11):
        assert 2**n * numeraire_mass(1, 1, 1, lambda _: 1, 2**n, n) == 2**n
    assert numeraire_mass(1, 1, 0, lambda _: 0, 2, 1) == 2
    assert numeraire_mass(1, 1, 1, lambda _: 2, 3, 1) == 1
    for n, expected in ((4, 11), (6, 42)):
        assert sum(10**n <= 2*weight(15, 6, w) for w in courses(n)) == expected
        assert all(10**n == weight(10, 10, w) for w in courses(n))
    # On a fully invested horse race each positive payout multiplies every
    # allocation's geometric product by the same factor.
    p, q = 2, 1
    for bets in product(range(4), repeat=2):
        for odds in product(range(1, 5), repeat=2):
            u, d = bets
            x, y = odds
            assert (u*x)**p * (d*y)**q == (u**p*d**q) * (x**p*y**q)
    print('Adaptive wealths 12, 12, 10, 2; event masses 4 and 0; all-in equality through n=10')
    print('Cap and positivity walls passed; fraction masses 11/16 and 42/64; equal-factor wall passed')
    print('Fixed horse-race odds factor out for every tested allocation')


if __name__ == '__main__':
    check_numeraire_and_fractions()
