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
