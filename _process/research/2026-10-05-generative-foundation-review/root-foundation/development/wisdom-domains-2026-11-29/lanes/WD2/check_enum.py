"""Frozen WD2 checks by enumerating labelled courses. Run with python3 -B."""
from fractions import Fraction
from itertools import product
from math import comb


def mass(n, p, q, event):
    return sum(
        q ** sum(bits) * p ** (n - sum(bits))
        for bits in product((False, True), repeat=n)
        if event(bits)
    )


def majority(bits):
    return 2 * sum(bits) > len(bits)


def error(p, q, k):
    return mass(2 * k + 1, p, q, majority)


def check():
    checked = 0
    for p in range(6):
        for q in range(p + 1):
            for k in range(5):
                n = 2 * k + 1
                e = error(p, q, k)
                gain = comb(n, k) * (p * q) ** (k + 1) * (p - q)
                assert error(p, q, k + 1) + gain == (p + q) ** 2 * e
                assert e <= q * (p + q) ** (2 * k)
                assert e <= 2 * q * (4 * p * q) ** k
                assert mass(n, p, q, lambda bits: True) == (p + q) ** n
                if 0 < q < p:
                    assert gain > 0
                if p == q:
                    assert 2 * e == (p + q) ** n
                checked += 1
    assert checked == 105
    assert Fraction(error(1, 2, 1), 27) == Fraction(20, 27)
    assert Fraction(mass(2, 2, 1, lambda bits: 2 * sum(bits) >= 2), 9) == Fraction(5, 9)
    for n in range(1, 12):
        for bit in (False, True):
            assert majority([bit] * n) == bit
    copied = Fraction(mass(3, 2, 1, lambda bits: majority([bits[0]] * 3)), 27)
    independent = Fraction(error(2, 1, 1), 27)
    mixed = (copied + independent) / 2
    assert (copied, independent, mixed) == (Fraction(1, 3), Fraction(7, 27), Fraction(8, 27))
    rankings = ['ABC', 'BCA', 'CAB']
    for a, b in ('AB', 'BC', 'CA'):
        assert sum(r.index(a) < r.index(b) for r in rankings) == 2
    print(f"{checked} triples passed. Copies {copied}, independent {independent}, mixture {mixed}.")
    print("Fair, worse-than-chance, even tie, repeated ballots and 2-1 cycle checks passed.")


if __name__ == "__main__":
    check()
