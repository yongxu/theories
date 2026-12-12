"""Zero-error amplitude constraints for H and W at d = 3/5. Run with python3 -B."""

from itertools import product
from math import gcd

from check_echo import SIGNS, combine, rotate


BITS = (0, 1)


def support(mode, r, k):
    """Spanning vectors after report r. Keep W's common scale for comparing k."""
    u, v = (1, 0), rotate((1, 0), k)
    if mode == "read":
        # A truthful extra bit says the projective measurement took place.
        if v[0] != -r:
            yield u, (r, 0)
    elif mode == "H":
        yield u, v
        if k % 2:
            yield u, (r, 0)
    else:
        x, y = combine(3, u, r, v), combine(3, v, r, u)
        # (3I - rX)(3I + rX) = 8I, so the filter times K_r is I/sqrt(5).
        assert combine(3, x, -r, y) == (8, 0)
        assert combine(3, y, -r, x) == rotate((8, 0), k)
        yield x, y


def amplitude(n, k, b, z, vector):
    """Real and imaginary rows of F(t,u)v, with each unknown split into Re, Im."""
    m = (k + 2 * z) % 4
    ell = (m + 2 * b) % 4
    re, im = [], []
    for j, a, component in product(range(n + 1), BITS, vector):
        x, y = rotate(component, j * m + a * ell)
        re.extend((x, -y))
        im.extend((y, x))
    return re, im


def rank(rows):
    """Integer elimination. Each pivot cancels the first remaining nonzero entry."""
    basis = {}
    for row in rows:
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in basis:
                basis[j] = row
                break
            pivot = basis[j]
            y = pivot[j]
            divisor = gcd(x, y)
            row = [(y * a - x * b) // divisor for a, b in zip(row, pivot)]
    return len(basis)


def check(mode, r, n, claim_b, claim_z=None):
    """A missing claim_z requires only the announced b to be correct."""
    wrong, extra = [], []
    if claim_z is not None and n == 2 and mode == "W":
        reference = amplitude(n, 0, claim_b, claim_z, next(support(mode, r, 0)))
    for k, b, z in product(range(4), BITS, BITS):
        for v in support(mode, r, k):
            rows = amplitude(n, k, b, z, v)
            if b != claim_b or (claim_z is not None and z != claim_z):
                wrong.extend(rows)
            elif claim_z is None:
                if z == 0:
                    other = amplitude(n, k, b, 1, v)
                    extra.extend([x + y for x, y in zip(a, c)] for a, c in zip(rows, other))
            elif n == 2 and mode == "W":
                for a, c in zip(rows, reference):
                    extra.append([x - (-1) ** k * y for x, y in zip(a, c)])

    width = 8 * (n + 1)
    dim = width - rank(wrong)
    expected = 4 if claim_z is None else (2 if n == 2 and mode == "W" else 0)
    assert dim == expected, (mode, r, n, claim_b, claim_z, dim)
    assert width - rank(wrong + extra) == dim
    if claim_z is not None and dim:
        assert rank(wrong + list(reference)) == width  # the free amplitude is visible
    return dim


def check_flagged_read(r, claim_b, claim_z):
    """Unused input directions can have free coefficients. Test only accessible ones."""
    wrong, right = [], []
    for k, b, z in product(range(4), BITS, BITS):
        for v in support("read", r, k):
            rows = right if (b, z) == (claim_b, claim_z) else wrong
            rows.extend(amplitude(2, k, b, z, v))
    assert right and rank(wrong) == rank(wrong + right)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for mode in ("H", "W"):
        for n in (1, 2):
            dims = {check(mode, r, n, b, z) for r, b, z in product(SIGNS, BITS, BITS)}
            print(f"{mode} n={n} joint real dimension", *dims)
        dims = {check(mode, r, 1, b) for r, b in product(SIGNS, BITS)}
        print(f"{mode} n=1 b-only real dimension", *dims)
    for r, b, z in product(SIGNS, BITS, BITS):
        check_flagged_read(r, b, z)
    print("H n=2 flagged projective branch: no conclusive drift outcome")
