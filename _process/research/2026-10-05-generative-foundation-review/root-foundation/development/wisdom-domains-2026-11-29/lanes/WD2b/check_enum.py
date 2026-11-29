"""Frozen checks. A nonprojection survivor or a failed interpolation would defeat the construction."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def error(p, q, k):
    n = 2*k + 1
    return sum(comb(n, j)*q**j*p**(n-j) for j in range(k+1, n+1))


def jury_checks():
    count = 0
    for p in range(6):
        for q in range(p+1):
            for k in range(5):
                e = error(p, q, k)
                correction = comb(2*k+1, k)*(p*q)**(k+1)*(p-q)
                assert error(p, q, k+1) + correction == (p+q)**2*e
                assert e <= q*(p+q)**(2*k)
                assert e <= 2*q*(4*p*q)**k
                count += 1
    assert Fraction(error(1, 1, 1), 8) == Fraction(1, 2)
    assert Fraction(error(1, 2, 1), 27) == Fraction(20, 27)
    independent, copied = Fraction(error(2, 1, 1), 27), Fraction(1, 3)
    assert independent == Fraction(7, 27) and (independent+copied)/2 == Fraction(8, 27)
    assert Fraction(1**2+2*2*1, 9) == Fraction(5, 9)
    return count


def sign(x):
    return (x > 0) - (x < 0)


pairs = tuple(combinations(range(3), 2))


def comparisons(rank):
    return tuple(sign(rank[x]-rank[y]) for x, y in pairs)


def projections():
    # Every Pareto/IIA table on two STRICT ballots has six free ternary cells.
    orders = tuple(map(comparisons, permutations(range(3))))
    weak = {comparisons(r) for r in product(range(3), repeat=3)}
    assert len(weak) == 13
    survivors = set()
    for cells in product((-1, 0, 1), repeat=6):
        for p, q in product(orders, repeat=2):
            result = tuple(u if u == v else cells[2*j+(u < 0)]
                           for j, (u, v) in enumerate(zip(p, q)))
            if result not in weak:
                break
        else:
            survivors.add(cells)
    assert survivors == {(1, -1)*3, (-1, 1)*3}
    return len(survivors)


def wall_checks():
    abc, bac, bca, acb, cab = (2, 1, 0), (1, 2, 0), (0, 2, 1), (2, 0, 1), (1, 0, 2)
    def majority(profile):
        return tuple(sign(sum(col)) for col in zip(*map(comparisons, profile)))
    assert majority((abc, bca, cab)) == (1, -1, 1)
    for p in product((abc, bac), repeat=3):
        assert majority(p) == comparisons(abc if p.count(abc) >= 2 else bac)
    for p in product((-1, 0, 1), repeat=3):
        assert sign(sum(p)) == sign(p.count(1)-p.count(-1))
        if len(set(p)) == 1:
            assert sign(sum(p)) == p[0]
    for i in range(3):
        minority = tuple(1 if j == i else -1 for j in range(3))
        assert minority[i] == 1 and sign(sum(minority)) == -1
    for profile, expected in [((abc, bca), -1), ((acb, bac), 1)]:
        assert [comparisons(r)[0] for r in profile] == [1, -1]
        assert sign(sum(r[0]-r[1] for r in profile)) == expected
    assert comparisons((0, 0, 0))[0] == 0 and comparisons(abc)[0] == 1

    # Check the interpolation against every weak ballot, both choices of extreme,
    # and every supported pair. Comparisons are AB, AC, BC in that order.
    weak = {comparisons(rank) for rank in product(range(3), repeat=3)}
    for r, outside, inside in product(weak, (0, 4), (False, True)):
        ac = r[1]
        if inside and ac != 1:
            continue
        left, right = (3 if ac == 1 else 1), (3 if ac == -1 else 1)
        ab, keep, bc = comparisons((left, 2 if inside else outside, right))
        assert keep == ac
        assert (ab, bc) == ((1, 1) if inside else ((-1, 1) if outside else (1, -1)))

    # For weak ballots, average each tie's Borda points. Doubling the score
    # makes that exact with integers and reproduces ordinary Borda on strict ballots.
    def borda(r):
        ab, ac, bc = r
        return (ab+ac, -ab+bc, -ac-bc)  # omit the same offset on every alternative
    for r, s in product(weak, repeat=2):
        total = comparisons(tuple(x+y for x, y in zip(borda(r), borda(s))))
        assert all(z == x for x, y, z in zip(r, s, total) if x == y and x)
    print("Interpolation checked on 13 weak ballots; Borda Pareto on all 169 weak profiles")
    print("27 binary weak profiles, 8 restricted profiles, cycle, indifference and Borda verified")


if __name__ == "__main__":
    print(f"{jury_checks()} frozen jury triples verified")
    print(f"{projections()} projections among 729 two-voter tables on strict ballots")
    wall_checks()
