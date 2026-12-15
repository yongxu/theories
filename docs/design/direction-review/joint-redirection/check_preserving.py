"""Compare the protection criterion with direct finite policy search.

An element of D_m is (i,b) = s^b r^i. A state is a bit mask.
A family of protected subsets is itself a bit mask indexed by states.
The search only sees hits. Neither closure nor the four-call bound
is used to prune successful or failing policies.
"""
from functools import lru_cache
from itertools import permutations, product


def check(m):
    elements = [(i, b) for b in (0, 1) for i in range(m)]
    flags = {g: 1 << i for i, g in enumerate(elements)}
    size = 1 << len(elements)

    def mul(x, y):
        i, a = x
        j, b = y
        return flags[((j - i if b else j + i) % m, a ^ b)]

    calls = [(flags[x] | flags[y], mul(x, y))
             for x, y in product(elements, repeat=2) if mul(x, y) != mul(y, x)]
    # A miss in both states changes nothing. Shorter plans are allowed.
    moves = [[(need, v) for need, v in calls if need & t == need] for t in range(size)]
    products = [set(v for _, v in a) for a in moves]

    def subsets(s):
        k = s
        while k:
            yield k
            k = (k - 1) & s
        yield 0

    family = [sum(1 << k for k in subsets(s)) for s in range(size)]
    tests = policies = constrained = 0
    for z, bit in flags.items():
        partners = sum(flag for x, flag in flags.items() if mul(x, z) != mul(z, x))

        @lru_cache(None)
        def search(s, t, n, pure):
            # Return all P for which some policy works on s and t.
            valid = family[s & t]
            if s & t & bit:
                return valid
            if not n:
                return 0
            wins = 0
            for need, v in moves[s | t]:
                hit = need & s == need
                also = need & t == need
                if not (hit or also):
                    continue
                u, w = s ^ (v if hit else 0), t ^ (v if also else 0)
                if pure and (s & ~u or t & ~w):
                    continue
                if hit == also:
                    wins |= search(u, w, n - 1, pure)
                else:
                    wins |= search(u, u, n - 1, pure) & search(w, w, n - 1, pure)
                if valid & ~wins == 0:
                    break
            return valid & wins

        @lru_cache(None)
        def known(s, n):
            if s & bit:
                return True
            return n > 0 and any(known(s ^ v, n - 1) for v in products[s])

        for s in range(size):
            if bit & s:
                continue
            active = s & partners
            closed = all((s & mul(z, x)) and (s & mul(x, z)) for x, f in flags.items()
                         if f & active)
            first = any(v & partners & ~s for v in products[s])
            second = any(
                any(w & partners & ~s for w in products[s | v])
                for v in products[s] if v != bit and not (v & partners)
            )
            for n in range(1, 6):
                expected = family[s] if known(s, n - 1) else 0
                if expected and closed and not ((n >= 3 and first) or (n >= 4 and second)):
                    expected &= ~(family[s ^ active] << active)
                    constrained += 1
                actual = search(s, s | bit, n, False)
                monotone = search(s, s | bit, n, True)
                where = (m, z, s, n)
                if expected != actual:
                    raise AssertionError((where, expected, actual))
                if monotone != (family[s] if (actual >> s) & 1 else 0):
                    raise AssertionError(("added terms", where))
                tests += 1
                policies += family[s].bit_count()
        search.cache_clear()
        known.cache_clear()
    print(f"D_{m}: {tests} timed pairs, {policies} protection questions, "
          f"{constrained} joint conflicts")
    return tests, policies, constrained


def nonabelian_centralizer():
    """Inspect the sensitive induction step when passive items interact.

    For the double transposition in S4 the eight commuting elements
    form a nonabelian subgroup. Test EVERY subset of the sixteen
    other elements. Independently compute which passive elements keep
    that subset closed under contacts, without presuming closure of
    those passive elements under noncommuting products.
    """
    def compose(a, b):
        return tuple(a[i] for i in b)

    z = (1, 0, 3, 2)
    perms = list(permutations(range(4)))
    passive = [p for p in perms if compose(p, z) == compose(z, p)]
    active = [p for p in perms if p not in passive]
    assert (len(passive), len(active)) == (8, 16)
    bit = {x: 1 << i for i, x in enumerate(active)}
    edges = []
    for a in passive:
        edges.append([(bit[x], bit[compose(x, a)] | bit[compose(a, x)]) for x in active
                      if compose(x, a) != compose(a, x)])
    rules = [(i, j, passive.index(compose(a, b))) for i, a in enumerate(passive)
             for j, b in enumerate(passive) if compose(a, b) != compose(b, a)]
    count = 0
    proper = set()
    for mask in range(1 << len(active)):
        trapped = [all(not (mask & x) or not (out & ~mask) for x, out in rule)
                   for rule in edges]
        for i, j, k in rules:
            if trapped[i] and trapped[j]:
                if not trapped[k]:
                    raise AssertionError((mask, i, j, k))
                count += 1
                if 0 < mask < (1 << len(active)) - 1:
                    proper.add(mask)
    # The first test of this example expected a proper nonempty
    # instance. Exhaustion shows there is none. Test S5 below too.
    assert count == 2 * len(rules) and rules and not proper
    print(f"S4: {count} noncommuting product checks, "
          f"{len(proper)} proper nonempty subsets with a qualifying pair")


def smaller_than_all():
    """Find genuine proper instances in S5 for z = (01).

    Start at each possible active x. Close under contacts with two
    fixed noncommuting passive elements a,b only. Then test that
    multiplying by a*b in either order cannot create an outsider.
    Any set with x that was closed under the first two contains this
    least set. No four-call cutoff enters the closure calculation.
    """
    def compose(a, b):
        return tuple(a[i] for i in b)

    z = (1, 0, 2, 3, 4)
    perms = list(permutations(range(5)))
    passive = [p for p in perms if compose(p, z) == compose(z, p)]
    active = [p for p in perms if p not in passive]
    assert (len(passive), len(active)) == (12, 108)
    mul = {(x, y): compose(x, y) for x, y in product(perms, repeat=2)}

    def effect(x, a):
        left, right = mul[x, a], mul[a, x]
        return () if left == right else (left, right)

    total = proper = strict = 0
    for a, b in product(passive, repeat=2):
        c = mul[a, b]
        if c == mul[b, a]:
            continue
        for start in active:
            pending = [start]
            base = {start}
            while pending:
                x = pending.pop()
                for y in effect(x, a) + effect(x, b):
                    if y not in base:
                        base.add(y)
                        pending.append(y)
            result = effect(start, c)
            if not base.issuperset(result):
                raise AssertionError((start, a, b, result))
            total += 1
            if result and len(base) < len(active):
                proper += 1
                if set(result) - {start, *effect(start, a), *effect(start, b)}:
                    strict += 1
    assert 0 < strict <= proper <= total
    print(f"S5: {total} checks on least closed sets, {proper} proper with a live "
          f"product, {strict} reaching beyond the first contacts")


if __name__ == "__main__":
    nonabelian_centralizer()
    smaller_than_all()
    cases = [check(m) for m in range(3, 6)]
    assert all(min(c) > 0 for c in cases)
