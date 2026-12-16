"""Read the maximal preserved contacts from two-attempt policies.

This independent check does not construct requests or use the group
criterion to select a successful plan. Both a fixed command and a
branch following each possible answer are enumerated. Run the integer
example modulo four as well as the four-place permutation example.
"""
from itertools import combinations, permutations, product


def swap(i, j):
    p = list(range(4))
    p[i], p[j] = p[j], p[i]
    return tuple(p)


def mul(a, b):
    return tuple(a[j] for j in b)


def moves(s):
    # The extra command is equivalent to a miss in all histories.
    yield None
    for x, y in product(s, repeat=2):
        if mul(x, y) != mul(y, x):
            yield x, y


def act(s, pair):
    if not pair or not s.issuperset(pair):
        return False, s
    a, b = pair
    if mul(a, b) == mul(b, a):
        return False, s
    return True, s ^ {mul(a, b)}


def execute(s, script):
    for p in script:
        hit, s = act(s, p)
        assert hit
    return s


def links(s):
    return frozenset(frozenset(p) for p in moves(s) if p)


def maximal(rows):
    return {q for q in rows if not any(q < r for r in rows)}


def profiles(s, z):
    all_links = links(s)
    target = s | {z}
    outputs = set()
    exact = set()
    for first in moves(target):
        parts = {}
        for t in (s, target):
            flag, u = act(t, first)
            parts.setdefault(flag, []).append(u)
        partial = {(all_links, True)}
        for states in parts.values():
            answers = set()
            for second in moves(s.union(*states)):
                final = [act(t, second)[1] for t in states]
                if all(z in t for t in final):
                    surviving = all_links.intersection(*(links(t) for t in states + final))
                    answers.add((surviving, all(t == target for t in final)))
            partial = {(i & j, a and b) for (i, a), (j, b) in product(partial, answers)}
        outputs.update(q for q, _ in partial)
        exact.update(q for q, same in partial if same)
    return maximal(outputs), maximal(exact)


def reconstruct(s, z, count):
    initial = links(s)
    front, same = profiles(s, z)
    assert initial not in front and len(front) == count and same == front
    # The decoder first computes adjacency on anonymous sets of losses.
    lost = {initial - preserved for preserved in front}
    possible = {frozenset([i, j]) for i, j in combinations(lost, 2) if i & j}
    # Identify participants only for checking the answer, after decoding.
    index = {x: frozenset(link for link in initial if x in link)
             for x in s if mul(x, z) != mul(z, x)}
    assert len(set(index.values())) == len(index) == len(lost)
    assert set(index.values()) == lost
    assert possible == {frozenset(index[x] for x in edge) for edge in initial if edge <= index.keys()}
    print("Old links, participants, recovered contacts:", len(initial), len(lost), len(possible))
    return initial, lost


def square():
    r = (1, 2, 3, 0)
    z = (0, 3, 2, 1)
    h = mul(z, r)
    seed = frozenset([r, h])
    s = execute(seed, [(r, h), (r, z), (h, z), (r, h)])
    links_now, losses = reconstruct(s, z, 4)
    assert len(links_now) == 4
    assert all(len(row) == 2 for row in losses)
    # Downward closure computed from actual retained opportunity profiles.
    allowed = {frozenset(sub) for lost in losses for n in range(5)
               for sub in combinations(links_now - lost, n)}
    assert len(allowed) == 9
    assert len(allowed) + 2 ** len(links_now) == 25
    print("Feasible bundles without report, with either evidence decision:", len(allowed), 25)


def four_places():
    b = swap(1, 3)
    h = (3, 2, 0, 1)
    q = mul(h, b)
    d = mul(h, q)
    c = mul(q, d)
    g = mul(c, q)
    f = mul(q, g)
    w = mul(g, b)
    seed = frozenset([b, h])
    s = execute(seed, [(h, b), (h, q), (q, d), (c, q), (q, g),
                       (g, b), (w, h), (w, d), (g, b), (f, d)])
    assert len(s) == 8
    hard = {z for z in permutations(range(4))
            if z not in s and (front := profiles(s, z)[0]) and links(s) not in front}
    u = mul(swap(0, 1), swap(2, 3))
    v = mul(swap(0, 2), swap(1, 3))
    assert hard == {u, v, w}
    _, a = reconstruct(s, u, 4)
    _, b = reconstruct(s, v, 4)
    _, c = reconstruct(s, w, 8)
    assert not a & b and a | b == c


if __name__ == "__main__":
    square()
    four_places()
