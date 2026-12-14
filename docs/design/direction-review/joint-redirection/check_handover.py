"""Complete contact plans, and shuffling two identical plans."""
from itertools import combinations

from check_attempts import A, attempt, check, make
from check_partners import across, partner


def ask(c, yes=(), no=()):
    return c, yes, no


def after(i, j, knows):
    c = partner(max(i, j)), partner(min(i, j))
    return ask(c, ask(c), ask(across(i, j), (), () if knows else ask(across(j, i))))


def take(s, tree):
    c, yes, no = tree
    t, hit = attempt(s, *c)
    return t, yes if hit else no


def completed(s, tree):
    start = s
    cost = 0
    while tree:
        s, tree = take(s, tree)
        check(A not in s and start <= s, (start, s))
        cost += 1
    return s, cost


def paired(s, tree):
    # At each depth each copy makes its own call and uses its own response.
    while tree:
        u, following = take(s, tree)
        v, other = take(u, tree)
        check(v == s and other == following, (s, tree))
        tree = following
    return s


def staggered():
    # One goes after 6, both decide that the pair is incomplete.
    # The second participant then removes 6, the original item.
    _, scenes = make((2, 4, 6))
    s = scenes[2] - {A}
    tree = after(4, 6, False)
    plans = [tree, tree]
    trace = []
    for i in (0, 0, 1, 0, 1):
        s, plans[i] = take(s, plans[i])
        trace.append(tuple(k for k in (4, 6) if partner(k) in s))
    check(plans == [(), ()] and s == scenes[1] - {A}, (s, trace))
    return trace


def repeated():
    checks = 0
    for size in range(2, 7):
        for stock in combinations(range(2, 8), size):
            _, scenes = make(stock)
            origins = {k: scene - {A} for k, scene in zip(stock, scenes)}
            for i, j in combinations(stock, 2):
                if abs(i-j) not in stock:
                    continue
                target = origins[i] | origins[j]
                for x, y in ((i, j), (j, i)):
                    for knows in (False, True):
                        tree = after(x, y, knows)
                        starts = [origins[x], target] if knows else [origins[x], origins[y], target]
                        results = [completed(s, tree) for s in starts]
                        check(max(k for _, k in results) == (2 if knows else 3), (stock, x, y))
                        check(all(s == target for s, _ in results), (starts, results))
                        check(paired(origins[x], tree) != target, (stock, x, y, tree))
                        checks += 1
    return checks


if __name__ == "__main__":
    print("Staggered, initials lost:", staggered())
    print("Repeatable full handovers, each defeated by a paired shuffle:", repeated())
