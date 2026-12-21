"""Repeated common deletions on separate integer lines, with no reset.

Only the seeds are confined to [-1, 6]. Growth on one line never contributes
neighbors on another line. All sites lose the same local coordinate at once.
"""

from functools import cache
from itertools import combinations, product


def tick(lit):
    # Every new light has a neighbor in the old support.
    offsets = (-2, -1, 1, 2)
    candidates = {x + d for x in lit for d in offsets}
    return frozenset(x for x in candidates if sum(x + d in lit for d in offsets) >= 2)


@cache
def after(lit, hit, ticks):
    lit = lit - {hit}
    for _ in range(ticks):
        lit = tick(lit)
    return lit


@cache
def protected(lit):
    # Each point of three consecutive lights supports the other two.
    # If none can be deleted, induction guarantees this triple forever.
    return any(x + 1 in lit and x + 2 in lit and (x < 0 or x > 3) for x in lit)


def can_die(*seeds):
    """Reachability of simultaneous extinction for seeds in the study window.

    Each input line has at most 301 reachable states from the entire menu,
    stopping at a protected triple. The test checks this closure without
    clipping any successor. Pairs thus have a finite product to exhaust.
    """
    seeds = tuple(map(frozenset, seeds))
    if any(not seed <= frozenset(range(-1, 7)) for seed in seeds):
        raise ValueError("Initial lights must lie between -1 and 6.")
    queue = [seeds]
    seen = {seeds}
    for state in queue:
        if not any(state):
            return True
        if any(map(protected, state)):
            continue
        for hit, ticks in product((2, 3), (1, 2)):
            child = tuple(after(lit, hit, ticks) for lit in state)
            if child not in seen:
                seen.add(child)
                queue.append(child)
    return False


def initial_states():
    return [frozenset(s) for n in range(1, 9) for s in combinations(range(-1, 7), n)]


def complementary_pairs():
    """Both lines must be vulnerable separately. Repeating one cannot help."""
    vulnerable = [s for s in initial_states() if can_die(s)]
    pairs = [(a, b) for a, b in combinations(vulnerable, 2) if not can_die(a, b)]
    return vulnerable, pairs


if __name__ == "__main__":
    vulnerable, pairs = complementary_pairs()
    print("Vulnerable seeds:", len(vulnerable), "of", len(initial_states()))
    print("Complementary pairs:", len(pairs))
    least = min(len(a) + len(b) for a, b in pairs)
    for a, b in pairs:
        if len(a) + len(b) == least:
            print("Minimum total lights:", least, sorted(a), sorted(b))
