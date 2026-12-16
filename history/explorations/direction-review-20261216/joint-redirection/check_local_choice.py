"""Generate contacts, then allow only local updates from L and R.

Also search all deterministic tables of up to four states. State labels
are arbitrary, so the fresh state can be 0. There is no need to assume
that an offering state is unique. Every accepting set is considered by
separating the reached positive and negative states.
"""
from itertools import combinations, product

from check_consecutive import material
from check_participants import act, moves, mul


def start():
    s, rounds, pairs = material()
    (g, _), (b, _), (_, h) = rounds[0], *pairs
    q = mul(h, b)
    d = mul(h, q)
    c = mul(q, d)
    assert mul(c, q) == g
    f = mul(q, g)
    w = mul(g, b)
    making = [(h, b), (h, q), (q, d), (c, q), (q, g), (g, b), (w, h),
              (w, d), (g, b), (f, d)]
    return frozenset([b, h]), making, s, pairs


def apply(state, words, calls):
    words = words.copy()
    heard = []
    for x, y in calls:
        hit, state = act(state, (x, y))
        heard.append(hit)
        if hit:
            words[x] += "L"
            words[y] += "R"
            z = mul(x, y)
            if z in state:
                words[z] = ""
            else:
                del words[z]
    assert words.keys() == state
    return state, words, heard


def ways(stock, pairs):
    goals = set(mul(*p) for p in pairs)
    for x, y in product(stock, repeat=2):
        if mul(x, y) == mul(y, x):
            continue
        k = mul(x, y)
        m, n = mul(k, y), mul(x, k)
        if m not in stock or n not in stock or len({m, n, x, y}) != 4:
            continue
        tests = [(i, j) for i, j in product((m, n), stock)
                 if mul(i, j) in goals and mul(i, j) != mul(j, i)]
        if len(tests) != 2 or {mul(*p) for p in tests} != goals:
            continue
        assert {p[0] for p in tests} == {m, n}
        left, right = (k, y), (x, k)
        for i, j in combinations(range(7), 2):
            calls = [(x, y), left, right, left, right]
            calls.insert(i, tests[0])
            calls.insert(j, tests[1])
            yield k, calls


def read(word, table):
    state = 0
    for side in word:
        state = table[2*state + (side == "R")]
    return state


four = (1, 0, 0, 2, 2, 3, 3, 0)


def use(s, words, pair):
    """Command originates at the unique offering item. No key parameter."""
    active = [x for x in s if read(words[x], four) == 3]
    assert len(active) == 1
    z = mul(*pair)
    probe = (active[0], z)
    first, stage, ans = apply(s, words, [probe])
    assert s <= first and ans == [z in s]
    end, result, hit = apply(first, stage, [probe if ans[0] else pair])
    assert hit == [True] and end == s | {z}
    return end, result


def tables(yes, no, bound):
    # Early exit on the first forbidden match.
    no = sorted(no, key=lambda word: (word not in ("", "L", "LLR", "RLLR"), len(word), word))
    for table in product(range(bound), repeat=2*bound):
        on = {read(w, table) for w in yes}
        if all(read(w, table) not in on for w in no):
            yield table


def check():
    source, making, stock, pairs = start()
    start_words = {x: "" for x in source}
    s, log, initial = apply(source, start_words, making)
    assert s == stock and all(initial)
    u, v = (mul(*t) for t in pairs)
    results = {}
    yes, no = set(), set()
    schedules = 0
    for k, seq in ways(s, pairs):
        schedules += 1
        t, words, _ = apply(s, log, seq)
        assert k not in s | {u, v}
        assert s | {k} <= t <= s | {u, v, k}
        results.setdefault(k, set()).add((u in t, v in t))
        # If u is already present, silence would erase it. Compute
        # which single offers can work from actual contacts directly.
        if u in t:
            safe = set()
            for x in t:
                hit, mid = act(t, (x, u))
                end = act(mid, (x, u) if hit else pairs[0])[1]
                if t <= mid and end == t:
                    safe.add(x)
            assert safe == {k}
            yes.add(words[k])
            no.update(w for x, w in words.items() if x != k)
        for order in product(pairs, repeat=3):
            q, history = t, words
            for p in order:
                q, history = use(q, history, p)
    assert schedules == 168 and len(results) == 8
    assert all(len(vs) == 4 for vs in results.values())
    assert yes == {"LRLR"} and not yes & no
    number = [sum(1 for _ in tables(yes, no, n)) for n in range(1, 5)]
    assert number[:3] == [0, 0, 0] and number[3] > 0
    print(f"{schedules} schedules, all eight partners, 3 successive goals in all 8 orders")
    print("Tables separating u-present obligations (1..4 states):", number)
    # Exchange just two neighbors after the original g,f birth.
    first, second = pairs
    g, f = material()[1][0]
    k = mul(g, f)
    left, right = (k, f), (g, k)
    pre = [first, second, (g, f)]
    path = pre + [left, right, left, right]
    alt = pre + [left, left, right, right]
    t, a, one = apply(s, log, path)
    r, b, two = apply(s, log, alt)
    h = second[1]
    assert t == r and one == two and all(one)
    assert a[k] == "LRLR" and b[k] == b[h] == a[h] == "LLRR"
    print("One exchange, all hits and same stock, required and forbidden histories coincide.")
    # Make u when it is missing. Repeating its actual production call
    # removes it. The helper remains available, but g also responds.
    original = [*material()[1][:2], *pairs, *material()[1][2:-1]]
    t, log0, _ = apply(s, log, original)
    assert u not in t
    full, log1 = use(t, log0, first)
    again, log2, ok = apply(full, log1, [first])
    assert again == t and ok == [True]
    assert [read(hs[g], four) for hs in (log0, log1, log2)] == [1, 2, 3]
    assert {x for x in again if read(log2[x], four) == 3} == {g, k}
    print("One real withdrawal, same initial stock, two responders.")


if __name__ == "__main__":
    check()
