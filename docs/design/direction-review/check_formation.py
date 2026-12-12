#!/usr/bin/env python3
"""Independent finite replay. Python standard library only, also under -O.

This is a deterministic cross-check, not an empirical estimate or a proof
for unbounded time. Each line is a finite set of sites on the integers.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import log2, sqrt

BITS = (0, 1)
WORDS = tuple(product(BITS, repeat=2))
PORT = frozenset((1, 2))
WORK = (frozenset((-11, -8, -7, -4, -3, 0)), frozenset((-10, -9, -6, -5, -2, -1)))
FRESH = (frozenset((-2, -1, 2, 3)), frozenset((-3, 0, 1, 4)))


def equal(actual, expected):
    if actual != expected:
        raise AssertionError((actual, expected))


@lru_cache(None)
def step(line):
    votes = Counter(i + j for i in line for j in (-2, -1, 1, 2))
    return frozenset(i for i, n in votes.items() if n >= 2)


def hit(line):
    return step(line - PORT)


def renew(line):
    return line | {(1 if 0 in line else 2) if not line & PORT else (4 if 0 in line else 3)}


def marked(line):
    return not line.intersection((3, 4))


def activity(work, gates):
    return tuple(j in gates and i in work for j, i in enumerate((-7, -5)))


@lru_cache(None)
def tick(state, cue):
    work, gates, paths = state
    moved, next_gates, cuts = list(paths), set(), set()
    if gates:
        for j, active in enumerate(activity(work, gates)):
            pair = paths[2*j:2*j+2]
            a, b = map(marked, pair)
            direction = cue if a == b else b
            if active:
                next_gates.add(direction)
                cuts.add((-7, -5)[j])
                moved[2*j + direction] -= PORT
    else:
        cuts = work.intersection((-7, -6))
        equal(len(cuts), 1)
        for j, track in enumerate(paths):
            if marked(track):
                moved[j] = renew(track)
                equal(len(moved[j]), len(track) + 1)
                break
        else:
            next_gates.add(int(-7 in cuts))
    equal(len(cuts) <= 1, True)
    return step(work - cuts), frozenset(next_gates), tuple(map(step, moved))


def run(cues, phase=0):
    state = WORK[phase], frozenset(BITS), (FRESH[0], FRESH[1])*2
    history = []
    for t, c in enumerate(cues):
        equal(state[0], WORK[(t+phase) % 2])
        history.append((int(any(activity(*state[:2]))), state))
        state = tick(state, c)
    return history


def signals(gap, phase=0, length=42, a=-1, d=1, z=1, h=2, port=2):
    line = FRESH[phase]
    held = previous = saved = flow = frozenset()
    history, taps = [], []
    for t in range(length):
        here = line & PORT
        current = here if t in (0, gap) else frozenset()
        taps.append(-1 in line)
        history.append((int((1 in line) if here else (0 not in line)),
                        int(1 in line or (t >= 2 and taps[t-2])),
                        int(1 in line or z in saved), int(1 in line or port in flow)))
        saved = step(saved)
        if held and current:
            saved |= {next(iter(held))+a, next(iter(current))+d}
            held = frozenset()
        else:
            held |= current
        flow = step(flow | current | {k+h for k in previous})
        previous = current
        line = step(line-current)
    return tuple(zip(*history))


def replay():
    for b, p in WORDS:
        streams = signals(1, p)
        traces = [run(c, b) for c in streams]
        equal(traces, [traces[0]]*4)
        equal(all(x[0] for x in traces[0][-12:]), True)
    for first in (0, 1):
        for second in (0, 1):
            rows = run((first, second) + (1, 0)*4)
            n = 4 if not first else 6 if second else 10
            equal([r[0] for r in rows[:n]],
                  [1, 0, 0, 0] if not first else [1, 1, 0, 0, 0, 0] if second else [1]*10)
    # Six values are read in order of contact count, then phase.
    states = list(FRESH)
    for i in range(4):
        states.append(hit(states[i ^ 1]))
    equal(len(set(states)), 6)
    good = []
    for table in product(BITS, repeat=6):
        reader = dict(zip(states, table))
        ok = True
        for b, p in WORDS:
            s, track = FRESH[p], []
            for _ in range(24):
                track.append(reader[s])
                s = hit(s)
            ok &= all(x[0] for x in run(track, b)[-8:])
        if ok:
            good.append(table)
    equal(good, [(0, 1, 0, 1, 1, 0), (1, 0, 1, 0, 0, 1)])
    for a, d, z in product(range(-4, 5), repeat=3):
        ok = all(all(v for v, _ in run(signals(1, p, 20, a, d, z)[2], b)[-8:]) for b, p in WORDS)
        equal(ok, abs(a-d) == 2 and z in (2+a, 1+d))
    for h, z in product(range(-6, 7), repeat=2):
        ok = all(all(v for v, _ in run(signals(1, p, 20, h=h, port=z)[3], b)[-8:])
                 for b, p in WORDS)
        equal(ok, abs(h) == 2 and z in (2, 1+h))
    print('Physical replay: four origins, 64 readers, 729 stored and 169 moving placements')
    equal(tuple(''.join(map(str, row[2:5])) for row in signals(2)), ('001', '101', '010', '000'))
    cols = {}
    for g in range(1, 25):
        logs = [tuple(v for v, _ in run(row)) for row in signals(g)]
        equal(logs[0 if g % 2 else 3], logs[2])
        for t, row in enumerate(zip(*logs)):
            cols[g, t] = row
    equal({r for (g, t), r in cols.items() if t <= 8},
          {tuple(map(int, s)) for s in ('1111', '0000', '1110', '0100', '1011', '1100')})
    for g, t, text in ((2, 5, '1100'), (3, 5, '1110'), (4, 5, '0100'),
                       (5, 9, '1010'), (6, 9, '1000')):
        equal(cols[g, t], tuple(map(int, text)))
    # Test pairwise separation of the actual repeated batches after erasures.
    for batch in [[(2, 5), (3, 5), (4, 5)], [(2, 5), (5, 9)]]:
        for k in range(4):
            words = tuple(zip(*(cols[p] for p in batch*(k+1))))
            equal(min(sum(i != j for i, j in zip(x, y)) for x, y in combinations(words, 2)), k+1)
    print('Probes: gaps 1..24, times 0..41, exact messages and erasure distances')
    return cols


def decision(plan, q):
    # Integer likelihoods on all words, divided once at the end.
    good, bad = q.denominator-q.numerator, q.numerator
    names = later = agreement = total = 0
    for x, y in WORDS:
        p = [(good if plan[0][m] == x else bad)*(good if plan[x+1][m] == y else bad)
             for m in range(4)]
        names += max(p)
        later += max(p[0]+p[2], p[1]+p[3])
        agreement += max(p[0]+p[3], p[1]+p[2])
        total += sum(p)
    equal(total, 4*q.denominator**2)
    return tuple(F(v, total) for v in (names, later, agreement))


def records(cols):
    """Enumerate physical schedules and compute each confusion table independently."""
    menu = {c for c in product(BITS, repeat=4) if c[3] <= c[2] <= c[0]}

    def through(end):
        return {c for (_, t), c in cols.items() if t <= end}

    equal(through(9), menu)
    equal(set(cols.values()), menu)
    a, b, u, v, z, alt = (cols[x] for x in ((2, 5), (5, 9), (4, 5), (3, 5), (6, 9), (5, 8)))
    equal(alt, tuple(1-x for x in u))
    four = frozenset((a, b, v, z))
    q = F(1, 4)
    pairs = {(x, y): decision((x, y, y), q) for x, y in product(menu, repeat=2)}
    for task, pair, limit in [(0, (a, b), F(9, 16)), (2, (z, v), F(11, 16))]:
        equal(max(scores[task] for scores in pairs.values()), limit)
        equal({k for k, scores in pairs.items() if scores[task] == limit}, {pair, pair[::-1]})

    def send(plan, i, e=0, f=0):
        received = plan[0][i] ^ e
        return received, plan[1+received][i] ^ f

    maps, tables = {}, {}
    for plan in product(menu, repeat=3):
        decode = {send(plan, i): i for i in range(4)}
        if len(decode) != 4:
            continue
        to = tuple(decode[send(plan, i, 1, 1)] for i in range(4))
        confusion = [[0]*4 for _ in range(4)]
        for i in range(4):
            for e, f in WORDS:
                j = decode[send(plan, i, e, f)]
                confusion[i][j] += 3**(2-e-f)
            equal(confusion[i], [9 if j == i else 1 if j == to[i] else 3 for j in range(4)])
        maps[plan] = to
        tables[plan] = confusion
        n = sum(len({plan[1+x][i] for i in range(4) if plan[0][i] != x}) == 1 for x in BITS)
        equal(n+len(set(to)), 4)
    equal(len(maps), 16)
    classes = set(maps.values())
    equal(Counter(len(set(m)) for m in classes), {2: 4, 3: 6, 4: 1})
    equal([p for p in maps if set(p) <= through(7)], [(a, v, u)])
    equal([p for p in maps if set(p) <= four & through(8)], [])
    for n in range(9):
        for chosen in combinations(menu, n):
            have = set(chosen)
            equal({m for p, m in maps.items() if set(p) <= have} == classes,
                  four <= have and (u in have or alt in have))

    def singleton(plan, m):
        return F(sum(max(row[m], sum(row)-row[m]) for row in zip(*tables[plan])), 64)

    left, right = (a, v, z), (a, v, alt)
    equal([send(left, i) for i in range(4)], [send(right, i) for i in range(4)])
    equal([maps[left], maps[right]], [(3, 3, 0, 0), (3, 3, 1, 1)])
    equal([singleton(left, i) for i in (0, 1)], [F(13, 16), F(3, 4)])
    equal([singleton(right, i) for i in (0, 1)], [F(3, 4), F(13, 16)])
    print('Menus: 8 columns, 64 pairs, 16 identifying trees, 11 classes, 256 subsets')


def prices(cols):
    # Rows in the order R,D,H,P. Columns are the words 00,01,10,11.
    lamp = dict(zip("ABUVZX", (cols[g, t] for g, t in
                               ((2, 5), (5, 9), (4, 5), (3, 5), (6, 9), (5, 8)))))
    lamp.update(O=(0,)*4, I=(1,)*4)
    four = list(map(''.join, product('ABZV', repeat=3)))
    errors = {}
    for a, b, c in product(lamp, repeat=3):
        errors[a+b+c] = [[(lamp[a][m] != x)+(lamp[c if x else b][m] != y)
                          for x, y in WORDS] for m in range(4)]
    full = {p for p, rows in errors.items() if len({r.index(0) for r in rows}) == 4}
    equal(len(full), 16)

    def recode(rows, labels):
        out = [[0]*4 for _ in range(4)]
        for i in range(4):
            for j, dest in enumerate(labels):
                out[i][int(dest)] += rows[i][j]
        return out

    def distance(a, b, den):
        return F(sum(abs(x-y) for u, v in zip(a, b) for x, y in zip(u, v)), 8*den)

    def delay(rows):
        return sum(max(v[1], v[0]+v[2]+v[3]) for v in zip(*rows))

    for q in map(F, (0, '1/16', '1/4', '3/10', '1/3', '3/8', '3819/10000',
                     '382/1000', '2/5', '49/100', '1/2')):
        x, d = q.numerator, q.denominator
        u, den = d-x, d*d
        peak, mid, low = u*u, x*u, x*x
        laws = {p: [[(peak, mid, low)[n] for n in row] for row in tab]
                for p, tab in errors.items()}
        for k, choices in enumerate((laws, full, four)):
            equal(max(delay(laws[p]) for p in choices),
                  3*den+max(0, peak-3*low-k*(mid-low)))
        # A positive gain on a single word would suffice to violate
        # the bound even if arbitrary recoding were permitted.
        for p in four:
            for r, j, _, v in zip(*laws[p]):
                equal(x*d*j <= min(mid*r+peak*v, mid*v+peak*r), True)
        for a, third in [('V', 'VAZ'), ('B', 'BZA')]:
            dest = laws['A'+a+'X']
            plain = laws['A'+a+'B']
            l = recode(laws['A'+a+'A'], '0132')
            r = laws['A'+a+'Z']
            t = recode(laws[third], '0313')
            draw = [[F(x*(l[i][j]+r[i][j])+(d-2*x)*t[i][j], d)
                     for j in range(4)] for i in range(4)]
            equal(distance(dest, plain, den), q*(1-2*q)/4)
            equal(distance(dest, draw, den), (1-q)**2*(1-2*q)/4)
            rr, j, _, pp = (row[2] for row in dest)
            reward = F(x*d*j-mid*rr-peak*pp, 4*max(peak, x*d)*den)
            equal(reward, min(distance(dest, draw, den), distance(dest, plain, den)))
    print('Transfer: 512 trees, 11 rates, binary payoffs and both sharp reconstructions')


def inference(cols):
    first, broad, single, late, other = (cols[x] for x in ((2,5),(3,5),(4,5),(5,9),(6,9)))
    # Superset of feasible columns at any time. It forbids a specific balanced split.
    possible = [c for c in product(BITS, repeat=4) if c[0] == c[2] or c[2] == c[3]]
    equal(len(possible), 12)
    equal(set(cols.values()) <= set(possible), True)
    for q in map(F, (0, '1/16', '1/5', '1/4', '3/8', '49/100', '1/2')):
        u = 1-q
        full, limited = u*u, (3*u*u+q*u)/4
        parity, mid = full+q*q, (u+full+q*q)/2
        equal(decision((first, late, late), q), (full, u, parity))
        equal(decision((first, broad, single), q), (full, mid, mid))
        equal(decision((first, broad, other), q), (full, mid, mid))
        equal(decision((first, broad, cols[5, 8]), q), (full, mid, mid))
        x, _, y = decision((other, broad, broad), q)
        equal((x, y), (limited, mid))
        fixed = []
        for a, b, c in product(possible, repeat=3):
            n, _, v = decision((a,b,c), q)
            equal(n <= full and v <= mid, True)
            if b == c:
                fixed.append((n, v))
                if len(set(zip(a, b))) == 4:
                    equal((n, v), (full, parity))
                else:
                    equal(n <= limited, True)
        for w in map(F, (0, '1/5', '2/5', '1/2', '4/5', 1)):
            top = max(w*n+(1-w)*v for n, v in fixed)
            margin = min((1-w)*q*(1-2*q)/2, w*u*(1-2*q)/4)
            equal(w*full + (1-w)*mid - top, margin)
    print('Decisions: 1728 feedback tables per rate, 144 fixed, 7 rates and 6 question mixtures')


def three_levels():
    # Forget the lattice. Exclude just the target partition and its negation.
    banned = {(1, 0, 0, 1), (0, 1, 1, 0)}
    masks = [c for c in product(BITS, repeat=4) if c not in banned]
    counts = Counter()
    for a, b, c in product(masks, repeat=3):
        plan = a, b, c
        raw = {(a[i], plan[1+a[i]][i]) for i in range(4)}
        if len(raw) < 4:
            continue
        n = sum(len({plan[1+x][i] for i in range(4) if a[i] != x}) == 1 for x in BITS)
        counts[n] += 1
        for q in (F(1, 4), F(3, 8)):
            full, _, score = decision(plan, q)
            v = q*(1-2*q)
            equal(full, (1-q)**2)
            equal(score, full+q*q+n*v/4)
            masses = []
            for x, y in WORDS:
                masses.append(sum((1-q if x == a[i] else q) *
                                  (1-q if y == plan[1+x][i] else q) for i in range(4))/4)
            want = [F(1, 4)]*(4-2*n) + [(1+v)/4, (1-v)/4]*n
            equal(sorted(masses), sorted(want))
            price = ((1+v)*log2(1+v)+(1-v)*log2(1-v))/4
            equal(abs(sum(t*log2(4*t) for t in masses)-n*price) < 1e-13, True)
    equal(set(counts), {0, 1, 2})
    print('Four origins: 2744 indirect plans, full by specialization count', sorted(counts.items()))


def quantum():
    # q=1/4. Squared Gram overlap, test coefficient and rational bound.
    s2 = F(3,4)
    c2, cs = 9*s2/16, 3*s2/4
    triangle = (4 - 8*cs + (2+2*s2)*c2)/(2*(1-c2))
    equal(triangle, F(125,148))
    upper = F(1,2)+triangle/4
    equal((F(17,32)+upper)/2, F(1471,2368))
    equal(F(5,8)-F(1471,2368), F(9,2368))
    # A product projector onto (|00>+4 sqrt(3)|01>)/7 for answering "different".
    # The first output is measured at 0, the second against (1,4 sqrt(3))/7.
    no = {0:F(3,4), 1:F(1,4)}
    axis = {0:F(75,196), 1:F(169,196)}
    success = (2 + 2*no[0]*axis[1] - no[0]*axis[0] - no[1]*axis[1])/4
    equal(success, F(547,784))
    equal(success-F(11,16), F(1,98))
    print('Stored carriers: dedicated product test 547/784, universal fixed mean <= 1471/2368')


def corners():
    # Direct Born probabilities. Search over measurement directions instead
    # of solving the scalar equation in the derivation.
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def vec(a, b, s, t):
        return tuple(s*x+t*y for x, y in zip(a, b))

    def tensor(a, b):
        return tuple(x*y for x in a for y in b)

    for q in (0., .125, .25, .375, .39, .4, .49, .5):
        v0 = (sqrt(1-q), sqrt(q))
        v1 = tuple(reversed(v0))
        p0, p1 = (-v0[1], v0[0]), (v1[1], -v1[0])
        e, g = tensor(v0, v1), tensor(p0, p1)
        plus, minus = tensor(v1, v1), tensor(v0, v0)
        left, right = tensor(p0, v1), tensor(v0, p1)
        k = sqrt(.5)
        b, c = vec(left, right, k, k), vec(left, right, k, -k)

        def read(z):
            y = sqrt(1-z*z)
            normal, side = vec(e, b, y, -z), vec(e, b, z, y)
            p, n = vec(side, c, k, k), vec(side, c, k, -k)
            axes = (normal, p, n, g)
            for i, j in product(range(4), repeat=2):
                equal(abs(dot(axes[i], axes[j])-(i == j)) < 1e-12, True)
            center = dot(normal, e)**2 + dot(g, e)**2
            endpoints = dot(p, plus)**2 + dot(n, minus)**2
            cross = dot(n, plus)**2 + dot(p, minus)**2
            return (center+endpoints)/4, (2*center+endpoints+cross)/4

        def best(axis):
            lo, hi = 0., 1.
            for _ in range(70):
                x, y = (2*lo+hi)/3, (lo+2*hi)/3
                if read(x)[axis] < read(y)[axis]:
                    lo = x
                else:
                    hi = y
            return max(read(z)[axis] for z in (0., 1., (lo+hi)/2))

        j, h = best(0), best(1)
        t = 1-2*q
        equal(abs(h-(.5+(t*t+t*sqrt(8+t*t))/8)) < 1e-12, True)
        f = (1-q)**2
        parity = f+q*q
        joint = (f+(1-q+parity)/2)/2
        fixed = max(f+parity, j+h)/2
        if q in (.25, .39):
            equal(fixed < joint, True)
        if q in (.4, .49):
            equal(fixed > joint, True)
        if q == .25:
            equal(abs(fixed-.603167438922) < 1e-11, True)
        if q == .4:
            equal(abs(fixed-.460484188784) < 1e-11, True)
            equal((read(.8)[0]+h)/2 > joint, True)
    print('Stored optima: two measurements on raw product states, 8 rates')


def crossing(q):
    # Rational bracket for the sign at w=1/2. D(x) increases, (1-3x)^2
    # decreases on [0,1/3]. Use t>0 and 1/sqrt(D)=t/(1-3x).
    t = 1-2*q
    lo, hi = F(0), F(1, 3)
    for _ in range(72):
        x = (lo+hi)/2
        if t*t*((1+x)**2+2*x**3) < (1-3*x)**2:
            lo = x
        else:
            hi = x
    # The expression before subtracting sqrt(8+t^2) decreases with x.
    def positive_side(x):
        p = 6+t-2*t*(1+6*x+3*x*x)/((1+x)*(1-3*x))
        equal(p > 0, True)
        return p*p > 8+t*t
    equal(positive_side(lo), positive_side(hi))
    return positive_side(lo)


def turns():
    for p in BITS:
        one = hit(FRESH[1-p])
        for history in (one, hit(hit(FRESH[p]))):
            for paid in BITS:
                old = hit(history)
                new = step(step(renew(old) if paid else old))
                equal(bool(new & PORT), bool(paid))
    d, a, t, i, c = F(3,4), F(4,21), F(1,3), F(2,3), F(32,21)
    winner, later = 1/(1-d*d), d/(1-d*d)
    strip, keep = 1+d*a, a/(1-d)
    equal(tuple(21*x for x in (winner, later, strip, keep)), (48,36,24,16))
    equal(i*strip + t*winner, c)
    equal((1-t)*later + t*d*c, c)
    equal(a+d*c+t*d*(later-c) < c, True)
    split, failure, retry = 2*t*(1-t), i*i, t*t
    equal((split, failure, retry), (F(4,9),F(4,9),F(1,9)))
    equal(split/(1-retry), F(1,2))
    # Three sample slots. Both sides of d < (1+da)(1−d²) are positive.
    d2 = F(3,4)**3
    equal(d2*(1-a*(1-d2))**2 < (1-d2)**2, True)
    print('Turns: recorded investment, continuation values, lottery, three-slot failure')


if __name__ == '__main__':
    data = replay()
    records(data)
    prices(data)
    inference(data)
    three_levels()
    quantum()
    corners()
    equal(crossing(F('0.39188731454')), True)
    equal(crossing(F('0.39188731455')), False)
    print("Equal weights: rational bracket 0.39188731454..0.39188731455")
    turns()
