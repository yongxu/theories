"""Synthetic worlds for PROTOCOL.zh.md. No learner is used here."""
from dataclasses import dataclass
from random import Random

if not __debug__:
    raise RuntimeError("Run the synthetic experiment with Python assertions enabled.")

Perm = tuple[int, ...]
Call = tuple[Perm, Perm]
SPLITS = (("train", 601, 96, 6, 3), ("same", 607, 48, 6, 3),
          ("large", 1009, 64, 10, 9), ("near", 1301, 64, 10, 9),
          ("twins", 1201, 32, 10, 9))


def mul(a: Perm, b: Perm) -> Perm:
    return tuple(a[i] for i in b)


def inv(a: Perm) -> Perm:
    return tuple(a.index(i) for i in range(len(a)))


def active(a: Perm, b: Perm) -> bool:
    return mul(a, b) != mul(b, a)


def put(left, x, y):
    return (x, y) if left else (y, x)


@dataclass(frozen=True)
class Case:
    x: Perm
    v: Perm
    a: Perm
    b: Perm
    ks: tuple[Perm, ...]
    target: Perm
    left: bool

    @property
    def u(self):
        return mul(self.x, inv(self.target))

    @property
    def z(self):
        return mul(*put(self.left, self.x, self.v))

    def actions(self):
        """Direct history of the present X, including its birth."""
        return ((self.a, self.b), put(self.left, self.x, self.v),
                *((self.x, k) for k in self.ks), put(self.left, self.x, self.z))

    def local(self):
        """Compute each candidate from just the birth and two incident events."""
        birth, first, *middle, _ = self.actions()
        x = mul(*birth)
        z = mul(*first)
        return tuple((x, *put(first[0] == x, mul(p, q), z), q) for p, q in middle)

    def key(self):
        return self.actions(), self.target


def valid(x, k, a, ks):
    """Structural admission only. No reward or model output is consulted."""
    u, b = mul(x, inv(k)), mul(inv(a), x)
    m = inv(mul(k, k))
    v = mul(x, m)
    n = mul(v, x)
    roles = (x, u, a, b, v, m, n, *ks, *(mul(x, q) for q in ks))
    if len(set(roles)) != len(roles):
        return False
    if not all(active(p, q) for p, q in ((u, k), (a, b), (x, v), (x, m), (n, x))):
        return False
    for q in ks:
        j = mul(x, q)
        if not active(x, q):
            return False
        for left, right in ((j, m), (n, j)):
            if not active(left, right) or mul(left, right) in set(roles) - {u}:
                return False
    return True


def extend(p, width):
    return (*p, *range(len(p), len(p) + width))


def generate(split):
    label, seed, count, size, width = split
    rng = Random(seed)
    points = range(size)
    draws, partner_draws = 0, 0
    cases = []
    for _ in range(count):
        while True:
            draws += 1
            if draws > 100000:
                raise RuntimeError(("no stage", split, draws, len(cases)))
            i, j = rng.sample(points, 2)
            x = list(points)
            x[i], x[j] = x[j], x[i]
            x = tuple(x)
            k = tuple(rng.sample(points, size))
            a = tuple(rng.sample(points, size))
            ks = [k]
            if not valid(x, k, a, ks):
                continue
            for _ in range(200):
                partner_draws += 1
                q = tuple(rng.sample(points, size))
                if mul(q, q) != mul(k, k) and valid(x, k, a, ks + [q]):
                    ks.append(q)
                if len(ks) == width:
                    break
            if len(ks) == width:
                break
        targets = [k]
        if label in ("near", "twins"):
            tail = 3 if label == "near" else 2
            x, a, k = (extend(p, tail) for p in (x, a, k))
            ks = [extend(q, tail) for q in ks]
            extra = (*k[:size], *range(size + 1, size + tail), size)
            ks.append(extra)
            targets = [k, extra] if label == "twins" else [k]
        rng.shuffle(ks)
        for left in (True, False):
            for target in targets:
                if not valid(x, target, a, ks):
                    raise ValueError(("extension", label, x, target, a, ks))
                v = mul(x, inv(mul(target, target)))
                cases.append(Case(x, v, a, mul(inv(a), x), tuple(ks), target, left))
    return cases, {"base_draws": draws, "other_partner_draws": partner_draws}


# A mark is absent (None), or (direction, address). Direction None means made.
Mark = tuple[bool | None, Perm] | None


def on_loss(side: bool, i, j, p, mine: Mark, theirs: Mark) -> Mark:
    if mine == (side, j):
        return mine
    if theirs == (not side, i):
        return None
    if theirs == (None, p):
        return side, j
    if mine == (None, p):
        return None
    if theirs is not None and theirs[0] is None:
        return side, theirs[1]
    return None


class World:
    def __init__(self, here):
        self.here = set(here)
        self.notes = {}

    def drop(self, u):
        self.here.remove(u)
        self.notes.pop(u, None)

    def meet(self, x, y, *, expect_birth=None, expect_product=None):
        assert x in self.here and y in self.here and active(x, y)
        p = mul(x, y)
        assert expect_product is None or p == expect_product
        birth = p not in self.here
        assert expect_birth is None or birth == expect_birth
        if birth:
            self.here.add(p)
            self.notes.pop(p, None)
            self.notes[x] = self.notes[y] = (None, p)
        else:
            self.drop(p)
            a, b = self.notes.get(x), self.notes.get(y)
            self.notes[x] = on_loss(True, x, y, p, a, b)
            self.notes[y] = on_loss(False, y, x, p, b, a)
        return p

    def offers(self):
        for i in sorted(self.here):
            mark = self.notes.get(i)
            if mark is not None:
                side, j = mark
                if side is not None and j in self.here and active(i, j):
                    yield put(side, i, j)


def cut(c: Case, selected: int | None):
    """Only choice varied is which made-address X retains at the births.
    A selected index stands for the highest score. No change to matter.
    """
    x, u, k = c.x, c.u, c.target
    s = World((u, c.v, c.a, c.b, *c.ks))
    s.meet(u, k, expect_birth=True, expect_product=x)
    s.meet(c.a, c.b, expect_birth=False, expect_product=x)
    s.meet(c.a, c.b, expect_birth=True, expect_product=x)
    s.meet(*put(c.left, x, c.v), expect_birth=True, expect_product=c.z)
    held = None
    for index, q in enumerate(c.ks):
        j = s.meet(x, q, expect_birth=True)
        if index == selected:
            held = (None, j)
    # Substitute only the last-product register exported in this contact.
    s.notes[x] = held
    s.meet(*put(c.left, x, c.z), expect_birth=False, expect_product=c.v)
    s.meet(u, k, expect_birth=False, expect_product=x)
    s.drop(u)
    return s


def replay(c: Case, selected: int | None):
    s = cut(c, selected)
    steps = []
    for _ in range(2):
        offers = list(s.offers())
        if not offers:
            break
        if len(offers) != 1:
            raise ValueError(("fork", c, selected, offers))
        steps.append(s.meet(*offers[0]))
    return c.x in s.here, steps
