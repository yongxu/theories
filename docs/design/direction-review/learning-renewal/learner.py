"""The learner receives coordinates and paid response errors, never the field."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod
from typing import Callable

Mask = tuple[int, ...]
Vector = tuple[Q, ...]
Formula = tuple[tuple[Mask, Q], ...]
Regions = tuple[Mask, ...]


def revise(regions: Regions, old: Formula, new: Formula) -> Regions:
    """Link simultaneous losses and additions only if there is a unique pair."""
    before, after = set(dict(old)), set(dict(new))
    lost, gained = before - after, after - before
    if len(lost) != 1 or len(gained) != 1:
        return regions
    joined = set(lost.pop()) | set(gained.pop())
    keep = []
    for region in regions:  # disjoint by construction
        if joined.intersection(region):
            joined.update(region)
        else:
            keep.append(region)
    return tuple(sorted(keep + [tuple(sorted(joined))]))


def feature(x: Vector, keep: Mask) -> Q:
    return prod((x[i] for i in keep), start=Q(1))


def value(rule: Formula, x: Vector, mask: Mask) -> Q:
    return sum((c * feature(x, s) for s, c in rule if set(s) <= set(mask)), Q(0))


def without(mask: Mask, i: int) -> Mask:
    return tuple(j for j in mask if j != i)


def infer(x: Vector, total: Q, query: Callable[[Mask], Q],
          hints: tuple[Mask, ...], regions: Regions = ()) -> Formula:
    """Paid queries hold x still. A hint is a candidate, never an answer."""
    full = tuple(range(len(x)))
    if any(t <= 0 for t in x) or total < 0:
        raise ValueError("positive contact and nonnegative reading required")
    rule: Formula = ()
    left = total

    def residual(mask: Mask) -> Q:
        return query(mask) - value(rule, x, mask)

    def record(mask: Mask, amount: Q) -> None:
        nonlocal left, rule
        if not 0 < amount <= left:
            raise ValueError("inconsistent with positive additive readings")
        rule += ((mask, amount / feature(x, mask)),)
        left -= amount

    for mask in hints:
        if not left:
            break
        part = residual(mask)
        if part > 0 and all(residual(without(mask, i)) == 0 for i in mask):
            record(mask, part)

    def shrink(mask: Mask, part: Q) -> None:
        # Keep the last positive reading. No extra charge for reading it back.
        for i in mask:
            trial = without(mask, i)
            response = residual(trial)
            if response > 0:
                mask, part = trial, response
        record(mask, part)

    unresolved = set(hints) - set(dict(rule))
    for region in regions:
        if left and any(set(h) <= set(region) for h in unresolved):
            part = residual(region)
            if part > 0:
                shrink(region, part)

    # Even after a successful guess, account for *all* remaining response.
    while left:
        shrink(full, left)
    return tuple(sorted(rule))


@dataclass(frozen=True)
class Charge:
    kind: str
    mask: Mask
    command: Q
    error: Q


@dataclass(frozen=True)
class Attempt:
    log: tuple[Charge, ...]
    learned: Formula
    remaining: int
    status: str

    @property
    def ready(self) -> bool:
        return self.status == "aligned"


class Empty(Exception):
    pass


def attempt(balance: int, inherited: Formula, x: Vector, z: Vector,
            feedback: Callable[[Vector, Mask, Q], Q], guide: bool,
            regions: Regions = ()) -> Attempt:
    """New apparatus. No state from earlier contacts except the given record."""
    log: list[Charge] = []
    mask = tuple(range(len(x)))
    rule = inherited

    def pay(kind: str, inputs: Vector, keep: Mask, command: Q) -> Q:
        nonlocal balance
        if balance < 1:
            raise Empty
        balance -= 1
        error = feedback(inputs, keep, command)
        log.append(Charge(kind, keep, command, error))
        return error

    def probe(keep: Mask) -> Q:
        return pay("probe", x, keep, Q(0))

    try:
        prior = value(inherited, x, mask)
        miss = pay("predict", x, mask, prior)
        if miss:
            hints = tuple(s for s, _ in inherited) if guide else ()
            rule = infer(x, prior + miss, probe, hints, regions)
        # There is no opportunity to copy the answer or retry on z.
        error = pay("take", z, mask, value(rule, z, mask))
        status = "miss" if error else "aligned"
    except Empty:
        status = "empty"
    return Attempt(tuple(log), rule, balance, status)
