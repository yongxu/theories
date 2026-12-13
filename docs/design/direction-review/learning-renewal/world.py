"""Two actual mouths on the integer line, one moving medium. No episode clock."""
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import sys

from learner import Attempt, Formula, Mask, Regions, Vector, attempt, revise

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check_formation import WORK, step  # the original integer-line evolution

SITES = ((-7, -4), (-6, -5))
BLOCKS = (((0,), (1, 2, 3), Q(2, 3)),
          ((4, 5), (6, 7, 8), Q(3, 5)),
          ((9, 10, 11), (12, 13, 14, 15), Q(5, 7)))


@dataclass(frozen=True)
class Medium:
    slots: tuple[int, ...] = (0, 0, 0)
    head: int = 0
    pressure: int = 0
    drift: Q = Q(0)

    def terms(self) -> Formula:
        return tuple((fixed + (pool[j],), c)
                     for (fixed, pool, c), j in zip(BLOCKS, self.slots, strict=True))

    def contact(self, side: int) -> tuple[Vector, Vector]:
        x = tuple(Q(18 + j, 17) + (self.pressure + side + self.drift) / 289
                  for j in range(16))
        if self.drift:
            base = Q(2, 5) if side else Q(1, 32)
            z = tuple(base + (j + self.drift) / 100000 for j in range(16))
        else:
            z = tuple(Q(1, 2) + t / 3 for t in reversed(x))
        return x, z

    def feedback(self, x: Vector, mask: Mask, command: Q) -> Q:
        # World-side computation, independent of the learner's evaluation.
        response = Q(0)
        for support, coefficient in self.terms():
            for i in support:
                coefficient *= x[i] if i in mask else 0
            response += coefficient
        return response - command

    def driven(self, side: int, action: Q) -> "Medium":
        # A withdrawal drives the next cam. A failed attempt does not.
        p = (int(100 * action) + side) % 17
        i = self.head
        slots = list(self.slots)
        width = len(BLOCKS[i][1])
        slots[i] = (slots[i] + 1 + p % (width - 1)) % width
        return Medium(tuple(slots), (i + 1) % len(slots), p,
                      self.drift / (1 + self.drift))


@dataclass(frozen=True)
class Kit:
    balance: int
    record: Formula = ()
    regions: Regions = ()


@dataclass(frozen=True)
class State:
    kits: tuple[Kit | None, Kit | None]
    field: frozenset[int] = WORK[0]
    phase: int = 0
    medium: Medium = Medium()

    @property
    def stopped(self) -> bool:
        return not any(self.kits)


@dataclass(frozen=True)
class Conditions:
    yield_per_site: int = 32
    guide: bool = True
    route: bool = True
    material: bool = True
    link: bool = False
    consult: bool = True
    guard: bool = False
    capacity: int | None = None

    def carry(self, amount: int) -> int:
        return amount if self.capacity is None else min(amount, self.capacity)


@dataclass(frozen=True)
class Event:
    side: int
    attempt: Attempt
    status: str
    site: int
    received: int = 0
    rebuilt: int = 0
    overflow: int = 0


def start(balance: int = 51, both: bool = False, drift: bool = False) -> State:
    if balance < 0:
        raise ValueError("negative initial balance")
    return State((Kit(balance), Kit(balance) if both else None),
                 medium=Medium(drift=Q(int(drift))))


def allocate(kit: Kit, learned: Formula, n: int, available: int,
             law: Conditions) -> tuple[int, Regions]:
    """Keep enough for one fresh search before starting a new index."""
    regions = revise(kit.regions, kit.record, learned) if law.link else ()
    essential = 2 + len(learned)
    if law.guard and not kit.regions:
        cold = 2 + n * len(learned)
        if law.carry(available - essential - len(regions)) < cold:
            regions = ()
    return essential + len(regions), regions


def tick(s: State, law: Conditions = Conditions()) -> tuple[State, tuple[Event, ...]]:
    """Both choices see the same field. Old kits expire on use."""
    if law.yield_per_site < 0 or (law.capacity is not None and law.capacity < 0):
        raise ValueError("negative yield or capacity")
    events = []
    taken = set()
    kits: list[Kit | None] = [None, None]
    drive = s.medium
    for i, kit in enumerate(s.kits):
        if kit is None:
            continue
        site = SITES[s.phase][i]
        x, z = s.medium.contact(i)
        a = attempt(kit.balance, kit.record, x, z, s.medium.feedback,
                    law.guide, kit.regions if law.consult else ())
        if not a.ready or site not in s.field:
            events.append(Event(i, a, "dry" if a.ready else a.status, site))
            continue

        taken.add(site)
        # For simultaneous withdrawals, engage left then right after the
        # decisions. Neither observer reads the partially updated medium.
        drive = drive.driven(i, a.log[-1].command)
        income = law.yield_per_site if law.route else 0
        available = a.remaining + income
        fee, regions = allocate(kit, a.learned, len(x), available, law)
        if law.material and available >= fee:
            balance = law.carry(available - fee)
            kits[1 - i] = Kit(balance, a.learned, regions)
            events.append(Event(i, a, "rebuilt", site, income, fee, available - fee - balance))
        else:
            status = "no material" if not law.material else "unpaid"
            events.append(Event(i, a, status, site, income))

    successor = State((kits[0], kits[1]), step(s.field - taken), 1 - s.phase, drive)
    return successor, tuple(events)
