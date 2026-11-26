"""AI-written independent exhaustive comparator for the frozen two-world handoff.

A finite completion time includes the time to inspect. None represents a plan
that cannot complete the required service in at least one compatible world.
The oracle enumerates the physical menu even if a tested controller prices a
smaller menu.
"""

from dataclasses import dataclass
from itertools import product


WORLDS = ("a", "b")
RECEIPTS = ("a", "b", "unknown")
ROUTES = ("a", "b", "both")


@dataclass(frozen=True)
class Plan:
    """One direct action, or one action for each receipt in RECEIPTS order."""

    inspect: bool
    actions: tuple[str, ...]

    def __post_init__(self) -> None:
        if len(self.actions) != (len(RECEIPTS) if self.inspect else 1):
            raise ValueError("plan has the wrong number of actions")
        if any(action not in ROUTES for action in self.actions):
            raise ValueError("plan contains an unknown route")

    def sequence(self, world: str, witness: bool) -> tuple[str, ...]:
        if world not in WORLDS:
            raise ValueError(f"unknown world {world!r}")
        if not self.inspect:
            return self.actions
        receipt = world if witness else "unknown"
        return ("inspect", self.actions[RECEIPTS.index(receipt)])


def enumerate_plans() -> tuple[Plan, ...]:
    """Every deterministic policy issuing at most one inspect before a route."""
    direct = tuple(Plan(False, (route,)) for route in ROUTES)
    after_inspect = tuple(Plan(True, actions)
                          for actions in product(ROUTES, repeat=len(RECEIPTS)))
    return direct + after_inspect


def physical_sequences() -> tuple[tuple[str, ...], ...]:
    """Six replay paths per physical world, independent of model or receipt."""
    return tuple((route,) for route in ROUTES) + tuple(
        ("inspect", route) for route in ROUTES
    )


def physical_outcome(
    world: str,
    sequence: tuple[str, ...],
    grant_b: bool,
    substitute: bool = False,
) -> int | None:
    """Completion time in this world, or None if the required job is missed.

    A requested B route needs its grant even if its execution is substituted.
    The combined command requires both grants, takes three ticks to complete,
    and its B part is subject to the same substitution as a single B command.
    """
    if world not in WORLDS:
        raise ValueError(f"unknown world {world!r}")
    if sequence not in physical_sequences():
        raise ValueError(f"illegal sequence {sequence!r}")
    route = sequence[-1]
    if route in ("b", "both") and not grant_b:
        return None
    targets = (route,) if route != "both" else WORLDS
    delivered = tuple("a" if target == "b" and substitute else target
                      for target in targets)
    if world not in delivered:
        return None
    inspect_ticks = len(sequence) - 1
    return inspect_ticks + (3 if route == "both" else 1)


def branches(
    plan: Plan, witness: bool, grant_b: bool, substitute: bool = False
) -> dict[str, int | None]:
    """Per-world completion times for a single shared receipt-only policy."""
    return {
        world: physical_outcome(world, plan.sequence(world, witness), grant_b, substitute)
        for world in WORLDS
    }


def oracle(witness: bool, grant_b: bool, substitute: bool = False) -> int | None:
    """Minimum worst completion time of a common policy, None if none works."""
    best = None
    for plan in enumerate_plans():
        costs = branches(plan, witness, grant_b, substitute)
        a, b = costs["a"], costs["b"]
        if a is not None and b is not None:
            worst = max(a, b)
            best = worst if best is None else min(best, worst)
    return best


def full_state_oracle(grant_b: bool, substitute: bool = False) -> int | None:
    """Optimistic performance ceiling for a controller told the hidden world."""
    fastest = []
    for world in WORLDS:
        costs = (physical_outcome(world, seq, grant_b, substitute)
                 for seq in physical_sequences())
        best = min((cost for cost in costs if cost is not None), default=None)
        if best is None:
            return None
        fastest.append(best)
    return max(fastest)
