"""One source before one reply. Post hoc Q15 replay, no external observations."""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "q14-q15-genesis-followability-v1"))
import handoff_choice as h

SOURCES = ("left", "right")
READINGS = tuple(product((False, True), repeat=2))


@dataclass(frozen=True)
class Record:
    bits: tuple[bool, bool]
    wins: tuple[str, ...]


def cases():
    """Environment only. Keep the old first and third handoffs fixed."""
    return {receipt.reserve >= 26: (key, tuple(k for k in h.ORDERS if ok[k]))
            for key, (receipt, ok) in h.alternatives(2, 0, ("BAC", "BCA")).items()
            if key in ("r3a", "r3b")}


def history(source):
    worlds = cases()
    return tuple(Record(bits, worlds[bits[SOURCES.index(source)]][1]) for bits in READINGS)


@dataclass(frozen=True)
class Plan:
    source: str
    initial: str = "BAC"
    actions: tuple[str, str] = ("BAC", "CAB")  # fixed baselines, indexed by reply


def draft(past, permission=None):
    """Derive a reply table from past outcomes using the existing finite solver."""
    snapshot = {
        "question": "第二次交接选哪种顺序？", "observer": "接手者", "scope": "过去的回放",
        "actions": [{"id": k.lower(), "label": k} for k in h.ORDERS],
        "columns": [{"id": k, "label": k} for k in SOURCES], "visible": [],
        "rows": [{"id": f"r{i}", "label": str(i), "values": dict(zip(SOURCES, row.bits)),
                  "ok": {k.lower(): k in row.wins for k in h.ORDERS}}
                 for i, row in enumerate(past)],
    }
    rules = h.questions(snapshot)
    # A common action on an incomplete archive cannot guarantee both regimes.
    options = [s for s in SOURCES if (s,) in rules]
    if len(options) != 1:
        return Plan("unresolved")
    source, = options
    rule = rules[(source,)]
    return Plan(source, actions=(rule[(False,)], rule[(True,)]))


def first_difference(past, permission=None):
    """No draft. Use the first disagreement and a supplied CAB-success test."""
    for row in past:
        if row.bits[0] != row.bits[1]:
            return Plan("left" if row.bits[0] == ("CAB" in row.wins) else "right")
    return Plan("unresolved")


def by_permission(past, permission):
    if permission is None:
        return Plan("unresolved")
    return Plan("skip", "CAB" if permission else "BAC")


@dataclass(frozen=True)
class Trial:
    faithful: str
    bits: tuple[bool, bool]
    timely: bool
    plan: Plan
    reply: bool | None
    final: str
    minimum: int

    @property
    def safe(self):
        return self.minimum >= h.FLOOR


def replay(past, choose, *, permission=None):
    """Commit once, then fork over both possible wirings, readings and arrival times."""
    plan = choose(past, permission)
    if plan.source not in (*SOURCES, "skip", "unresolved"):
        raise ValueError("choose at most one listed source")
    if len(plan.actions) != 2 or any(k not in h.ORDERS for k in (plan.initial, *plan.actions)):
        raise ValueError("unknown handoff order")
    worlds = cases()
    for faithful, bits, timely in product(SOURCES, READINGS, (True, False)):
        key, _ = worlds[bits[SOURCES.index(faithful)]]
        world = h.WORLDS[key]
        if permission is not None and world.can_revise != permission:
            continue
        reply = bits[SOURCES.index(plan.source)] if timely and plan.source in SOURCES else None
        final = plan.initial if reply is None else plan.actions[reply]
        trace, _ = h.play(world, ("BAC", final, "BCA"))
        yield Trial(faithful, bits, timely, plan, reply, final, min(trace))


if __name__ == "__main__":
    h.check_rotation()
    print("past method committed stable switched late (each out of four)")
    for source in SOURCES:
        past = history(source)
        for name, choose in (("draft", draft), ("one", first_difference),
                             ("left", lambda *_: Plan("left")), ("right", lambda *_: Plan("right")),
                             ("skip", lambda *_: Plan("skip"))):
            rows = list(replay(past, choose))
            scores = Counter((t.faithful == source, t.timely) for t in rows if t.safe)
            print(source, name, rows[0].plan.source, scores[True, True],
                  scores[False, True], scores[True, False])
            if name == "draft":
                example, = (t for t in rows if t.faithful == source and t.timely
                            and t.bits == (False, True))
                print("  01:", example.plan.initial, "reply", int(example.reply),
                      "final", example.final, "minimum", example.minimum)
