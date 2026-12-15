"""Continuations actually offered to a later recipient. The old signature
does not implicitly license application. Direct use is an explicit new arm.
"""

from collections import Counter, defaultdict
from hashlib import sha256
import json
import sys

from challenge import EVENTS, PAIR, PLAN
from extension import tag
from paid import (
    CHECKS,
    HERE,
    Inheritance,
    archive,
    device,
    inherited,
    np,
    perform,
    pool,
    require,
    route,
    study,
    verify_source,
    wire,
)
from pursuit import row

PIN = "aa71e3eba2b229d4d9e4c3c9e91edd1c2ea8d7344472a77d6c708b87a745932a"
SOURCE = "a1c9ab8e3347872c85a14db48a02a863ab824401b0987190ef32d0c61005cd5b"


def receive(first, entry):
    letter = inherited(entry).letter
    if first["action"] == "flip":
        letter = wire.rescale(letter, -1)
    if first["action"] == "retire":
        letter = wire.EMPTY
    require(sha256(letter).hexdigest() == first["outgoing"], "substituted program")
    return Inheritance(letter, first["end"])


def continue_from(seed, key, entry, first, *, shift=6200, worlds=EVENTS[::2]):
    current = receive(first, entry)
    start = current.balance
    fee = len(route(PLAN, 2, PAIR))
    direct = current.letter != wire.EMPTY and start >= 64 + fee
    signed = direct and first["action"] in ("keep", "flip")
    future = []
    for world, _ in worlds:
        later, attempt = perform(current, PLAN, PAIR, 2, 1, False, "batch", key, shift, world)
        verified = attempt["action"] in ("keep", "flip")
        # Application choices close before the new measurements for assessment.
        options = {
            "direct": (current.letter if direct else None, fee if direct else 0),
            "confirmed": (current.letter if signed else None, fee if signed else 0),
            "review": (later.letter if verified else None, attempt["paid"]),
            "hold": (None, 0),
        }
        apparatus = device(key, shift)
        x, y, axes, _, _ = apparatus.unseen(world, False)
        baseline = wire.act(wire.EMPTY, x, y, axes)
        uses = {}
        for name, (candidate, cost) in options.items():
            require(start >= cost + 64, "overdrawn")
            apply = candidate is not None
            actual = candidate if apply else wire.EMPTY
            chosen = wire.act(actual, x, y, axes)
            uses[name] = dict(
                used=apply,
                cost=cost,
                end=start - cost,
                changed=int(np.count_nonzero(chosen != baseline)),
                digest=pool.block_hash(chosen),
                quality=study.assess(apparatus, world, False, actual),
            )
        future.append(dict(world=world, attempt=attempt, uses=uses))
    return dict(
        seed=seed,
        source=first["world"],
        inherited=first["outgoing"],
        start=start,
        previous=first["action"],
        kind=tag(row(first)) if "assessment" in first else "missing",
        children=future,
    )


def run():
    verify_source("AFTER.zh.md", PIN)
    from evidence import checked

    require(
        SOURCE == sha256((HERE / "extension.json.gz").read_bytes()).hexdigest(),
        "earlier table changed",
    )
    source = json.loads(checked("extension"))
    trials = [
        continue_from(t["seed"], t["initial"]["key"], t["continued"], first)
        for t in source["trials"]
        for first in t["records"]
    ]
    summary = defaultdict(lambda: defaultdict(Counter))
    both, paid, split = [], 0, []
    for history in trials:
        children = history["children"]
        active = history["kind"] == "A"
        pending = active and history["previous"] == "unresolved"
        if pending:
            outcomes = [r["uses"]["direct"]["quality"] for r in children]
            if min(outcomes) < 0 < max(outcomes):
                split.append(history["seed"])
            paid += sum(r["attempt"]["paid"] > 0 for r in children)
        if all(
            r["attempt"]["action"] == a and r["uses"]["review"]["quality"] > 0.2025
            for r, a in zip(children[:2], ("keep", "flip"), strict=True)
        ):
            both.append((history["seed"], history["source"]))
        for r in children:
            groups = ["all"] + (["A", "A." + history["previous"]] if active else [])
            for name, action in r["uses"].items():
                q = action["quality"]
                for group in groups:
                    summary[group][name].update(
                        total=1,
                        used=int(action["used"]),
                        help=int(q > 0),
                        harm=int(q < 0),
                        changed=action["changed"],
                        cost=action["cost"],
                    )
    return dict(
        protocol=PIN,
        source=SOURCE,
        sources=CHECKS,
        trials=trials,
        summary=dict(
            outcomes=summary,
            splits=split,
            paidAgain=paid,
            both=both,
            verdicts=dict(
                D1=bool(split),
                D2=paid == 0,
                D3a=bool(both),
                D3b=summary["all"]["review"]["harm"] == 0,
            ),
        ),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
