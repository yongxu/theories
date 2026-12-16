"""A public extension of the original visits: permission can now depend on
one's own past encounters. No omniscient planner is installed at the desk.
"""

from collections import Counter
from itertools import permutations, product
import sys

from notice import INTENTS, encode, PEOPLE, PLACES
from paid import (
    CHECKS,
    PAIRS,
    RING,
    archive,
    inherited,
    meeting,
    original,
    perform,
    require,
    strict,
    together,
    verify_source,
)

PIN = "10982738f0fdac4ab25b8e3c625f61d25d62967ea38c5f9e703cd07c4567ba44"
ARMS = ("stay", "always", "invite", "cause", "joint", "forgot", "reversed", "denied")


def pair(a, b):
    return tuple(sorted((a, b)))


def decide(strategy, infer, previous, ask, check, authority):
    """At this local shape, only access two channels, never the hidden plan."""
    spent = []
    cause = True if infer else None
    can_read = previous is not None

    def probe(name, fn):
        require(len(spent) < 2, "too late to ask")
        spent.append((name, fn()))
        return spent[-1][1]

    move = strategy == "always"
    if strategy not in ("always", "stay"):
        if strategy == "cause" and cause is None:
            cause = not probe("b", check)
        symbol = probe("a", ask)
        move = can_read and symbol == previous
        if strategy == "joint":
            if move:
                cause = True  # invited and not served, given the declared delivery law
            elif cause is None:
                cause = not probe("b", check)
    if move and authority and len(spent) < 2:
        spent.append(("move", None))
    return dict(
        trace=spent,
        move=("move", None) in spent,
        cause=cause if strategy in ("joint", "cause") else None,
    )


def assess(f, roles, infer, prior, code, intent, caused, records):
    a, i, x, b = roles
    old = encode(code, "invite") if prior else None
    invited = intent == "invite"
    goal = caused and invited
    out = {}
    for mode in ARMS:
        rule = "joint" if mode in ("forgot", "reversed", "denied") else mode
        call = decide(
            rule,
            infer,
            None if mode == "forgot" else old,
            lambda: encode(code ^ (mode == "reversed"), intent),
            lambda: f[a] == b,
            mode != "denied",
        )
        good = call["cause"] == caused
        moved = call["move"]
        records[mode].update(
            total=1,
            changed=int(moved),
            served=int(moved and goal),
            missed=int(goal and not moved),
            violation=int(moved and not invited),
            causeRight=int(good),
            causeWrong=int(call["cause"] is not None and not good),
            actionRight=int(moved == goal),
            jointRight=int(moved == goal and good),
            ticks=len(call["trace"]),
        )
        out[mode] = call
    return out


def continue_pair(t, fixed, roles, arrived):
    a, i, x, b = roles
    p = pair(a, b)
    k = PAIRS.index(p)
    raw = t["initial"][k]
    key = raw["key"]
    path = meeting.actual(fixed, x, a, b, PEOPLE, PLACES)
    require(path and len(path.route) == 2, "not two paid relays")
    report = dict(pair=p, route=path.route, new=not arrived)
    if arrived:
        st = inherited(t["continued"][k])
        _, report["review"] = perform(st, fixed, (a, b), x, 1, False, "batch", key, 7100, "mix")
        return report
    source = raw["C"]
    require(source["end"] == 2400, "old C")
    # No D/E from another possible loss may be borrowed. The first
    # dispatch has already consumed two ticks of the pair's account.
    founding = original.follow(dict(key=key, C=dict(source, end=source["end"] - 2)))
    report["founding"] = founding
    report["extended"] = (
        founding["D"]["action"] == "extend"
        and founding["E"]["action"] == "keep"
        and founding["D"]["Q"] > 0.2025
    )
    if not founding["extra"]:
        return report
    # Invitation renewed. Remove all incidences of i before computing a route.
    # A direct visit is possible by another participant's own new choice.
    st = inherited(founding)
    direct = list(fixed)
    direct[a] = b
    local = tuple(
        e for e in meeting.file(meeting.visits(direct), x, PEOPLE, PLACES) if e[0] in (a, b)
    )
    proof = meeting.relay(local, a, b)
    require(len(proof.route) == 1 and PEOPLE[a] == (proof.slot ^ PEOPLE[b]), "broker still needed")
    report["direct"] = direct
    outcomes = {}
    for env in ("mix", "mixflip"):
        _, receipt = perform(st, tuple(direct), (a, b), x, 1, False, "batch", key, 7200, env)
        require(len(receipt["route"]) == 1 and receipt["fee"] == 1, "direct dispatch")
        outcomes[env] = receipt
    report["renewed"] = outcomes
    report["both"] = all(
        strict(r) and r["action"] == op and (r["assessment"]["changed"] > 0) == (op == "flip")
        for (_, r), op in zip(outcomes.items(), ("keep", "flip"), strict=True)
    )
    return report


def execute(seed):
    t = together.trial(seed)
    stats = Counter()
    arms = {a: Counter() for a in ARMS}
    eligible = []
    for block in t["blocks"]:
        seen = {r["pair"]: r for r in block["arrivals"]}
        f = tuple(block["new"])
        scores = {
            p: seen[p]["new"] if p in seen else original.ticks(raw["C"]["evidence"]["score"])
            for p, raw in zip(PAIRS, t["initial"], strict=True)
        }
        require(meeting.best_reply(scores, 4) == f, "wrong score table")
        for roles in permutations(range(4)):
            a, i, x, b = roles
            arrived = pair(a, b) in seen
            prior = pair(a, i) in seen
            stats.update(total=1, first=int(arrived))
            if not (f[i] == x and f[x] == i and f[b] == i and f[a] != i):
                continue
            # The two relevant edge priorities are public to i. Ties use the
            # original person numbers. A role permutation is not a new tiebreaker.
            left = 4 * scores[pair(a, i)] - a - i
            right = 4 * scores[pair(b, i)] - b - i
            infer = left >= right
            fixed = tuple(a if k == i else f[k] for k in range(4))
            before = meeting.actual(f, x, a, b, PEOPLE, PLACES)
            after = meeting.actual(fixed, x, a, b, PEOPLE, PLACES, limit=2)
            cause = before is None and after is not None
            require(after and cause == (f[a] == x) and (not infer or cause), "wrong inference")
            require(
                all(
                    not n or m
                    for n, m in zip(meeting.access(f)[x], meeting.access(fixed)[x], strict=True)
                ),
                "withdrew an old route",
            )
            ring = meeting.actual(RING, x, a, b, PEOPLE, PLACES)
            stats.update(
                eligible=1,
                met=int(arrived),
                calibrated=int(prior),
                role=int(cause),
                known=int(infer),
                ringHops=len(ring.route),
                ringInTime=int(len(ring.route) <= 2),
            )
            scene = dict(
                loss=block["lost"],
                roles=roles,
                oldPair=arrived,
                prior=prior,
                plan=f,
                infer=infer,
                role=cause,
                compare=(left, right),
                ring=ring.route,
                fixed=fixed,
                signals=[],
            )
            for code, intent in product(range(2), INTENTS):
                if before and intent == "invite":
                    stats.update(already=1)
                    continue
                outputs = assess(f, roles, infer, prior, code, intent, cause, arms)
                stats.update(
                    silences=1, disagree=int(outputs["joint"]["move"] != outputs["invite"]["move"])
                )
                scene["signals"].append(dict(code=code, intent=intent, actions=outputs))
            if cause and prior:
                require(
                    all(
                        s["actions"]["joint"]["move"]
                        for s in scene["signals"]
                        if s["intent"] == "invite"
                    ),
                    "missed obligation",
                )
                scene["continued"] = continue_pair(t, fixed, roles, arrived)
                c = scene["continued"]
                stats.update(
                    reached=1,
                    urgent=int(not infer),
                    new=int(not arrived),
                    extended=int(c.get("extended", False)),
                    preserved=int(c.get("extended") and c.get("both", False) or False),
                )
            eligible.append(scene)
    return dict(seed=seed, history=t, scenes=eligible, counts=stats, arms=arms)


def run():
    verify_source("ARRIVAL.zh.md", PIN)
    trials = [execute(seed) for seed in range(280, 312)]
    sizes, counts, examples = Counter(), Counter(), {}
    arms = {a: Counter() for a in ARMS}
    for t in trials:
        counts.update(t["counts"])
        for name in ARMS:
            arms[name].update(t["arms"][name])
        for name, n in t["counts"].items():
            if n:
                sizes[name] += 1
                examples.setdefault(name, t["seed"])
    votes = dict(
        R1=sizes["reached"] >= 2 and arms["forgot"]["served"] == 0,
        R2=counts["urgent"] > 0 and arms["cause"]["served"] < arms["joint"]["served"],
        R3=counts["extended"] > 0,
        R4=counts["preserved"] > 0,
    )
    return dict(
        protocol=PIN,
        sources=CHECKS,
        trials=trials,
        summary=dict(arms=arms, counts=counts, starts=sizes, examples=examples, verdicts=votes),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
