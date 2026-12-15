"""Project actual payments onto the declared two-stage problem. Do not reveal quality.

For each old receipt the two possible continuations are initially pooled. Only
the authorized procedure can change the record. Asking what direct use would
have cost is a different later question from delivering a successful result.
"""

from collections import Counter, defaultdict
from itertools import combinations

from handover import Inquiry
from paid import require

TASKS = ("avoid", "tell", "deliver")
POWERS = ("hold", "direct", "allow")


def pair(t):
    possible = t["children"][:2]
    require([a["world"] for a in possible] == ["mix", "mixflip"], "different continuation")
    return possible


def problem(t, questions=TASKS, powers=POWERS, *, extend=False):
    """The same visible contract in both futures. Only after purchase will
    the reviewer have access to the realized action and actual payment."""
    rows = []
    issue = {}
    for license in powers:
        require(license in POWERS, "unknown power")
        issue[license] = []
        for branch in t["children"] if extend else pair(t):
            original = branch["uses"]["direct"]
            trial = branch["attempt"]

            def stage(option, enabled):
                q = option["quality"]
                use = enabled and option["used"]
                goals = dict(
                    avoid=["hold"] + (["use"] if use and q >= 0 else []),
                    tell=["worse" if original["quality"] < 0 else "not worse"],
                    deliver=["use"] if use and q > 0.2025 else [],
                )
                rows.append(dict(word=license, step={}, accept={k: goals[k] for k in questions}))
                return len(rows) - 1

            idx = stage(original, license != "hold" and (license != "allow" or t["start"] >= 65))
            issue[license].append(idx)
            if license == "allow" and trial["paid"] > 0:
                paid = branch["uses"]["review"]
                require(
                    trial["start"] == t["start"]
                    and paid["end"] == trial["end"] >= 64
                    and paid["end"] + trial["paid"] == t["start"],
                    "borrowed from another outcome",
                )
                nxt = stage(paid, True)
                read = f"{trial['action']}/{trial['paid']}"
                rows[idx]["step"]["review"] = [[nxt, read, True]]
    choices = list(powers)
    now = dict(
        probes=[],
        replies=choices,
        start=[0],
        limit=0,
        rows=[dict(accept=choices, give=issue, step={})],
    )
    next_menu = dict(
        questions=list(questions),
        rows=rows,
        limit=1,
        probes=["review"],
        replies=["hold", "use", "worse", "not worse"],
    )
    return dict(now=now, later=next_menu)


def can(t, questions, powers=POWERS):
    return Inquiry(problem(t, questions, powers)).solve()["possible"]


def inspect(t):
    children = pair(t)
    actual = [x["uses"]["review"] for x in children]
    moves = [x["attempt"]["action"] for x in children]
    sufficient = all(x["used"] and x["quality"] > 0.2025 for x in actual)
    pattern = "/".join(moves) if sufficient else "miss"
    early = all(x["attempt"]["paid"] > 0 for x in children)
    harmed = [x["uses"]["direct"]["quality"] < 0 for x in children]
    separate = len(set(harmed)) > 1
    # Compute the questions separately and then under one fixed first decision.
    solo = {q: can(t, [q]) for q in TASKS}
    need = can(t, TASKS)
    direct = can(t, ["deliver"], POWERS[:2])
    return dict(
        start=t["start"],
        prior=t["previous"],
        live=early,
        split=separate,
        pattern=pattern,
        **solo,
        together=need,
        without=direct,
        uniform=sufficient,
    )


def pairs(trials):
    tests = {
        "letter": (),
        "canStart": ("live",),
        "plusDecision": ("live", "prior"),
        "plusCash": ("live", "prior", "start"),
        "cashOnly": ("start",),
    }
    output = {}
    for name, features in tests.items():
        groups = defaultdict(list)
        for i, t in enumerate(trials):
            key = (t["seed"], t["inherited"], *(t["answers"][f] for f in features))
            groups[key].append(i)
        examples = []
        both = []
        compared = 0
        compared_live = 0
        for group in groups.values():
            differences = []
            active = []
            for i, j in combinations(group, 2):
                a, b = [trials[k]["answers"] for k in (i, j)]
                compared += 1
                busy = a["live"] and b["live"]
                compared_live += busy
                if a["deliver"] != b["deliver"]:
                    differences.append((i, j))
                    if busy:
                        active.append((i, j))
            if differences:
                examples.append(differences)
            if active:
                both.append(active)
        output[name] = dict(
            groups=len(groups),
            repeats=sum(len(g) > 1 for g in groups.values()),
            compared=compared,
            comparedLive=compared_live,
            differing=examples,
            active=both,
        )
    return output


def overview(trials):
    counts = Counter()
    for t in trials:
        a = t["answers"]
        counts.update({"rows": 1, a["pattern"]: 1})
        for k, v in a.items():
            if type(v) is bool:
                counts[k] += v
        counts["tellOnly"] += a["tell"] and not a["deliver"]
        counts["strictTellOnly"] += a["split"] and a["live"] and a["tell"] and not a["deliver"]
    return dict(counts=counts, groups=pairs(trials))


def previous():
    """Analyses prompted by earlier observations, never counted as new tests."""
    from report import records

    data = records("after")
    for t in data["trials"]:
        t["answers"] = inspect(t)
    summary = overview(data["trials"])
    require(summary["counts"]["keep/flip"] == len(data["summary"]["both"]), "old scope changed")
    return data["trials"], summary


if __name__ == "__main__":
    import json

    print(json.dumps(previous()[1], ensure_ascii=False, indent=2))
