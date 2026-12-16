"""What can participant 1 do with a local file, a public memory and two ticks?"""

from functools import lru_cache
from itertools import permutations, product
import json

from decisions import demand, minimal, result
from paid import PAIRS, inherited, meeting, perform, verify_source
import ask

PIN = "92230170c9bbb311ef8b1b3b70d8a38e264efcc51782ca611bdf7b4b82b675bf"
OLD = (342087, 454745, 284811, 477987, 328693, 140006)
STRESS = (284811, 342087, 328693, 477987, 454745, 140006)
PEOPLE, PLACES = (0, 1, 1, 0), (1, 0, 0, 1)
INTENTS = ("invite", "decline", "silentYes", "silentNo")


def layout(scores):
    return meeting.best_reply(dict(zip(PAIRS, scores, strict=True)), 4)


def seen(scores):
    f = layout(scores)
    return scores[0], scores[3], scores[4], tuple(i for i in range(4) if f[i] == 1)


@lru_cache(None)
def completions(profile):
    return tuple(s for s in permutations(OLD) if seen(s) == seen(profile))


@lru_cache(None)
def appointment(f, limit=None):
    return meeting.actual(f, 2, 0, 3, PEOPLE, PLACES, limit=limit)


def revised(f):
    return (f[0], 0, *f[2:])


def encode(code, intent):
    return str(code) if intent == "invite" else str(1 - code) if intent == "decline" else "blank"


def possible(profile, memory, changed=False, reliable=True):
    """One information set, with failure of the original appointment observed.
    For every admissible convention and choice include all compatible completions.
    No previous symbol is revealed when memory is None.
    """
    for scores in completions(profile):
        f = layout(scores)
        before, after = bool(appointment(f)), bool(appointment(revised(f)))
        for code, intent in product(range(2), INTENTS):
            if memory is not None and not changed and encode(code, "invite") != memory:
                continue
            if reliable and before and intent == "invite":
                continue
            yield dict(
                scores=scores,
                plan=f,
                before=before,
                after=after,
                role=not before and after,
                posted=encode(code, intent),
                wants=intent in ("invite", "silentYes"),
                invited=intent == "invite",
                intent=intent,
                code=code,
            )


def menu(
    profile=STRESS,
    memory="0",
    changed=False,
    task="joint",
    budget=2,
    board=True,
    visitors=True,
    move=True,
    relay=2,
    first=None,
    reliable=True,
):
    """A state index is for model checking only. No id appears in a winning plan."""
    demand(task in ("joint", "diagnose", "act", "wish") and budget >= 0, "invalid request")
    worlds = list(possible(profile, memory, changed, reliable))
    actions = ("ask0", "ask3")
    words = {
        "joint": ["opened/stay", "opened/move", "already/stay", "already/move"],
        "diagnose": ["opened", "already"],
        "act": ["stay", "move"],
        "wish": ["yes", "no"],
    }
    rows = []
    ids = {}

    def state(i, left, receipt):
        key = (i, left, receipt)
        if key in ids:
            return ids[key]
        w = worlds[i]
        idx = ids[key] = len(rows)
        row = dict(accept=[], step={})
        rows.append(row)
        diagnosis = "opened" if w["role"] else "already"
        needs = w["role"] and w["invited"]
        act = "move" if needs else "stay"
        if task == "diagnose":
            row["accept"].append(diagnosis)
        elif task == "wish":
            row["accept"].append("yes" if w["wants"] else "no")
        elif not needs or (
            move and receipt and left >= 1 and appointment(revised(w["plan"]), relay)
        ):
            row["accept"].append(act if task == "act" else diagnosis + "/" + act)
        if left:
            for a in actions:
                if left == budget and first and a != first:
                    continue
                if a == "ask0":
                    out, legal = w["posted"], board
                else:
                    out, legal = ("came" if w["plan"][0] == 3 else "absent"), visitors
                to = state(i, left - 1, receipt or a == "ask0")
                row["step"][a] = [[to, out, legal]]
        return idx

    start = [state(i, budget, False) for i in range(len(worlds))]
    return dict(
        start=start, rows=rows, probes=list(actions), replies=words[task], limit=budget
    ), worlds


def follow(plan, posted, at_three):
    """A controller with just two input ports and the delivered plan."""
    asked = []
    while "ask" in plan:
        port = plan["ask"]
        symbol = posted() if port == "ask0" else at_three()
        asked.append((port, symbol))
        plan = plan["then"][symbol]
    return asked, plan["reply"]


def carry(raw="0", memory="0"):
    """Step through the actual old device; no new grade until after the choice."""
    t, _, _, _ = ask.context(48, 0)
    f, scores = ask.evaluate(48, 0, set())
    demand(f == layout(OLD) and tuple(scores[p] for p in PAIRS) == OLD, "wrong history")
    case, _ = menu(profile=OLD, memory=memory)
    strategy = result(case)["certificate"]
    asked, answer = follow(strategy, lambda: raw, lambda: "absent")
    key = t["initial"][2]["key"]
    pair = (0, 3)
    init = inherited(t["continued"][2])
    st, first = perform(init, f, pair, 0, 1, True, "batch", key, 200, "mix")
    _, unchanged = perform(st, f, pair, 2, 1, False, "batch", key, 300, "mixflip")
    fixed = None
    if answer.endswith("/move"):
        _, fixed = perform(st, revised(f), pair, 2, 1, False, "batch", key, 300, "mixflip")
    return dict(first=first, original=unchanged, asked=asked, answer=answer, after=fixed)


SCENARIOS = {
    "known": dict(profile=OLD, task="diagnose", budget=0),
    "local": dict(task="diagnose", budget=0),
    "one": dict(task="diagnose", budget=1),
    "duty": dict(task="act", visitors=False),
    "quick": dict(task="act", budget=1),
    "joint": dict(),
    "otherConvention": dict(memory="1"),
    "late": dict(first="ask3"),
    "extra": dict(first="ask3", budget=3),
    "noMemory": dict(memory=None, budget=3),
    "unstable": dict(changed=True, budget=3),
    "noBoard": dict(board=False),
    "noVisitors": dict(visitors=False),
    "noPermission": dict(move=False),
    "oneRelay": dict(relay=1),
    "wishes": dict(task="wish", budget=3),
    "otherFailure": dict(reliable=False),
    "otherFailureExtra": dict(reliable=False, budget=3),
}


def run():
    verify_source("NOTICE.zh.md", PIN)
    scenarios = {}
    for name, kw in SCENARIOS.items():
        case, worlds = menu(**kw)
        ans = result(case)
        obstruction = minimal(case)
        witnesses = [worlds[case["start"].index(i)] for i in obstruction or []]
        scenarios[name] = dict(
            possible=ans["possible"],
            worlds=len(worlds),
            witnesses=witnesses,
            plan=ans["certificate"] if ans["possible"] else None,
        )
    direct = []
    for scores in completions(STRESS):
        f = layout(scores)
        g = (3, *f[1:])
        direct.append(dict(was=f, now=g, length=len(appointment(g).route)))
    return dict(
        cases=scenarios,
        known=completions(OLD),
        stress=completions(STRESS),
        direct=direct,
        replay={raw: carry(raw) for raw in ("0", "1", "blank")},
    )


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
