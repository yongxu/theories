"""Export two-stage questions. The Lean cross-check uses an independent
powerset search on the concrete transition tables, not the fork proof.
"""

import argparse
import json

from cases import encode
from crossing import question
from decisions import demand
from handover import Inquiry
from powers import problem
from report import records


def visitor(messages=1, identify=False, informed=True):
    """A signal from someone who can see where the loss occurred."""
    words = [str(i) for i in range(messages)]
    choices = ["0", "1", "2"]
    later = []
    origin = [dict(accept=[], step={"look": []}, give={})]
    for i in range(3):
        origin[0]["step"]["look"].append([i + 1, str(i) if informed else "?", True])
        send = {}
        for w in words:
            send[w] = [len(later)]
            yes = dict(visit=[v for v in choices if int(v) != i])
            if identify:
                yes["identify"] = [str(i)]
            later.append(dict(step={}, accept=yes, word=w))
        origin.append(dict(step={}, accept=words, give=send))
    return dict(
        now=dict(rows=origin, start=[0], probes=["look"], replies=words, limit=1),
        later=dict(
            rows=later, questions=list(later[0]["accept"]), probes=[], replies=choices, limit=0
        ),
    )


def two_bits(questions):
    """After inspecting two bits, exactly one bit may be reported. The recipient
    learns the question after the sender commits. Either single task is feasible."""
    choices = ["0", "1"]
    now = [dict(accept=[], step={"observe": []}, give={})]
    later = []
    for i, actual in enumerate(("00", "01", "10", "11")):
        now[0]["step"]["observe"].append([i + 1, actual, True])
        send = {}
        for w in choices:
            send[w] = [len(later)]
            goals = {q: [actual[int(q)]] for q in questions}
            later.append(dict(step={}, word=w, accept=goals))
        now.append(dict(accept=choices, step={}, give=send))
    return dict(
        now=dict(rows=now, start=[0], probes=["observe"], replies=choices, limit=1),
        later=dict(rows=later, questions=questions, probes=[], replies=choices, limit=0),
    )


def cases():
    for n in (1, 2, 3):
        yield f"visitor.{n}", visitor(n)
        yield f"visitor.locate.{n}", visitor(n, True)
    yield "visitor.blind", visitor(3, informed=False)
    for q in ("0", "1", "01"):
        yield "bits." + q, two_bits(list(q))
    for mode in ("short", "first", "last", "uncertain"):
        for amount in (96, 97, 124, 128, 129):
            yield f"356.{mode}.{amount}", question(amount, mode)
    yield "356.shelter", question(goal="shelter")
    yield "356.noRight", question(129, allow=False)
    for i, t in enumerate(records("turn")["trials"]):
        tag = f"{t['seed']}.{t['source']}"
        yield f"future.{tag}", problem(t)
        yield f"tell.{tag}", problem(t, ["tell"])
        yield f"tellMore.{tag}", problem(t, ["tell"], extend=True)
        yield f"withdraw.{tag}", problem(t, ["deliver"], ["hold", "direct"])


def encode_two(name, task):
    model = Inquiry(task)
    now = model.now
    cases = [encode(name + "." + q, c) for q, c in model.later.items()]
    demand(1 <= len(cases) <= 4, "too many goals")
    while len(cases) < 4:
        cases.append(cases[0])
    letters = list(dict.fromkeys(model.words))
    words = [letters.index(w) for w in model.words]
    demand([letters[k] for k in words] == model.words, "merged words")
    links = [[row["give"].get(a, []) for a in now["replies"]] for row in now["rows"]]
    back = {
        (i, a): tuple(links[i][j])
        for i in range(len(links))
        for j, a in enumerate(now["replies"])
        if links[i][j]
    }
    demand(back == model.give, "changed successors")
    return dict(
        name=name,
        now=encode(name, now),
        later=cases,
        words=words,
        give=links,
        depth=task["later"]["limit"],
        expected=model.solve()["possible"],
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name", nargs="?")
    p.add_argument("--lean", action="store_true")
    args = p.parse_args()
    if args.lean:
        batch = [encode_two(k, t) for k, t in cases()]
        demand(len({z["name"] for z in batch}) == len(batch), "alias")
        print(json.dumps(batch, separators=(",", ":")))
    elif args.name:
        chosen = next((t for k, t in cases() if k == args.name), None)
        if chosen is None:
            p.error("unknown problem")
        print(json.dumps(chosen, ensure_ascii=False, indent=2))
    else:
        for k, t in cases():
            print(k, "yes" if Inquiry(t).solve()["possible"] else "no")
