"""Same issued program and price, opposite effects. Reopen a pair of real records
from SECOND. Explicitly change only the public view, the task, or the funding.
"""

from functools import lru_cache

from halves import paid_bits
from handover import Inquiry
from paid import require
from report import records


@lru_cache(None)
def receipt():
    data = records("second")
    trial, account = data["trials"][19], data["openings"][4]
    require(trial["seed"] == account["seed"] == 356 and trial["source"] == "stay", "wrong example")
    cues = []
    actual = []
    for k in (1, 2):
        e = trial["children"][k]
        check = e["attempt"]
        d = e["revision"]
        u = e["uses"]["review"]
        old = account["records"][3]
        bits = paid_bits(account, old, e, 9200)
        require(
            check["incoming"] == old["outgoing"]
            and check["action"] == "flip"
            and check["paid"] == 33
            and check["end"] == 124
            and u["used"],
            "changed premise",
        )
        cues.append(
            tuple(check[x] for x in ("action", "paid", "incoming", "outgoing", "start", "end"))
        )
        link = d["next"]["original"]
        require(
            d["fees"]["again"] == 32
            and all(r["action"] == "wait" and r["end"] == 92 for r in d["next"]["reduced"]),
            "wrong bill",
        )
        for r in link:
            require(
                r["incoming"] == check["outgoing"]
                and r["paid"] == 33
                and r["start"] == 124
                and r["end"] == 91
                and r["assessment"]["strict"],
                "unsupported downstream test",
            )
        actual.append(dict(half=bits, quality=u["quality"], reply=d["outcome"], future=link))
    require(
        cues[0] == cues[1] and actual[0]["future"] == actual[1]["future"], "different public inputs"
    )
    require(
        actual[0]["quality"] > 0 > actual[1]["quality"]
        and [x["half"]["bits"] for x in actual] == [[True, False], [False, True]]
        and [x["reply"] for x in actual] == ["keep", "unresolved"],
        "wrong split",
    )
    return actual


def question(cash=124, view="short", goal="select", allow=True):
    """The signals are restricted. No raw sample or future grade is public.
    The experiment of swapping halves permutes the message, not the paid deck.
    The stated prices apply even if the answer is a refusal to release.
    """
    require(
        type(cash) is int
        and cash >= 64
        and view in ("short", "first", "last", "uncertain")
        and goal in ("select", "shelter"),
        "invalid intervention",
    )
    real = receipt()
    now = []
    later = []

    def successors(balance):
        # A deliberately strong alternative: even unreviewed flipping is permitted.
        # Two signs can be guessed, but the first choice must be shared.
        start = []
        for trial in real[0]["future"]:
            q = trial["assessment"]["quality"]
            yes = [op for op in ("keep", "flip") if balance >= 65 and q[op] > 0.2025]
            j = len(later)
            start.append(j)
            row = dict(word=str(balance), step={}, accept={"correct": yes})
            later.append(row)
            if balance >= 64 + trial["paid"]:
                row["step"]["review"] = [[j + 1, trial["action"], True]]
                later.append(
                    dict(
                        word=str(balance - trial["paid"]),
                        step={},
                        accept={"correct": [trial["action"]]},
                    )
                )
        return start

    destinations = {cash: successors(cash)}
    if cash >= 96:
        destinations[cash - 32] = successors(cash - 32)

    def node(scene, balance):
        good = scene["quality"] > 0
        yes = ["use"] if good else ["hold"]
        if goal == "shelter" and good:
            yes.append("hold")
        now.append(dict(accept=yes, step={}, give={a: destinations[balance] for a in yes}))
        return len(now) - 1

    start = []
    for scene in real:
        i = node(scene, cash)
        start.append(i)
        if allow and cash >= 96:
            now[i]["step"]["buy"] = [[node(scene, cash - 32), scene["reply"], True]]
        if view != "short":
            bits = scene["half"]["bits"]
            offered = bits if view == "uncertain" else [bits[int(view == "last")]]
            now[i]["step"]["read"] = [[node(scene, cash), str(b), True] for b in offered]
    return dict(
        now=dict(rows=now, probes=["read", "buy"], replies=["hold", "use"], start=start, limit=1),
        later=dict(
            rows=later, probes=["review"], replies=["keep", "flip"], questions=["correct"], limit=1
        ),
    )


def minimum(view, goal="select", allow=True):
    for n in range(64, 130):
        if Inquiry(question(n, view, goal, allow)).solve()["possible"]:
            return n
    return None


if __name__ == "__main__":
    for view in ("short", "first", "last", "uncertain"):
        print(view, minimum(view), minimum(view, "shelter"), minimum(view, allow=False))
