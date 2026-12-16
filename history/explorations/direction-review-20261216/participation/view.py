"""Build the offline exhibit solely from pinned original receipts. No network."""

import json
import sys

from evidence import checked
from paid import HERE, canonical, require
from frontier import run as prices
from heir import run as handoff

PAGE = HERE / "index.html"
OPEN = '<script type="application/json" id="data">'
CLOSE = "</script>"


def crossing_exhibit():
    from crossing import minimum, receipt
    from report import records

    rows = records("halves")["summary"]["results"]
    return dict(
        cases=[{k: v for k, v in row.items() if k != "future"} for row in receipt()],
        price={
            goal: {mode: minimum(mode, goal) for mode in ("short", "first", "last", "uncertain")}
            for goal in ("select", "shelter")
        },
        results={
            name: [row[k] for k in ("good", "bad", "cost", "loss")] for name, row in rows.items()
        },
    )


def contest_exhibit():
    """Compress by decision change and verify every available balance."""
    from itertools import product
    from contest import assemble, run

    result = {}
    for name in ("prior", "fresh"):
        panel = assemble(prior=name == "prior")
        for order, trust, clue in product(("compare", "safety"), (0, 1), (0, 1)):
            terms = dict(order=order, trust=trust, clue=clue)
            maximum = run(panel, panel[0].size, **terms)
            caps = [s["cost"] for s in maximum["steps"]]
            changes = []
            for budget in range(153):
                paid = run(panel, budget, **terms)
                state = []
                left = budget
                for cap, s in zip(caps, paid["steps"], strict=True):
                    require(s["cost"] == min(cap, left), "budget projection failed")
                    left -= s["cost"]
                    state.append([s["outcome"], s.get("source", {}).get("seed")])
                if not changes or changes[-1][1] != state:
                    changes.append([budget, state])
            result[f"{name}.{order}.{trust}.{clue}"] = dict(
                caps=caps,
                changes=changes,
                disputed=maximum["disputed"],
                registered=maximum["registered"],
            )
    return result


def projected():
    arrival = json.loads(checked("arrival"))
    selected = {}
    for t in arrival["trials"]:
        for s in t["scenes"]:
            c = s.get("continued", {})
            if not c.get("new") or t["seed"] not in (281, 282, 295):
                continue
            f = c["founding"]
            signals = {
                z["intent"]: z["actions"]
                for z in s["signals"]
                if z["code"] == 0 and z["intent"] != "silentNo"
            }
            selected.setdefault(
                str(t["seed"]),
                dict(
                    roles=s["roles"],
                    signals=signals,
                    loss=s["loss"],
                    old=s["plan"],
                    new=s["fixed"],
                    D=f["D"]["action"],
                    quality=f["D"]["Q"],
                    d=f["D"]["end"],
                    e=f["E"]["end"],
                    left=f["extra"]["end"],
                    strict=c["both"],
                    endings={
                        k: [r["action"], r["end"], r["assessment"]["changed"]]
                        for k, r in c["renewed"].items()
                    },
                ),
            )
    cards = {}
    for t in json.loads(checked("after"))["trials"]:
        if t["kind"] == "A" and t["seed"] in (240, 243):
            cards[str(t["seed"])] = dict(
                before=t["previous"],
                cash=t["start"],
                futures=[
                    dict(
                        world=c["world"],
                        decision=c["attempt"]["action"],
                        uses={
                            k: [r["used"], r["quality"], r["cost"], r["end"]]
                            for k, r in c["uses"].items()
                        },
                    )
                    for c in t["children"]
                ],
            )
    gate = json.loads(checked("appeal"))["summary"]
    trials = handoff()
    budgets = {}
    for name, rows in trials["sweep"].items():
        budgets[name] = [
            [
                r["firstPaid"],
                r["recheck"],
                len(r["trial"]["findings"]),
                r["balance"],
                r["first"] == "withdraw reason",
                r["decision"] == "reopen comparison",
            ]
            for r in rows[:65]
        ]
    ticket = json.loads(checked("pursuit"))
    fresh = next(t for t in ticket["trials"] if t["seed"] == 206)
    return dict(
        arrival=selected,
        crossing=crossing_exhibit(),
        audit=contest_exhibit(),
        cards=cards,
        gate=budgets,
        threshold=trials["threshold"],
        ranks={
            k: [v["net"], v["wrong"], v["margin"]["win"], v["margin"]["loss"]]
            for k, v in gate["comparisons"].items()
        },
        prices=prices()["score"],
        receipts={
            key: [r["action"], r["assessment"]["quality"]]
            for key, r in zip("CBAD", fresh["records"], strict=True)
        },
    )


def build():
    text = PAGE.read_text(encoding="utf8")
    front, rest = text.split(OPEN)
    _, tail = rest.split(CLOSE, 1)
    data = canonical(projected()).decode().replace("<", r"\u003c")
    return front + OPEN + data + CLOSE + tail


if __name__ == "__main__":
    page = build()
    if sys.argv[1:] == ["--write"]:
        PAGE.write_text(page, encoding="utf8")
    else:
        require(page == PAGE.read_text(encoding="utf8"), "page does not match the observations")
