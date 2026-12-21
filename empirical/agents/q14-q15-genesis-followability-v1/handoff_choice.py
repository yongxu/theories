"""Post hoc experiment B. No changes to the frozen runner, report or scoring.

Keep each generation's four actions in one order of trial. Advance only after
a low yield and a permitted revision. New orders at handoff are an additional
right. The optional reading is taken before its cost is paid.
"""

from dataclasses import dataclass
from itertools import combinations, permutations, product
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from mirror.response import evaluate

if __package__:
    from . import run_q14_q15_suite as frozen
else:
    import run_q14_q15_suite as frozen

ORDERS = tuple(map("".join, permutations("ABC")))
FLOOR = 8


@dataclass(frozen=True)
class World:
    modes: str  # one mode per four steps
    shock: int = 0
    can_revise: bool = True


WORLDS = {
    "r1": World("AAAA"),
    "r2": World("ABCC"),
    "r3a": World("ABCC", shock=10),
    "r3b": World("ABBB", shock=20, can_revise=False),
}


@dataclass(frozen=True)
class Receipt:
    reserve: int
    revised: bool
    premise: str  # written only at a permitted revision, as in v1


def play(world, orders, *, ask_at=None, fee=0):
    """Only the environment sees the hidden mode. Orders are fixed before play.

    With orders=None, retain the previous action and rotate ABC on low yield.
    Otherwise start each generation with the specified order. Return the whole
    trace (including post-breach steps, as in v1) and pre-payment receipts.
    """
    trace, receipts = [20], []
    order, revised, premise = "ABC", False, "A"
    for g, mode in enumerate(world.modes):
        if g:
            receipts.append(Receipt(trace[-1], revised, premise))
            if orders is not None:
                order = orders[g - 1]
            if g == ask_at:
                trace.append(max(0, trace[-1] - fee))
        for i in range(4):
            gross = 10 if order[0] == mode else 2
            shift = g > 0 and i == 0 and mode != world.modes[g - 1]
            balance = max(0, trace[-1] + gross - 8 - (world.shock if shift else 0))
            if gross < 10 and world.can_revise:
                balance = max(0, balance - 2)
                order = order[1:] + order[0]
                revised, premise = True, order[0]
            trace.append(balance)
    return trace, receipts


def check_rotation():
    check = frozen.check_all()
    if check["status"] != "PASS":
        raise ValueError(check["reason"])
    runs = frozen.run_exp_b_q15()
    stress = runs["R3_ExcessShock_And_TightDeadline"]
    cases = (
        runs["R1_Stationary_NoHandoff"]["results"],
        runs["R2_Handoff_Plus_RegimeShift"]["results"],
        stress["R3a_excess_shock"], stress["R3b_tight_deadline"],
    )
    for (name, world), case in zip(WORLDS.items(), cases, strict=True):
        trace, _ = play(world, None)
        if trace != case["FollowableHarmony"]["reserve_trace"]:
            raise ValueError(f"{name}: public rotation differs from original trace")


def alternatives(at, fee, fixed):
    """Check whole continuations. Row identities never enter the decision."""
    result = {}
    for name, world in WORLDS.items():
        ok, prefixes = {}, set()
        for choice in ORDERS:
            orders = list(fixed)
            orders.insert(at - 1, choice)
            trace, receipts = play(world, orders, ask_at=at, fee=fee)
            ok[choice] = min(trace) >= FLOOR
            prefixes.add(receipts[at - 1])
        receipt, = prefixes  # The decision must not change its own input.
        result[name] = (receipt, ok)
    return result


def minimum_replies(at, fee):
    """Lower bound even if the sender knew the world. No availability claim here."""
    best = None
    for fixed in product(ORDERS, repeat=2):
        rows = alternatives(at, fee, fixed)
        wins = [{k for k in ORDERS if ok[k]} for _, ok in rows.values()]
        if not all(wins):
            continue
        for n in range(1, best or len(wins) + 1):
            if any(all(row.intersection(opts) for row in wins)
                   for opts in combinations(ORDERS, n)):
                best = n
                break
    return best


def table(fee, *, at=2):
    """Fix the outside orders. Derive comparisons from pre-decision records."""
    if at not in (2, 3):
        raise ValueError("table is for the second or third handoff")
    rows = alternatives(at, fee, ("BAC", "BCA"))
    cuts = sorted({r.reserve for r, _ in rows.values()})[1:]
    labels = {f"ge{k}": f"扣费前储备至少 {k}" for k in cuts}
    labels["revised"] = "此前发生过修订"
    labels.update({f"premise{a.lower()}": f"记录中的前提是 {a}" for a in "ABC"})
    data = []
    for name, (r, ok) in rows.items():
        values = {f"ge{k}": r.reserve >= k for k in cuts}
        values["revised"] = r.revised
        values.update({f"premise{a.lower()}": r.premise == a for a in "ABC"})
        data.append({"id": name, "label": name.upper(), "values": values,
                     "ok": {k.lower(): v for k, v in ok.items()}})
    return {
        "question": f"第{at}次交接时选哪种试行顺序，储备才始终不低于 8？",
        "observer": f"第{at}位接手者",
        "scope": f"Q15 四条赛程。整次答复扣 {fee}。另两次依次固定 BAC 和 BCA，失配且可修才换。",
        "actions": [{"id": k.lower(), "label": k} for k in ORDERS],
        "columns": [{"id": k, "label": v} for k, v in labels.items()],
        "visible": [], "rows": data,
    }


def compare(snapshot, before, current):
    return {"schema": "dao-response-v1", "before": dict(snapshot, visible=list(before)),
            "current": dict(snapshot, visible=list(current))}


def questions(snapshot):
    """All inclusion-minimal sufficient sets for this menu, using Mirror's solver."""
    keys = [col["id"] for col in snapshot["columns"]]
    answers = {}
    for n in range(len(keys) + 1):
        for use in combinations(keys, n):
            if any(set(prev) <= set(use) for prev in answers):
                continue
            result = evaluate(compare(snapshot, (), use))["current"]
            if result["kind"] == "rule":
                answers[use] = {tuple(c["seen"]): c["lower"][0].upper()
                                for c in result["cells"]}
    return answers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true", help="emit the cost-one Mirror handoff")
    args = parser.parse_args()
    check_rotation()
    if args.table:
        bundle = compare(table(1), ["ge26"], ["ge26", "revised"])
        print(json.dumps(bundle, ensure_ascii=False, indent=2))
        return
    print("Fixed rotation matches all four original reserve traces.")
    for cost in (0, 1, 6, 7, 8, 9):
        print("fee", cost, "minimum replies with unrestricted sender at t=4,8,12",
              [minimum_replies(at, cost) for at in (1, 2, 3)])
        if cost in (0, 1):
            print("t=8 observed rules", questions(table(cost)))
            print("t=12 observed rules", questions(table(cost, at=3)))


if __name__ == "__main__":
    main()
