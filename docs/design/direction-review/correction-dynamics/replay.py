"""Exact finite policy search on the information sets fixed in PLAN.zh.md."""
from collections import Counter, defaultdict
from itertools import product
import argparse
import json

from ledger import FOUR, WORK, MODES, WHO, cases, check

VIEWS = ("fixed", "proposal", "dissent", "opinion", "cash")
CAPS = {"G": 1, "all": 3}


def target(case, cap):
    return min(cap, max(v for route in case.routes.values() for v in route.levels.values()))


def before(view, route):
    if view == "fixed":
        return "*"
    if view == "cash":
        return f"{route.cash[0]},{route.cash[1]}/{route.proposal}"
    return route.proposal


def after(view, route, who):
    if who == "none" or view in ("fixed", "proposal"):
        return "*"
    opinion = route.readings[who]
    if view == "dissent":
        return "same" if opinion == route.proposal else "different"
    return opinion


def apply(tree, case, view):
    route = case.routes[tree["work"]]
    who, modes = tree["buy"][before(view, route)]
    return route.levels[who, modes[after(view, route, who)]]


def group(pairs, key):
    cells = defaultdict(list)
    for r, q in pairs:
        cells[key(r)].append((r, q))
    return cells


def policies(rows, view):
    """Enumerate every menu at a single purchase node, with distinct
    post-purchase choices only where the paid observable distinguishes them."""
    for who in WHO:
        if not all(who in r.readings for r, _ in rows):
            continue
        labels = sorted({after(view, r, who) for r, _ in rows})
        for choices in product(("",) if who == "none" else MODES, repeat=len(labels)):
            yield who, dict(zip(labels, choices, strict=True))


def solve(cell, view):
    def loss(rule):
        who, modes = rule
        return sum(r.levels[who, modes[after(view, r, who)]] < q for r, q in cell)

    rule = min(policies(cell, view), key=loss)
    # Independently bound *every* rule by charging its unavoidable misses
    # on each cell remaining after payment, separately for each possible payer.
    lower = min(
        sum(min(sum(r.levels[w, m] < q for r, q in block)
                for m in (("",) if w == "none" else MODES))
            for block in group(cell, lambda r: after(view, r, w)).values())
        for w in WHO if all(w in r.readings for r, _ in cell))
    check(lower == loss(rule), "not optimal on a purchase cell")
    return lower, rule


def report(records, cap):
    check(len({r.seed for r in records}) == 1, "do not pool origins")
    needs = {r.key(): target(r, cap) for r in records}
    check(len(records) == len(needs), "duplicated future")
    impossible = {w: [r.key() for r in records
                      if max(r.routes[w].levels.values()) < needs[r.key()]] for w in WORK}
    check(not set(impossible["held"]) & set(impossible["advance"]), "target outside menu")
    floor = min(map(len, impossible.values()))
    trees, last = {}, len(records)
    for view in VIEWS:
        candidates = []
        for work in WORK:
            by_read = group(((r.routes[work], needs[r.key()]) for r in records),
                            lambda route: before(view, route))
            solved = {h: solve(cell, view) for h, cell in by_read.items()}
            tree = dict(work=work, buy={h: p for h, (_, p) in solved.items()})
            misses = [r.key() for r in records if apply(tree, r, view) < needs[r.key()]]
            check(len(misses) == sum(cost for cost, _ in solved.values()), "branch mismatch")
            candidates.append(dict(tree=tree, misses=misses))
        best = min(candidates, key=lambda row: len(row["misses"]))
        check(floor <= len(best["misses"]) <= last, "incorrect order of bounds")
        last = len(best["misses"])
        trees[view] = best
    return dict(seed=records[0].seed, targets=needs, impossible=impossible,
                floor=floor, best=trees)


def combined(reports):
    levels = Counter(n for r in reports for n in r["targets"].values())
    misses = {view: sum(len(r["best"][view]["misses"]) for r in reports) for view in VIEWS}
    return dict(targets=[levels[n] for n in range(4)], misses=misses,
                floor=sum(r["floor"] for r in reports),
                closed={w: sum(len(r["impossible"][w]) for r in reports) for w in WORK})


def evaluate(records):
    for name, select in (("first", lambda r: r.rep == 0), ("four", lambda r: r.seed in FOUR)):
        grouped = defaultdict(list)
        for r in records:
            if select(r):
                grouped[r.seed].append(r)
        check(len(grouped) == (128 if name == "first" else 4)
              and {len(group) for group in grouped.values()} == ({2} if name == "first" else {64}),
              "wrong scope")
        for goal, cap in CAPS.items():
            reports = [report(group, cap) for group in grouped.values()]
            yield name, goal, combined(reports), reports


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--detail", type=int, nargs="?", const=0, metavar="SEED",
                     help="print all trees and misses, optionally for one origin")
    args = cli.parse_args()
    for name, goal, summary, reports in evaluate(list(cases())):
        print(json.dumps([name, goal, summary]))
        if args.detail is not None:
            for row in reports:
                if args.detail in (0, row["seed"]):
                    print(json.dumps([name, goal, row]))
