"""Exact finite policy search on the information sets fixed in PLAN.zh.md."""
from collections import Counter, defaultdict
from itertools import product
import argparse
import json

from ledger import DUE, TEST, FOUR, WORK, MODES, WHO, cases, check

VIEWS = ("fixed", "proposal", "dissent", "opinion", "cash")
ADDED = ("restore", "tight", "worked", "combined")
RULES = WHO + ("reserve",)
CAPS = {"G": 1, "all": 3}


def target(case, cap):
    return min(cap, max(v for route in case.routes.values()
                        for (w, _), v in route.levels.items() if w != "reserve"))


def simple(view, route):
    slack = [x-d for x, d in zip(route.cash, route.origin, strict=True)]
    restores = "".join(str(int(w in route.readings and all(
        s >= DUE + (TEST if w == owner else 0) for s, owner in zip(slack, WHO[1:], strict=True)
    ))) for w in WHO)
    tight = "equal" if slack[0] == slack[1] else ("left" if slack[0] < slack[1] else "right")
    worked = str(int(route.worked))
    return dict(restore=restores, tight=tight, worked=worked,
                combined=f"{restores}/{tight}/{worked}")[view]


def before(view, route):
    if view == "fixed":
        return "*"
    if view in ADDED:
        return f"{simple(view, route)}/{route.proposal}"
    if view == "cash":
        return f"{route.cash[0]},{route.cash[1]}/{route.proposal}"
    return route.proposal


def after(view, route, who):
    if who in ("none", "reserve") or view in ("fixed", "proposal"):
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
    for who in RULES:
        if not all(who in r.readings for r, _ in rows):
            continue
        labels = sorted({after(view, r, who) for r, _ in rows})
        for choices in product(("",) if who in ("none", "reserve") else MODES, repeat=len(labels)):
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
                for m in (("",) if w in ("none", "reserve") else MODES))
            for block in group(cell, lambda r: after(view, r, w)).values())
        for w in RULES if all(w in r.readings for r, _ in cell))
    check(lower == loss(rule), "not optimal on a purchase cell")
    return lower, rule


def frontier(records, view):
    """Nondominated pairs of misses (G, all) for one tree per origin.
    At each union or sum, a dominated pair can never help a later choice."""
    def trim(points):
        kept = []
        for i, j in sorted(set(points)):
            if not kept or j < kept[-1][1]:
                kept.append((i, j))
        return kept

    def add(a, b):
        return trim((i+k, j+l) for i, j in a for k, l in b)

    def outcomes(cell):
        for who, modes in policies(cell, view):
            achieved = [r.levels[who, modes[after(view, r, who)]] for r, _ in cell]
            yield (sum(v == 0 < q for v, (_, q) in zip(achieved, cell, strict=True)),
                   sum(v < q for v, (_, q) in zip(achieved, cell, strict=True)))

    points = [(0, 0)]
    for seed in FOUR:
        options = []
        for w in WORK:
            cells = group(((r.routes[w], target(r, 3)) for r in records if r.seed == seed),
                          lambda r: before(view, r))
            current = [(0, 0)]
            for cell in cells.values():
                current = add(current, trim(outcomes(cell)))
            options.extend(current)
        points = add(points, trim(options))
    return points


def report(records, cap, extra=False):
    check(len({r.seed for r in records}) == 1, "do not pool origins")
    needs = {r.key(): target(r, cap) for r in records}
    check(len(records) == len(needs), "duplicated future")
    impossible = {w: [r.key() for r in records
                      if max(r.routes[w].levels.values()) < needs[r.key()]] for w in WORK}
    check(not set(impossible["held"]) & set(impossible["advance"]), "target outside menu")
    floor = min(map(len, impossible.values()))
    trees, last = {}, len(records)
    for view in VIEWS + (ADDED if extra else ()):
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
        if view in ADDED:
            last = len(trees["opinion"]["misses"])
        check(floor <= len(best["misses"]) <= last, "incorrect order of bounds")
        if view == "combined":
            check(all(len(best["misses"]) <= len(trees[v]["misses"]) for v in ADDED[:-1]),
                  "combining readings lost information")
        last = len(best["misses"])
        trees[view] = best
    return dict(seed=records[0].seed, targets=needs, impossible=impossible,
                floor=floor, best=trees)


def combined(reports):
    levels = Counter(n for r in reports for n in r["targets"].values())
    misses = {view: sum(len(r["best"][view]["misses"]) for r in reports) for view in reports[0]["best"]}
    return dict(targets=[levels[n] for n in range(4)], misses=misses,
                floor=sum(r["floor"] for r in reports),
                closed={w: sum(len(r["impossible"][w]) for r in reports) for w in WORK})


def evaluate(records, extra=False):
    for name, select in (("first", lambda r: r.rep == 0), ("four", lambda r: r.seed in FOUR)):
        grouped = defaultdict(list)
        for r in records:
            if select(r):
                grouped[r.seed].append(r)
        check(len(grouped) == (128 if name == "first" else 4)
              and {len(group) for group in grouped.values()} == ({2} if name == "first" else {64}),
              "wrong scope")
        for goal, cap in CAPS.items():
            reports = [report(group, cap, extra) for group in grouped.values()]
            yield name, goal, combined(reports), reports


def reserved(records):
    out = defaultdict(list)
    for case in records:
        for name, r in case.routes.items():
            if r.reserve == "no":
                continue
            free, held = r.levels["none", ""], r.levels["reserve", ""]
            key = [case.seed, case.key(), name]
            out[r.reserve].append(key)
            if held != free:
                out["gained" if held > free else "lost"].append([*key, free, held])
    return dict(out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--detail", type=int, nargs="?", const=0, metavar="SEED",
                     help="print all trees and misses, optionally for one origin")
    cli.add_argument("--extra", action="store_true", help="also test FOLLOWUP.zh.md")
    cli.add_argument("--reserve", choices=("lower", "upper"), help="also allow RESERVE.zh.md")
    args = cli.parse_args()
    records = list(cases(args.reserve))
    if args.reserve:
        summary = reserved(records)
        print(json.dumps({k: v if args.detail is not None or k in ("gained", "lost") else len(v)
                          for k, v in summary.items()}))
    print(json.dumps(["four", "frontier", {v: frontier(records, v) for v in VIEWS}]))
    for name, goal, summary, reports in evaluate(records, args.extra):
        print(json.dumps([name, goal, summary]))
        if args.detail is not None:
            for row in reports:
                if args.detail in (0, row["seed"]):
                    print(json.dumps([name, goal, row]))
