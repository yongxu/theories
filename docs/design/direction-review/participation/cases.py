"""Export concrete problems in a reusable JSON format, or as a Lean replay batch."""

import argparse
import json

from decisions import demand, result, schema
import frontier
import notice


def visitor(n):
    # Site i has disappeared. A visitor has to choose a single surviving site.
    return dict(
        rows=[dict(accept=[str(k) for k in range(n) if k != i], step={}) for i in range(n)],
        start=list(range(n)),
        limit=0,
        replies=list(map(str, range(n))),
        probes=[],
    )


def emitted():
    for name, kw in notice.SCENARIOS.items():
        yield "appointment." + name, notice.menu(**kw)[0]
    yield "visitor.all", visitor(3)
    for i in range(3):
        yield f"visitor.without{i}", dict(visitor(3), start=[s for s in range(3) if s != i])
    old, new = frontier.actual_tables()
    for n in range(5):
        for goal in ("harm", "flip", "joint"):
            yield f"reader.unknown.{goal}.{n}", frontier.menu(new, list(range(24)), n, goal)
    yield "reader.noAuthority", frontier.menu(new, [0], 1, "harm", False)
    for (n, mode, name), solution in frontier.tables(new).items():
        if not solution or mode == "fixed":
            continue
        for i, group in enumerate(frontier.deliver(old, solution)):
            for goal in ("harm", "flip") if name == "either" else (name,):
                yield f"reader.{name}.{goal}.{n}.word{i}", frontier.menu(new, group, n, goal)


def encode(name, case):
    schema(case)
    symbols = {}
    actions, answers = case["probes"], case["replies"]
    demand(len(actions) <= 4 and len(answers) <= 4, "oversize", name)
    rows = []
    for state in case["rows"]:
        edges = [
            [
                [to, [symbols.setdefault(y, len(symbols)), safe]]
                for to, y, safe in state["step"].get(a, [])
            ]
            for a in actions
        ]
        rows.append(dict(yes=[r in state["accept"] for r in answers], edges=edges))
    # Inverse projection. A symbol map may replace names, never pool readings.
    labels = list(symbols)
    for row, source in zip(rows, case["rows"], strict=True):
        accept = [r for r, y in zip(answers, row["yes"], strict=True) if y]
        demand(set(accept) == set(source["accept"]), "changed accept", name)
        for a, x in zip(actions, row["edges"], strict=True):
            demand(
                [[t, labels[o], b] for t, (o, b) in x] == source["step"].get(a, []),
                "changed transition",
            )
    return dict(
        name=name,
        start=case["start"],
        rows=rows,
        depth=case["limit"],
        expected=result(case)["possible"],
    )


def batch():
    items = [encode(name, x) for name, x in emitted()]
    demand(len({x["name"] for x in items}) == len(items), "duplicate name")
    return items


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", nargs="?", help="list all names if omitted")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    if args.lean:
        print(json.dumps(batch(), separators=(",", ":")))
    elif args.name:
        task = next((x for k, x in emitted() if k == args.name), None)
        if task is None:
            parser.error("unknown case")
        print(json.dumps(task, ensure_ascii=False, indent=2))
    else:
        for k, x in emitted():
            print(k, "yes" if result(x)["possible"] else "no")
