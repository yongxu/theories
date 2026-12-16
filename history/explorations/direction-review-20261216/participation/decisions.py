"""Finite, bounded inquiry. JSON in, a public strategy OR checkable denial out.

Each nonempty case has a list of initial states with one and the same visible
message. Changes to the world, the budget and the right to reply are encoded
in successors. The ordinary strategy can use only an observation, never an id.
The denial is for the auditor. It names actual states and defeats every choice.
"""

import argparse
from collections import defaultdict
from functools import lru_cache
import json


def demand(condition, *context):
    if not condition:
        raise ValueError(context)


def read_unique(source):
    def distinct(pairs):
        d = dict(pairs)
        demand(len(d) == len(pairs), "duplicate field")
        return d

    return json.load(source, object_pairs_hook=distinct)


def schema(case):
    rows = case["rows"]
    probes, replies = case["probes"], case["replies"]

    def valid(i):
        return type(i) is int and 0 <= i < len(rows)

    demand(all(type(xs) is list for xs in (rows, probes, replies, case["start"])), "expected lists")
    demand(type(case["limit"]) is int and case["limit"] >= 0, "bad limit")
    demand(rows and case["start"] and all(map(valid, case["start"])), "no initial world")
    for names in (probes, replies):
        demand(len(set(names)) == len(names) and all(type(x) is str for x in names), "bad names")
    for row in rows:
        demand(type(row["accept"]) is list and type(row["step"]) is dict, "bad row")
        demand(
            set(row["accept"]) <= set(replies) and set(row["step"]) <= set(probes),
            "undeclared operation",
        )
        for edges in row["step"].values():
            demand(type(edges) is list, "expected edges")
            by_target = {}
            for to, read, safe in edges:
                demand(valid(to) and type(read) is str and type(safe) is bool, "bad transition")
                demand(
                    by_target.setdefault(to, (read, safe)) == (read, safe), "ambiguous transition"
                )
    return case


def solve(case):
    """Order of probes breaks ties only. Depth bounds the number of inquiries."""
    rows = schema(case)["rows"]

    @lru_cache(None)
    def search(belief, n):
        fails = {}
        for r in case["replies"]:
            witness = next((s for s in belief if r not in rows[s]["accept"]), None)
            if witness is None:
                return {"reply": r}
            fails[r] = witness
        deny = {"fails": fails, "blocks": {}}
        if not n:
            return deny
        for a in case["probes"]:
            buckets = defaultdict(set)
            reason = None
            for s in belief:
                edges = rows[s]["step"].get(a, [])
                if not edges:
                    reason = {"unavailable": s}
                    break
                for t, obs, ok in edges:
                    if not ok:
                        reason = {"unsafe": [s, t]}
                        break
                    buckets[obs].add(t)
                if reason is not None:
                    break
            if reason is None:
                branches = {}
                for obs, states in buckets.items():
                    sub = search(tuple(sorted(states)), n - 1)
                    if "fails" in sub:
                        reason = {"reading": obs, "then": sub}
                        break
                    branches[obs] = sub
                if reason is None:
                    return {"ask": a, "then": branches}
            deny["blocks"][a] = reason
        return deny

    return search(tuple(sorted(set(case["start"]))), case["limit"])


def audit(case, cert):
    """Check a submitted certificate without asking the searcher to find one.

    A positive tree has to execute from each world, over every transition,
    with exactly the attainable observations. A negative tree needs just
    one attainable bad reading per admissible probe. Unreachable leaves,
    vacuous denials and missing alternatives are rejected.
    """
    rows = schema(case)["rows"]

    def visit(states, n, node, positive):
        demand(states and type(node) is dict, "empty proof")
        if positive:
            if set(node) == {"reply"}:
                demand(all(node["reply"] in rows[i]["accept"] for i in states), "wrong reply")
                return
            demand(
                n and set(node) == {"ask", "then"} and node["ask"] in case["probes"], "bad probe"
            )
            children = defaultdict(list)
            for i in states:
                edges = rows[i]["step"].get(node["ask"])
                demand(edges, "disabled probe")
                for j, y, ok in edges:
                    demand(ok, "unsafe probe")
                    children[y].append(j)
            demand(set(node["then"]) == set(children), "missing or fabricated observation")
            for y, targets in children.items():
                visit(set(targets), n - 1, node["then"][y], True)
            return
        demand(
            set(node) == {"fails", "blocks"}
            and set(node["fails"]) == set(case["replies"])
            and set(node["blocks"]) == set(case["probes"] if n else []),
            "incomplete denial",
        )
        for r, i in node["fails"].items():
            demand(type(i) is int and i in states and r not in rows[i]["accept"], "false objection")
        for a, why in node["blocks"].items():
            outcomes = {i: rows[i]["step"].get(a, []) for i in states}
            if set(why) == {"unavailable"}:
                i = why["unavailable"]
                demand(type(i) is int and i in states and not outcomes[i], "actually enabled")
            elif set(why) == {"unsafe"}:
                i, j = why["unsafe"]
                demand(
                    type(i) is int
                    and type(j) is int
                    and i in states
                    and any(j == t and not ok for t, _, ok in outcomes[i]),
                    "no such danger",
                )
            else:
                demand(set(why) == {"reading", "then"}, "bad objection")
                targets = {
                    j for edges in outcomes.values() for j, y, _ in edges if y == why["reading"]
                }
                visit(targets, n - 1, why["then"], False)

    yes = "fails" not in cert
    visit(set(case["start"]), case["limit"], cert, yes)
    return yes


def result(case):
    cert = solve(case)
    return dict(possible=audit(case, cert), certificate=cert)


def check_submission(case, submission):
    """Audit both the tree and its declared conclusion, if one was printed."""
    demand(
        type(submission) is dict
        and set(submission) in ({"certificate"}, {"certificate", "possible"}),
        "unexpected submission",
    )
    answer = audit(case, submission["certificate"])
    demand(submission.get("possible", answer) is answer, "conclusion disagrees with certificate")
    return dict(possible=answer)


def minimal(case):
    """One inclusion-minimal failing family, not necessarily of minimum size."""
    states = list(dict.fromkeys(case["start"]))
    if result(case)["possible"]:
        return None
    for s in states.copy():
        drop = [i for i in states if i != s]
        if drop and not result(dict(case, start=drop))["possible"]:
            states = drop
    return states


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--check", help="audit this certificate instead of searching")
    args = parser.parse_args()
    with open(args.file) as data:
        task = read_unique(data)
    if args.check:
        with open(args.check) as data:
            supplied = read_unique(data)
        answer = check_submission(task, supplied)
    else:
        answer = result(task)
    print(json.dumps(answer, ensure_ascii=False, indent=2))
