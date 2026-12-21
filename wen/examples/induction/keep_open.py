"""What can one reader still establish if a question or stopping time comes late?

Finite deterministic tables. A row is a possible history, never an input to
the reader. Checks are repeatable, cost one lookup and do not change the
profile. This is a specialization of InquiryOpportunity, not an assumption
that all evidence in the world can be reread.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from itertools import combinations
import json
from math import prod
from pathlib import Path
import subprocess


@dataclass(frozen=True)
class Plan:
    check: int | None = None
    branches: tuple = ()

    def trace(self, readings, stop):
        node, log = self, []
        while node.check is not None and len(log) < stop:
            i = node.check
            reply = readings[i]
            log.append((i, reply))
            node = dict(node.branches)[reply]
        return tuple(log)


def groups(table, pool, check):
    by_reply = {}
    for i in pool:
        by_reply.setdefault(table[i][check], []).append(i)
    return {r: tuple(rows) for r, rows in by_reply.items()}


def challenge(table):
    """Shortest check for a missing *combination* of familiar replies.

    Use only the shortlist. A gap in its projection gives a prediction
    that could be wrong, not evidence that the missing tuple can occur.
    """
    if not table or any(len(t) != len(table[0]) for t in table):
        raise ValueError("expected a nonempty rectangular table")
    widths = [len(set(column)) for column in zip(*table)]
    variable = [i for i, n in enumerate(widths) if n > 1]
    for size in range(2, len(variable) + 1):
        for cols in combinations(variable, size):
            capacity = prod(widths[i] for i in cols)
            if len({tuple(t[i] for i in cols) for t in table}) < capacity:
                return cols
    return None


def contradicted(table, checks, read):
    """Check a prediction on one history. A surviving row proves no completeness."""
    actual = tuple(read(i) for i in checks)
    return all(tuple(t[i] for i in checks) != actual for t in table)


def earliest(table, answers):
    """Shortest certificate on each row. Each path ending at a certificate
    is a list of tests. Asking those same tests in advance works on that row.
    No row label is available when actually choosing the first check.
    """
    if not table or len(table) != len(answers) or any(len(t) != len(table[0]) for t in table):
        raise ValueError("expected a nonempty rectangular table and one truth per row")
    unresolved = set(range(len(table)))
    result = [None] * len(table)
    for k in range(len(table[0]) + 1):
        for cols in combinations(range(len(table[0])), k):
            replies = [tuple(t[c] for c in cols) for t in table]
            values = {}
            for r, y in zip(replies, answers):
                values.setdefault(r, set()).add(y)
            for i in tuple(unresolved):
                if len(values[replies[i]]) == 1:
                    result[i] = k
                    unresolved.remove(i)
        if not unresolved:
            break
    return tuple(result)


def deadlines(table, answers, budget=None):
    """Deadline for separating each pair. None as budget means any prefix.
    A pair with no deadline can stay indistinguishable.
    """
    costs = earliest(table, answers)
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("expected a nonnegative lookup budget")
    return _deadlines(costs, answers, budget)


def _deadlines(costs, answers, budget):
    due = {}
    for i, j in combinations(range(len(costs)), 2):
        if answers[i] == answers[j]:
            continue
        finite = [c for c in (costs[i], costs[j]) if c is not None]
        if finite and (budget is None or min(finite) <= budget):
            due[i, j] = min(finite) if budget is None else budget
    return due


def together(*requirements):
    """The question is only disclosed after the checks."""
    due = {}
    for req in requirements:
        for pair, time in req.items():
            due[pair] = min(time, due.get(pair, time))
    return due


def solve(table, due):
    """Return one joint plan or None. A check constant on a set only wastes
    time. After its reply, every completion must solve that entire branch.
    """
    @cache
    def go(pool, time):
        first = min((due[p] for p in combinations(pool, 2) if p in due), default=None)
        if first is None:
            return Plan()
        if first <= time:
            return None
        for col in range(len(table[0])):
            parts = groups(table, pool, col)
            if len(parts) == 1:
                continue
            branches = []
            for value, sub in parts.items():
                after = go(sub, time + 1)
                if after is None:
                    break
                branches.append((value, after))
            else:
                return Plan(col, tuple(branches))
        return None

    result = go(tuple(range(len(table))), 0)
    go.cache_clear()
    return result


def restart(table, answers):
    """Run separate plans for 1, 2, 4, ... lookups if available.

    Keep all observations, but start each plan from scratch. An unavailable
    milestone means this construction gives no guarantee, not impossibility.
    """
    costs = earliest(table, answers)
    maximum = max((c for c in costs if c is not None), default=0)
    result, b = [], 1
    while maximum:
        plan = solve(table, _deadlines(costs, answers, b))
        if plan is None:
            return None
        result.append((b, plan))
        if b >= maximum:
            break
        b *= 2
    return result


def read_cases():
    raw = subprocess.run(["node", "--no-maglev", str(Path(__file__).with_name("replay_pause.mjs"))],
                         text=True, check=True, capture_output=True, timeout=30)
    data = json.loads(raw.stdout)
    # Only identical *actual bytes* are merged. Do not treat the sequence
    # name, position in the array, or the fact to be checked as a reading.
    cases = {}
    for row in data["rows"]:
        cases.setdefault(data["packets"][row["packet"]], []).append(row)
    return list(cases.values())


def handoff(rows, checks):
    table = tuple(tuple(row["checks"][c] for c in checks) for row in rows)
    a, b = (tuple(row["facts"][f] for row in rows) for f in ("resumeA", "resumeB"))
    gap = tuple(x and not y for x, y in zip(a, b))
    return table, a, b, gap


def agreement():
    """Two votes x,y. Ask for both yes, x, or y. Do the votes agree?"""
    rows = ((0, 0, 0), (1, 1, 1), (0, 1, 0), (0, 0, 1))
    return rows, tuple(x == y for _, x, y in rows)


def receipt():
    """No collection, or one of two counters. Was every collection stamped?"""
    rows = ((1, 1, 0), (1, 0, 1), (0, 0, 0), (0, 1, 0), (0, 0, 1))
    return rows, tuple(bool(t) or not (x or y) for t, x, y in rows)


def describe(plan, names):
    if plan is None:
        return "不能全保"
    if plan.check is None:
        return "无须再查"
    follow = [f"{v} → {describe(t, names)}" for v, t in plan.branches if t.check is not None]
    return names[plan.check] + ("〔" + "，".join(follow) + "〕" if follow else "")


def main():
    for title, (table, labels), menu in [
        ("两人的票是否相同", agreement(), ("都赞成", "甲的票", "乙的票")),
        ("若有领取，是否已盖章", receipt(), ("章", "甲柜", "乙柜")),
    ]:
        print(title, "每行最少查几次", earliest(table, labels))
        for budget in (1, 2, 3, None):
            plan = solve(table, deadlines(table, labels, budget))
            print("  ", budget or "随时停", describe(plan, menu))
    print("相同 v6 末包内的可能经过。A、B 为两次保存，P 为暂缓，R 为解除。")
    for cases in read_cases():
        print(" / ".join(row["order"] for row in cases))
        if len(cases) == 3:
            table, *_ = handoff(cases, ("A", "B"))
            short = (table[0], table[2])
            cols = challenge(short)
            print("  只看首尾两种经过，选查", "、".join("AB"[i] for i in cols))
            for row, actual in zip(cases, table):
                print("   ", row["order"], "推翻清单" if contradicted(
                    short, cols, actual.__getitem__) else "未推翻")
        for checks in (("A", "B"), ("resumeCount",)):
            table, a, b, gap = handoff(cases, checks)
            reqs = [deadlines(table, q, 1) for q in (a, b)]
            names = {"A": "查 A 稿", "B": "查 B 稿", "resumeCount": "查解除时份数"}
            menu = tuple(names[k] for k in checks)
            print("  ", "、".join(menu), "中，解除时仅有 A 的真假各需", earliest(table, gap))
            for name, due in zip(("解除前已存过 A 吗", "解除前已存过 B 吗", "后来才选题"),
                                 [*reqs, together(*reqs)]):
                print("   ", name, "允许一次", describe(solve(table, due), menu))


if __name__ == "__main__":
    main()
