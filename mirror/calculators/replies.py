"""Recover the shared choices when only the whole proposal gets a yes or no.

Assume one fixed, truthful recipient with row permissions and equal actions
at equal readings. Only the source table and replies are available here.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable
from itertools import combinations
from math import prod
from pathlib import Path

from mirror.calculators import response
from mirror.calculators.choice_examples import Cells, Policy, _cover
from mirror.calculators.reading import Object, _fields, _load_json


def _source(before: Object, base: Policy) -> Cells:
    response._validate_table(before, "before")
    old = response._solve(before)
    if old["unresolved"] or any(None in r["ok"].values() for r in before["rows"]):
        raise ValueError("请先补齐原表的可见读数和动作许可。")
    _fields(base, {r["id"] for r in before["rows"]}, "base")
    cells = {tuple(c["rows"]): tuple(c["lower"]) for c in old["cells"]}
    for rows, menu in cells.items():
        if base[rows[0]] not in menu or any(base[r] != base[rows[0]] for r in rows):
            raise ValueError("退路本身必须是原表可行的完整选法。")
    return cells


def inquire(before: Object, base: Policy, ask: Callable[[Policy], bool | None]) -> Object:
    """Start with a confirmed fallback. None suspends at the unanswered question."""
    return _inquire(_source(before, base), base, ask)


def _alternatives(cells: Cells, found: Cells, base: Policy, rows: tuple[str, ...],
                  allowed: list[str], action: str) -> Object:
    """Two possible recipients, not estimates of the recipient's actual readings."""
    fixed = {r for group in found for r in group} | set(rows)
    rest = {g: (base[g[0]],) for g in cells if g[0] not in fixed}

    def table(menu: list[str]) -> list[Object]:
        groups = found | rest | {rows: tuple(menu)}
        return [{"rows": list(g), "allowed": list(m)} for g, m in groups.items()]

    return {"ifNo": table(allowed), "ifYes": table([*allowed, action])}


def _challenge(cells: Cells, base: Policy) -> Policy | None:
    """Combine two independently accepted changes to check the independence premise."""
    changes = [dict.fromkeys(g, next(a for a in menu if a != base[g[0]]))
               for g, menu in cells.items() if len(menu) > 1]
    if len(changes) > 1:
        return base | changes[0] | changes[1]
    return None


def _inquire(cells: Cells, base: Policy, ask: Callable[[Policy], bool | None]) -> Object:
    # Each question changes the same old action to the same new action
    # on a nonempty subset of old reading groups. Count without listing.
    pools = defaultdict(list)
    for group, menu in cells.items():
        a = base[group[0]]
        for c in menu:
            if a != c:
                pools[a, c].append(group)
    worst = sum((1 << len(pool)) - 1 for pool in pools.values())
    remaining = set(cells)
    found: Cells = {}
    asked = 0
    for size in range(1, max(map(len, pools.values()), default=0) + 1):
        for (a, c), pool in sorted(pools.items()):
            for part in combinations((g for g in pool if g in remaining), size):
                if not remaining.issuperset(part):
                    continue
                options = sorted(set.intersection(*(set(cells[g]) for g in part)) - {a})
                if c != options[0]:
                    continue  # Ask once per subset, testing all common actions together.
                rows = tuple(r for group in part for r in group)
                allowed = [a]
                for action in options:
                    proposal = base | dict.fromkeys(rows, action)
                    answer = ask(proposal.copy())
                    if answer is None:
                        alternatives = _alternatives(cells, found, base, rows, allowed, action)
                        return {"kind": "pending", "next": proposal,
                                "alternatives": alternatives,
                                "guaranteed": prod(len(g["allowed"]) for g in alternatives["ifNo"]),
                                "asked": asked, "worstExtra": worst}
                    if type(answer) is not bool:
                        raise ValueError("每次只能回答能、不能，无法确定时暂停。")
                    asked += 1
                    if answer:
                        allowed.append(action)
                if len(allowed) > 1:
                    # A movable union of two or more joint classes would
                    # already have yielded a smaller accepted switch.
                    found[rows] = tuple(sorted(allowed))
                    remaining.difference_update(part)
    for group in cells:
        if group in remaining:
            found[group] = (base[group[0]],)
    return {**_cover(found), "asked": asked, "worstExtra": worst,
            "direct": 1 + sum(len(m) - 1 for m in found.values()),
            "crossCheck": _challenge(found, base)}


def evaluate(packet: Object) -> Object:
    """Replay exact question/answer pairs. Always confirm the fallback first."""
    _fields(packet, {"schema", "before", "base", "replies"}, "packet")
    if packet["schema"] != "dao-replies-v1" or not isinstance(packet["replies"], list):
        raise ValueError("expected dao-replies-v1 and an array of replies")
    base = packet["base"]
    cells = _source(packet["before"], base)
    records = packet["replies"]
    index = 0

    def ask(policy: Policy) -> bool | None:
        nonlocal index
        if index == len(records):
            return None
        item = records[index]
        index += 1
        _fields(item, {"policy", "accepted"}, "reply")
        if item["policy"] != policy or type(item["accepted"]) is not bool:
            raise ValueError("请逐次核对原提问与布尔答复，不能错接或用空白代替拒绝。")
        return item["accepted"]

    first = ask(base)
    if first is None:
        return {"kind": "confirm", "next": base}
    if first:
        result = _inquire(cells, base, ask)
        if (probe := result.get("crossCheck")) and index < len(records):
            # Optional, outside the worst-case count for the stated model.
            if ask(probe):
                result["crossCheckPassed"] = True
                result["direct"] += 1
            else:
                result = {"kind": "contradicted", "rejected": probe,
                          "confirmed": [r["policy"] for r in records[:index] if r["accepted"]]}
    else:
        result = {"kind": "no_base"}
    if index != len(records):
        raise ValueError("已有多余答复，请核对原提问。")
    return result


def load_bundle(path: str | Path) -> Object:
    return _load_json(path, "replies")


def format_report(packet: Object, result: Object) -> str:
    table = packet["before"]
    lines = [f"{table['question']!r}  {table['observer']!r}  {table['scope']!r}",
             "只适用于固定、如实答复，逐行许可、同读数同选且各组能独立安排的情形。",
             "回放只匹配逐行提问。未核实答复人、语义和时效，换情境应另起记录。"]
    if result["kind"] == "contradicted":
        lines.append("两项分别获准，合起来被拒。请重查独立性、答复和条件有无变化。"
                     "撤回按组组合推出的结论。用 --json 核对曾获准的原件和被拒的合试。")
    elif result["kind"] == "no_base":
        lines.append("退路未获准。请另找共同退路，不能据此断定没有共同选法。")
    elif result["kind"] == "confirm":
        lines.append("先确认这份退路能否执行。")
    else:
        lines.append(f"已答 {result['asked']} 问，允许任意重分组和改许可时，最坏共需 {result['worstExtra']} 问。"
                     "两数均不计退路和额外合试。")
    if "next" in result:
        actions = response._names(table["actions"])
        if "alternatives" in result:
            lines.append(f"此时已有 {result['guaranteed']} 种选法在所有相容表上都可行。")
            block = result["alternatives"]["ifYes"][-1]
            lines.append(f"仍有两张表符合此前答复。它们只差这一组 {len(block['rows'])} 处"
                         f"能否一起改选{actions[block['allowed'][-1]]}。用 --json 核对两张表。")
        lines.append("接手人能否按自己的读数做到以下整份选法？尚未收到答复时停在这里。")
        for row in table["rows"]:
            lines.append(f"  {row['label']!r}（{row['id']}）→ {actions[result['next'][row['id']]]}")
    elif result["kind"] == "ready":
        lines.append(f"按上述条件共有 {result['total']} 种完整选法，其中 {result['direct']} 种直接获准。"
                     f"可用 {result['count']} 份示范覆盖全部选法。")
        if result.get("crossCheckPassed"):
            lines.append("额外合试的一份也获准。一次通过仍不足以断定各组可独立安排。")
        elif result["crossCheck"]:
            lines.append("另可用 --json 中的 crossCheck 将两项改动合试，单独核对独立性。")
        lines.append("用 --json 取出示范。按读数执行还要由接手人另拟规则。")
    return "\n".join(lines)
