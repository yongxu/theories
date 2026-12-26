"""Choose one listed action per reading, keeping unknowns and counterexamples distinct."""

from __future__ import annotations

from pathlib import Path

from mirror.calculators.reading import Object, _boolean_map, _entries, _fields, _load_json, _table


def _validate_table(snapshot: Object, key: str) -> None:
    _table(snapshot, key, "ok", "actions")
    actions = _entries(snapshot["actions"], f"{key}.actions", 12, {"id", "label"})
    for index, row in enumerate(snapshot["rows"]):
        _boolean_map(row["ok"], actions, f"{key}.rows[{index}].ok")


def _validate(bundle: Object) -> None:
    _fields(bundle, {"schema", "before", "current"}, "bundle")
    if bundle["schema"] != "dao-response-v1":
        raise ValueError("expected schema dao-response-v1")
    for key in ("before", "current"):
        _validate_table(bundle[key], key)


def load_bundle(path: str | Path) -> Object:
    """Read and validate a dao-response-v1 handoff."""
    bundle = _load_json(path, "response")
    _validate(bundle)
    return bundle


def _cell(seen: tuple[bool, ...], rows: list[Object], actions: list[str]) -> Object:
    """Intersect acceptable sets with all unknowns first denied, then allowed."""
    lower, upper, rejects, missing = [], [], [], []
    for action in actions:
        counter = next((r["id"] for r in rows if r["ok"][action] is False), None)
        if counter is not None:
            rejects.append({"action": action, "row": counter})
            continue
        upper.append(action)
        gaps = [r["id"] for r in rows if r["ok"][action] is None]
        if gaps:
            missing.extend({"action": action, "row": key} for key in gaps)
        else:
            lower.append(action)
    return {
        "seen": list(seen), "rows": [r["id"] for r in rows],
        "lower": lower, "upper": upper, "rejects": rejects, "missing": missing,
    }


def _solve(snapshot: Object) -> Object:
    groups: dict[tuple[bool, ...], list[Object]] = {}
    unresolved, no_action = [], []
    for row in snapshot["rows"]:
        # A single row can disprove the menu even before its reading is known.
        if all(value is False for value in row["ok"].values()):
            no_action.append(row["id"])
        seen = tuple(row["values"][key] for key in snapshot["visible"])
        if None in seen:
            unresolved.append(row["id"])
        else:
            groups.setdefault(seen, []).append(row)
    actions = [a["id"] for a in snapshot["actions"]]
    cells = [_cell(seen, rows, actions) for seen, rows in groups.items()]
    if no_action or any(not cell["upper"] for cell in cells):
        kind = "blocked"
    elif unresolved or any(not cell["lower"] for cell in cells):
        kind = "pending"
    else:
        kind = "rule"
    return {"kind": kind, "unresolved": unresolved, "noAction": no_action, "cells": cells}


def _replay(before: Object, current: Object, cells: list[Object]) -> list[Object]:
    # Freeze one choice per old reading before considering the new rows.
    choices = {tuple(c["seen"]): c["lower"][0] for c in cells}
    visible = before["visible"]
    old = {c["id"]: c["label"] for c in before["columns"]}
    new = {c["id"]: c["label"] for c in current["columns"]}
    actions = {a["id"]: a["label"] for a in current["actions"]}
    changed = (
        any(before[k] != current[k] for k in ("question", "observer", "scope"))
        or any(k in new and old[k] != new[k] for k in visible)
        or any(actions.get(a["id"]) != a["label"] for a in before["actions"])
    )
    replay = []
    for row in current["rows"]:
        seen = tuple(row["values"].get(k) for k in visible)
        output = choices.get(seen)
        if changed:
            status = "changed"
        elif None in seen:
            status = "unknown"
        elif output is None:
            status = "unseen"
        elif row["ok"][output] is None:
            status = "unknown"
        else:
            status = "correct" if row["ok"][output] else "wrong"
        replay.append({"id": row["id"], "output": output, "status": status})
    return replay


def evaluate(bundle: Object) -> Object:
    """Solve both tables, replaying only a complete rule from the first one."""
    _validate(bundle)
    before, current = bundle["before"], bundle["current"]
    old = _solve(before)
    replay = _replay(before, current, old["cells"]) if old["kind"] == "rule" else []
    return {"before": old, "current": _solve(current), "replay": replay}


def _names(entries: list[Object]) -> dict[str, str]:
    return {x["id"]: f"{x['label']!r}（{x['id']}）" for x in entries}


def format_report(bundle: Object, result: Object) -> str:
    """Explain what rules out each choice and which blanks could still matter."""
    verdicts = {"rule": "能按读数选出动作", "pending": "整表仍待核对", "blocked": "仅凭这些读数无法保证选对"}
    lines = ["只核对所列情形和动作。未核实表外情形、时限和权限。"]
    for key, title in (("before", "原表"), ("current", "现表")):
        snapshot, audit = bundle[key], result[key]
        columns = _names(snapshot["columns"])
        visible = "、".join(columns[c] for c in snapshot["visible"]) or "无"
        actions, names = _names(snapshot["actions"]), _names(snapshot["rows"])
        rows = {row["id"]: row for row in snapshot["rows"]}
        lines.extend([
            f"\n{title} · {snapshot['question']!r}  {verdicts[audit['kind']]} [{audit['kind']}]",
            f"  观察者 {snapshot['observer']!r}  范围 {snapshot['scope']!r}",
            f"  可见列（按序）{visible}  动作（按序）{'、'.join(actions.values())}",
        ])
        for rid in audit["noAction"]:
            lines.append(f"  {names[rid]} 单行已排除全部动作，补读数也无解。")
        for rid in audit["unresolved"]:
            gaps = [columns[c] for c in snapshot["visible"] if rows[rid]["values"][c] is None]
            lines.append(f"  {names[rid]} 待补读数 {'、'.join(gaps)}")
        if audit["unresolved"] and audit["kind"] == "pending":
            lines.append("  有的行还没分组。即使每组暂时都有办法，补完也可能无解。")
        for cell in audit["cells"]:
            seen = "，".join("是" if x else "否" for x in cell["seen"]) or "不看读数"
            lines.append(f"  [{seen}] {'、'.join(names[r] for r in cell['rows'])}")
            if cell["lower"]:
                lines.append(f"    这些行都可选 {'、'.join(actions[a] for a in cell['lower'])}")
            elif cell["upper"]:
                lines.append(f"    尚无确定选法，待核对 {'、'.join(actions[a] for a in cell['upper'])}")
            else:
                lines.append("    这些行没有共同动作。")
            for item in cell["rejects"]:
                lines.append(f"    {actions[item['action']]} 在 {names[item['row']]} 行不通。")
            for item in cell["missing"]:
                lines.append(f"    尚未填写 {actions[item['action']]} 在 {names[item['row']]} 是否可行。")
    if not result["replay"]:
        lines.append("\n原表没有可重放的完整选法。")
    else:
        status = {
            "correct": "可行", "wrong": "不可行", "unknown": "缺读数或可行性未填",
            "unseen": "原表未见此读数", "changed": "题意、范围、列名或动作有变，仅供对照",
        }
        lines.append("\n按原表动作顺序取首个共同可用项，重放现表（— 表示无输出）")
        if not set(bundle["before"]["visible"]) <= set(bundle["current"]["visible"]):
            lines.append("  重放假定还能取得原来的读数。")
        old_actions, new_rows = _names(bundle["before"]["actions"]), _names(bundle["current"]["rows"])
        for item in result["replay"]:
            output = old_actions.get(item["output"], "—")
            lines.append(f"  {new_rows[item['id']]} → {output}  {status[item['status']]}")
    return "\n".join(lines)
