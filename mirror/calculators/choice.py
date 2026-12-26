"""Compare complete row-to-action policies under each table's own readings."""

from __future__ import annotations

from itertools import combinations

from mirror.calculators import response
from mirror.calculators.reading import Object


def _witness(
    source: list[Object], target: list[Object], source_bound: str, target_bound: str,
) -> Object | None:
    """Find one policy in the source product but outside the target product."""
    options = [cell[source_bound] for cell in source]
    if not all(options):
        return None
    group = {row: i for i, cell in enumerate(source) for row in cell["rows"]}
    picks = [actions[0] for actions in options]

    def witness(*rows: str) -> Object:
        policy = {row: picks[i] for row, i in group.items()}
        return {"exists": True, "policy": policy, "rows": list(rows)}

    for cell in target:
        first, *rest = cell["rows"]
        i = group[first]
        for row in rest:
            j = group[row]
            if i == j:
                continue
            # Independent source groups can disagree unless forced to the same singleton.
            if picks[i] != picks[j]:
                return witness(first, row)
            for index in (i, j):
                if len(options[index]) > 1:
                    picks[index] = options[index][1]
                    return witness(first, row)

        # Every source policy is constant here. Check each possible common action.
        for action in options[i]:
            if action not in cell[target_bound]:
                picks[i] = action
                rejected = next(item["row"] for item in cell["rejects"] + cell["missing"]
                                if item["action"] == action)
                return witness(rejected)
    return None


def _difference(source: list[Object], target: list[Object]) -> Object:
    # Unknown entries can be completed independently, even across identical tables.
    certain = _witness(source, target, "lower", "upper")
    if certain:
        return certain
    possible = _witness(source, target, "upper", "lower")
    return {"exists": None if possible else False, "policy": {}, "rows": []}


def _restore(old: list[Object], current: Object) -> Object:
    """Which extra listed readings would preserve *every* guaranteed old policy?"""
    groups = {row: i for i, cell in enumerate(old) for row in cell["rows"]}
    options = [cell["lower"] for cell in old]
    rows = current["rows"]
    unknown = None
    for row in rows:
        for action in options[groups[row["id"]]]:
            if row["ok"][action] is False:
                return {"kind": "unavailable", "row": row["id"], "action": action}
            if row["ok"][action] is None:
                unknown = {"kind": "unknown", "row": row["id"], "action": action}

    # A missing value is not a signal. Try only extra columns filled on every row.
    extra = [c["id"] for c in current["columns"] if c["id"] not in current["visible"]
             and all(r["values"][c["id"]] is not None for r in rows)]
    necessary = set()
    for a, b in combinations(rows, 2):
        i, j = groups[a["id"]], groups[b["id"]]
        if i == j or (len(options[i]) == 1 and options[i] == options[j]):
            continue
        left, right = a["values"], b["values"]
        if any(left[c] != right[c] for c in current["visible"]):
            continue
        mask = sum(1 << n for n, c in enumerate(extra) if left[c] != right[c])
        if not mask:
            return {"kind": "indistinguishable", "rows": [a["id"], b["id"]]}
        necessary.add(mask)

    if unknown:
        return unknown

    # At most 12 columns. Proper subsets precede their supersets.
    minima = []
    for mask in range(1 << len(extra)):
        if not any(m & mask == m for m in minima) and all(mask & needed for needed in necessary):
            minima.append(mask)
    return {"kind": "try", "sets": [[c for n, c in enumerate(extra) if mask & (1 << n)] for mask in minima]}


def alignment_problem(bundle: Object) -> str | None:
    """Do we even have matching case and action names for a comparison?"""
    before, current = bundle["before"], bundle["current"]
    for key, label in (("question", "原问"), ("observer", "观察者"), ("scope", "范围")):
        if before[key] != current[key]:
            return f"两表的{label}不同，无法比较。"
    for key, label in (("rows", "情形"), ("actions", "动作")):
        if {x["id"]: x["label"] for x in before[key]} != {x["id"]: x["label"] for x in current[key]}:
            return f"两表的{label}编号或名称不一致，无法比较。"
    return None


def compare(bundle: Object) -> Object:
    """Compare all feasible policies on the same listed situations and actions."""
    audit = response.evaluate(bundle)
    old, new = audit["before"], audit["current"]
    result: Object = {
        "kind": "pending", "before": old["kind"], "current": new["kind"],
        "lost": {"exists": None, "policy": {}, "rows": []},
        "gained": {"exists": None, "policy": {}, "rows": []},
    }
    if problem := alignment_problem(bundle):
        return dict(result, reason=problem)
    for table, label in ((old, "原表"), (new, "现表")):
        if table["unresolved"]:
            return dict(result, reason=f"{label}中 {'、'.join(table['unresolved'])} 的可见读数未填全。")

    result["lost"] = _difference(old["cells"], new["cells"])
    result["gained"] = _difference(new["cells"], old["cells"])
    lost, gained = result["lost"]["exists"], result["gained"]["exists"]
    if lost:
        result["restore"] = _restore(old["cells"], bundle["current"])
    if lost is None or gained is None:
        return dict(result, reason="有动作的可行性未填，补法不同会改变判断。")
    result["kind"] = {
        (False, False): "same", (True, False): "lost",
        (False, True): "gained", (True, True): "mixed",
    }[lost, gained]
    return result


def format_report(bundle: Object, result: Object) -> str:
    """Show why a complete choice can be made on only one side of the handoff."""
    status = {"rule": "有完整选法", "blocked": "无解", "pending": "是否有解待核对"}
    lines = [
        "只核对所列情形和动作。未核实两表在现场的含义是否一致，也未核实能否及时取得读数。",
        "每张表可另拟规则，同读数必须同选。比较逐行能选什么，不保证原规则照搬有效。",
        "两表的可行性空格分别独立补全。未填的可见读数留作未定。",
    ]
    for key, title in (("before", "原表"), ("current", "现表")):
        table = bundle[key]
        columns = response._names(table["columns"])
        visible = "、".join(columns[c] for c in table["visible"]) or "无"
        lines.append(f"{title} · {table['question']!r}  {status[result[key]]}")
        lines.append(f"  观察者 {table['observer']!r}  范围 {table['scope']!r}  可见列 {visible}")

    summary = {
        "same": "两表可行的完整选法相同。", "lost": "失去了选法，没有新增。",
        "gained": "有新增选法，没有失去选法。", "mixed": "有的选法失去了，也有新增。",
        "pending": "比较未定。" + result.get("reason", ""),
    }
    if result["before"] == result["current"] == "blocked":
        summary["same"] = "两表均无解，没有完整选法可接续。"
    kind = result["kind"]
    lines.append(f"\n{summary[kind]} [{kind}]")
    names = response._names(bundle["before"]["rows"])
    actions = response._names(bundle["before"]["actions"])
    for key, label, source, target in (("lost", "失去", "原表", "现表"), ("gained", "新增", "现表", "原表")):
        diff = result[key]
        if diff["exists"] is None:
            lines.append(f"  是否有{label}的选法仍未定。")
        elif diff["exists"] is False:
            if kind == "pending":
                lines.append(f"  确定没有{label}的选法。")
        else:
            policy, rows = diff["policy"], diff["rows"]
            if len(policy) <= 8:
                lines.append(f"  {label}的一种完整选法（{source}可行） " +
                             "、".join(f"{r} → {a}" for r, a in policy.items()))
            else:
                lines.append(f"  {label}的一种选法在{source}全部 {len(policy)} 行可行，用 --json 查看各行。")
            a = rows[0]
            if len(rows) == 1:
                lines.append(f"  {target}中，{names[a]} 已排除 {actions[policy[a]]}。")
            else:
                b = rows[1]
                lines.append(f"  {names[a]} 选 {actions[policy[a]]}，{names[b]} 选 {actions[policy[b]]}。"
                             f"{target}中两行的可见读数相同，无法分别这样选。")
    if repair := result.get("restore"):
        lines.append("\n怎样保住原表已能保证的全部选法？")
        if repair["kind"] == "try":
            columns = response._names(bundle["current"]["columns"])
            lines.append("  假如事前能取得，补看以下任一组即可。只试现表已填全的列，每组都不能再删。")
            for group in repair["sets"][:3]:
                lines.append("  · " + "、".join(columns[c] for c in group))
            if len(repair["sets"]) > 3:
                lines.append(f"  共 {len(repair['sets'])} 组，用 --json 查看全部。")
        elif repair["kind"] == "indistinguishable":
            lines.append("  现表已填全的列仍分不开 " + "、".join(names[r] for r in repair["rows"]) + "。")
        else:
            state = "已不可行" if repair["kind"] == "unavailable" else "可行性未填"
            lines.append(f"  {names[repair['row']]} 的 {actions[repair['action']]} {state}，只添读数不能保证恢复。")
    return "\n".join(lines)
