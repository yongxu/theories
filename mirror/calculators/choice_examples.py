"""Which complete demonstrations suffice for every row-local recipient?

Plan on the source alone. Recombination sees just the chosen examples and
a requested preference. Only afterwards test the recipient's own readings.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from collections.abc import Callable, Iterator
from itertools import count, islice
from math import prod

from mirror.calculators import choice
from mirror.calculators import response
from mirror.calculators.reading import Object

Policy = dict[str, str]
Cells = dict[tuple[str, ...], tuple[str, ...]]


def _words(menu: tuple[str, ...], width: int) -> Iterator[tuple[str, ...]]:
    """Generate onto words without visiting branches that cannot cover the menu."""
    def extend(prefix: tuple[str, ...], missing: set[str]) -> Iterator[tuple[str, ...]]:
        left = width - len(prefix)
        if not left:
            yield prefix
            return
        for action in menu:
            if left == len(missing) and action not in missing:
                continue
            yield from extend((*prefix, action), missing - {action})

    yield from extend((), set(menu))


def plan(bundle: Object) -> Object:
    """Minimize the number of complete examples, not their encoded size or cost."""
    response._validate(bundle)
    table = bundle["before"]
    old = response._solve(table)
    if old["unresolved"] or any(None in row["ok"].values() for row in table["rows"]):
        return {"kind": "pending", "reason": "请先补齐原表的可见读数和动作可行性。"}
    if old["kind"] == "blocked":
        return {"kind": "blocked", "reason": "原表没有可行的完整选法，无法示范。"}
    return _cover({tuple(c["rows"]): tuple(c["lower"]) for c in old["cells"]})


def _cover(cells: Cells) -> Object:
    """Group by exact menus. Each menu must use one consistent letter order."""
    # Different menus have different sets of letters, hence different words.
    # Two readings forced to the same single action never need separation.
    by_menu = defaultdict(list)
    for rows, menu in cells.items():
        by_menu[menu].append(rows)
    for width in count(max(map(len, by_menu))):
        examples: list[Policy] = [{} for _ in range(width)]
        for menu, groups in by_menu.items():
            need = len(groups) if len(menu) > 1 else 1
            words = list(islice(_words(menu, width), need))
            if len(words) < need:
                break
            for index, rows in enumerate(groups):
                word = words[index if need > 1 else 0]
                for example, action in zip(examples, word, strict=True):
                    example.update(dict.fromkeys(rows, action))
        else:
            return {"kind": "ready", "count": width, "examples": examples,
                    "total": prod(map(len, cells.values()))}


def _validate_examples(examples: list[Policy]) -> None:
    if not examples or not examples[0] or any(p.keys() != examples[0].keys() for p in examples):
        raise ValueError("需要至少一份示范，且每份示范应覆盖相同的全部行。")


def recombine(examples: list[Policy], prefer: str) -> Policy:
    """Same demonstrated column gives the same choice, without any table lookup."""
    _validate_examples(examples)
    return {row: prefer if any(p[row] == prefer for p in examples) else first
            for row, first in examples[0].items()}


def learn_common(examples: list[Policy], check: Callable[[Policy], Object]) -> Object:
    """Intersect what the demonstrations justify with one fixed recipient.

    To recover the whole intersection, supply a cover from plan(). Arbitrary
    partial examples can exclude perfectly good choices in the source.
    The only feedback besides acceptance is a true denial at one row or a
    true equality constraint on a conflicting pair. Never inspect either
    table. Each rejection strictly decreases the sum of the menu sizes.
    """
    _validate_examples(examples)
    signatures = defaultdict(list)
    for row in examples[0]:
        signatures[tuple(p[row] for p in examples)].append(row)
    cells: Cells = {tuple(rows): tuple(sorted(set(word))) for word, rows in signatures.items()}
    steps = []
    while True:
        batch = _cover(cells)
        pending = None
        for proposal in batch["examples"]:
            reply = check(proposal.copy())
            kind = reply["kind"]
            if kind == "accepted":
                continue
            rows = reply["rows"]
            if kind == "pending":
                # A different example can still rule out this entire case.
                pending = rows
                continue
            if (any(r not in proposal for r in rows)
                    or not (kind == "rejected" and len(rows) == 1
                            or kind == "conflict" and len(rows) == 2
                            and proposal[rows[0]] != proposal[rows[1]])):
                raise ValueError("反例与这次示范不符。")
            steps.append({"kind": kind, "rows": rows, "actions": [proposal[r] for r in rows]})
            group = next(g for g in cells if rows[0] in g)
            menu = set(cells.pop(group))
            if kind == "rejected":
                menu.remove(proposal[rows[0]])
            else:
                other = next(g for g in cells if rows[1] in g)
                menu.intersection_update(cells.pop(other))
                group += other
            if not menu:
                return {"kind": "blocked", "steps": steps}
            cells[group] = tuple(sorted(menu))
            break  # Rebuild a covering set after each new constraint.
        else:
            if pending is not None:
                return {"kind": "pending", "steps": steps, "rows": pending}
            return {**batch, "steps": steps}


def revise(base: Policy, request: Policy, check: Callable[[Policy], Object]) -> Object:
    """Keep the greatest feasible subset of the changes to a known good base.

    The oracle checks a single fixed table and supplies one sound obstruction
    at a time. It does not reveal all the readings or propose a replacement.
    """
    if base.keys() != request.keys():
        raise ValueError("基线与提议需要同一批情形。")
    policy = request.copy()
    steps = []
    while True:
        reply = check(policy.copy())
        kind = reply["kind"]
        if kind == "accepted":
            return {"kind": kind, "policy": policy, "steps": steps}
        if kind == "pending":
            return {"kind": kind, "steps": steps, "rows": reply["rows"]}
        rows = reply["rows"]
        if (any(r not in base for r in rows)
                or not (kind == "rejected" and len(rows) == 1
                        or kind == "conflict" and len(rows) == 2
                        and base[rows[0]] == base[rows[1]]
                        and policy[rows[0]] != policy[rows[1]])):
            raise ValueError("反例与给定的情形、选法或基线不符。")
        # In a conflict both endpoints must match. Their only common
        # remaining choice is the base action shared by the two rows.
        removed = [r for r in rows if policy[r] != base[r]]
        if not removed:
            raise ValueError("反例排除了基线，请重新核对基线。")
        steps.append({"kind": kind, "rows": rows, "removed": removed})
        for row in removed:
            policy[row] = base[row]


def _try(policy: Policy, table: Object) -> Object:
    """A policy can fail even when its action is individually allowed in every row."""
    groups = {}
    unknown = None
    for row in table["rows"]:
        key = row["id"]
        action = policy[key]
        if row["ok"][action] is False:
            return {"kind": "rejected", "rows": [key]}
        seen = tuple(row["values"][c] for c in table["visible"])
        if None in seen or row["ok"][action] is None:
            unknown = key
        if None not in seen:
            first = groups.setdefault(seen, key)
            if policy[first] != action:
                return {"kind": "conflict", "rows": [first, key]}
    if unknown:
        return {"kind": "pending", "rows": [unknown]}
    return {"kind": "accepted"}


def _rule(policy: Policy, table: Object) -> Object:
    """Compile an accepted plan into a lookup keyed only by target readings."""
    values = {tuple(r["values"][c] for c in table["visible"]): policy[r["id"]] for r in table["rows"]}
    return {"visible": table["visible"],
            "cases": [{"seen": list(seen), "action": a} for seen, a in values.items()]}


def exercise(bundle: Object, prefer: str = "") -> Object:
    """Test on the recipient without granting it the old view or row IDs."""
    result = plan(bundle)
    if result["kind"] != "ready":
        return result
    if prefer:
        if prefer not in {a["id"] for a in bundle["before"]["actions"]}:
            raise ValueError("请指定原表中的动作编号。")
        policy = recombine(result["examples"], prefer)
        result["combined"] = {"prefer": prefer, "policy": policy, "new": policy not in result["examples"]}

    if problem := choice.alignment_problem(bundle):
        result["transfer"] = "pending"
        result["reason"] = problem
        return result
    target = bundle["current"]
    # Reuse observations for the same proposal across the separate exercises.
    keys = tuple(result["examples"][0])
    observations = {}

    def check(p: Policy) -> Object:
        code = tuple(p[row] for row in keys)
        if code not in observations:
            observations[code] = _try(p, target)
        return observations[code]

    trials = [check(p) for p in result["examples"]]
    result["trials"] = trials
    kinds = {trial["kind"] for trial in trials}
    result["transfer"] = ("lost" if kinds & {"rejected", "conflict"} else
                          "pending" if "pending" in kinds else "preserved")
    common = learn_common(result["examples"], check)
    if common["kind"] == "ready":
        # Only now do we use the actual mapping from rows to readings.
        common["rules"] = [_rule(p, target) for p in common["examples"]]
    result["common"] = common
    if prefer:
        trial = check(policy)
        combined = result["combined"]
        combined["trial"] = trial
        if trial["kind"] == "accepted":
            combined["rule"] = _rule(policy, target)
        if trial["kind"] == "conflict" and not response._solve(target)["unresolved"]:
            single = [{"rows": [row], "lower": [action]} for row, action in policy.items()]
            combined["restore"] = choice._restore(single, target)
        if trial["kind"] in {"conflict", "rejected"} and "accepted" in kinds:
            index = next(i for i, check in enumerate(trials) if check["kind"] == "accepted")
            base = result["examples"][index]
            revision = revise(base, policy, check)
            revision["baseExample"] = index + 1
            if revision["kind"] == "accepted":
                revision["rule"] = _rule(revision["policy"], target)
            combined["revision"] = revision
    return result


def format_report(bundle: Object, result: Object) -> str:
    if result["kind"] != "ready":
        return result["reason"]
    table = bundle["before"]
    names = response._names(table["actions"])
    rows = response._names(table["rows"])
    lines = [
        f"{table['question']!r}  {table['scope']!r}",
        "只适用于逐行许可、同读数同选、各组可独立安排的表。未核实现场语义、预算或消息到达时间。",
        f"原表有 {result['total']} 种完整选法。事前检验任意这类接手表，最少示范 {result['count']} 种。",
    ]

    def show(title: str, policy: Policy, trial: Object | None) -> None:
        totals = Counter(policy.values())
        counts = "、".join(f"{names[a]} × {totals[a]}" for a in names if totals[a])
        lines.append(f"  {title} · {counts}")
        if not trial:
            return
        kind = trial["kind"]
        if kind == "accepted":
            lines.append("    按现表读数另拟规则可复现。")
        else:
            why = {"rejected": "动作不许可", "conflict": "现表分不清，却要分别选", "pending": "材料不足"}[kind]
            lines.append("    " + why + " · " + "、".join(f"{rows[r]} → {names[policy[r]]}" for r in trial["rows"]))

    for i, policy in enumerate(result["examples"]):
        show(f"示范 {i+1}", policy, result["trials"][i] if "trials" in result else None)
    status = {"lost": "有旧选法失去。", "preserved": "全部旧选法仍能做到。", "pending": "交接未定。"}
    lines.append(status[result["transfer"]] + result.get("reason", ""))
    if common := result.get("common"):
        lines.append(f"  用 {len(common['steps'])} 条反例重新分组或删去动作。")
        if common["kind"] == "ready":
            lines.append(f"  两表共有 {common['total']} 种完整选法，最少用 {common['count']} 份示范覆盖。")
            for i, policy in enumerate(common["examples"]):
                show(f"共同示范 {i+1}", policy, None)
        elif common["kind"] == "blocked":
            lines.append("  两表没有共同的完整选法。")
        else:
            lines.append("  材料不足，共同选法尚未查清。")
    if combined := result.get("combined"):
        title = "示范外的新组合" if combined["new"] else "与已有示范相同"
        show(title + " · 优先" + names[combined["prefer"]], combined["policy"], combined.get("trial"))
        repair = combined.get("restore", {})
        if repair.get("kind") == "try":
            columns = response._names(bundle["current"]["columns"])
            lines.append("    若能及时取得，仅为这次组合可补看一组 " + "、".join(columns[c] for c in repair["sets"][0]))
        if revision := combined.get("revision"):
            lines.append(f"  另试逐行修订，每行只能保留提议或退回示范 {revision['baseExample']}。")
            if revision["kind"] == "accepted":
                show(f"经 {len(revision['steps'])} 次反例修订，保留此范围内所有可保改动",
                     revision["policy"], revision)
            else:
                lines.append("    还有材料未定，不交出修订后的规则。")
    lines.append("用 --json 查看反例与选法。编成规则还要读取现表的读数映射。示范由程序构造，未观察到人或 AI 自行学会。")
    return "\n".join(lines)
