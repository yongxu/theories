"""Which founders can leave descendants after every finite shock word?

Offspring of all surviving parents are produced together. A version is a
type of exposure, not a headcount. No prediction, selection of a single
descendant, or source of new versions after extinction is assumed.
"""

from __future__ import annotations

from pathlib import Path

from mirror.calculators.reading import Object, _fields, _load_json, _text


def load_bundle(path: str | Path) -> Object:
    return _load_json(path, "lineage")


def _validate(p):
    _fields(p, {"schema", "question", "cost", "birth", "shocks", "initial", "prepare", "gap"}, "lineage")
    if p["schema"] != "dao-lineage-v1":
        raise ValueError("expected dao-lineage-v1")
    _text(p["question"], "question")
    for key, bound in (("cost", 16), ("shocks", 32)):
        if not isinstance(p[key], dict) or not 1 <= len(p[key]) <= bound:
            raise ValueError(f"{key} must have 1–{bound} entries")
        for name in p[key]:
            _text(name, key)
    if any(type(c) is not int or c < 1 for c in p["cost"].values()):
        raise ValueError("each version needs a positive integer founding cost")
    gaps = p["gap"]
    if isinstance(gaps, dict):
        _fields(gaps, set(p["shocks"]), "gap")
    else:
        gaps = dict.fromkeys(p["shocks"], gaps)
    if any(type(k) is not int or not 0 <= k <= 100 for k in [p["prepare"], *gaps.values()]):
        raise ValueError("prepare and every gap must be integers from 0 to 100")
    _fields(p["birth"], set(p["cost"]), "birth")
    for row in [p["initial"], *p["birth"].values(), *p["shocks"].values()]:
        if (not isinstance(row, list) or any(not isinstance(v, str) or v not in p["cost"] for v in row)
                or len(row) != len(set(row))):
            raise ValueError("initial, offspring and losses must list distinct known versions")
    return gaps


def evaluate(p: Object, *, limit: int = 4096) -> Object:
    """Find a shortest failure for the given seed and an optimal starting set.

    A word requires some founder from its backwards ancestry. Pulling this
    set back one more round depends only on the set, so seeing it twice
    closes a branch. Do not fold preparation into the repeated transition.
    """
    gaps = _validate(p)
    if type(limit) is not int or limit < 1:
        raise ValueError("limit must be a positive integer")
    bits = {v: 1 << i for i, v in enumerate(sorted(p["cost"]))}
    full = (1 << len(bits)) - 1

    def mask(row):
        return sum(bits[v] for v in row)

    def names(group):
        return [v for v, b in bits.items() if b & group]

    initial = mask(p["initial"])
    cuts = {h: mask(row) for h, row in p["shocks"].items()}
    offspring = {b: mask(p["birth"][v]) for v, b in bits.items()}

    paths = [{b: b for b in bits.values()}]
    for _ in range(max(p["prepare"], *gaps.values())):
        paths.append({b: _union(paths[-1][c] for c in bits.values() if kids & c)
                      for b, kids in offspring.items()})

    def parents(paths_from, goal):
        return sum(b for b, row in paths_from.items() if row & goal)

    # Each edge prepends a shock. Following pointers gives chronological order.
    queue = [full]
    link = {full: None}

    def word(goal):
        out = []
        while link[goal] is not None:
            shock, goal = link[goal]
            out.append(shock)
        return out

    needs = {}
    failure = None
    for goal in queue:
        need = parents(paths[p["prepare"]], goal)
        needs.setdefault(need, goal)
        if failure is None and not initial & need:
            failure = word(goal)
        if not need:  # a single word defeats every possible initial population
            break
        prior = {k: parents(paths[k], goal) for k in set(gaps.values())}
        for shock, loss in cuts.items():
            child = prior[gaps[shock]] & ~loss
            if child in link:
                continue
            if len(link) >= limit:
                return {"kind": "unknown", "limit": limit, "failure": failure}
            link[child] = (shock, goal)
            queue.append(child)

    # contains[m] iff m includes a whole requirement. A population fails
    # exactly when its complement includes one. The same table detects
    # redundant supersets by dropping one member at a time.
    contains = bytearray(full + 1)
    for need in needs:
        contains[need] = 1
    for b in bits.values():
        for m in range(full + 1):
            if m & b and contains[m ^ b]:
                contains[m] = 1
    requirements = [{"ancestors": names(m), "shocks": word(goal)}
                    for m, goal in needs.items()
                    if not any(m & b and contains[m ^ b] for b in bits.values())]
    best = min(((sum(p["cost"][v] for v in names(m)), m)
                for m in range(full + 1) if not contains[full ^ m]), default=None)
    return {"kind": "exact", "failure": failure, "requirements": requirements,
            "cost": None if best is None else best[0], "founders": None if best is None else names(best[1])}


def _union(masks):
    group = 0
    for m in masks:
        group |= m
    return group


def format_report(p: Object, result: Object) -> str:
    lines = [p["question"], "只对表内冲击及其任意有限组合、给定间隔、所有列出的子代都实际生成作判断。"]
    if result["failure"] is not None:
        path = " → ".join(result["failure"]) or "准备结束时已经为空"
        lines.append("当前起点可被清空。最短经过为 " + path)
    if result["kind"] == "unknown":
        lines.append(f"逆推超过 {result['limit']} 种集合，完整判定留作未定。")
    elif result["cost"] is None:
        lines.append("即使全选也无法保证延续。")
    else:
        if result["failure"] is None:
            lines.append("当前起点能保持非空。")
        lines.append(f"最低初始成本 {result['cost']}。一组可行起点为 " + "、".join(result["founders"]))
    return "\n".join(lines)
