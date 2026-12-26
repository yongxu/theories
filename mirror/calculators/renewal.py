"""Keep answering fresh questions when an inquiry can change the next one.

One information state records all still possible (physical state, current
truth) pairs. Only a correct submission resets the truth. A successor has
the public history (or enough memory to reconstruct this information state)
and the visible handoff reply. No hidden branch identifier is supplied.
"""

from __future__ import annotations

from collections import defaultdict
from pathlib import Path

from mirror.calculators.inquiry import Belief, Edges, _advance, _costs, _Limit, _rank, _validate
from mirror.calculators.reading import Object, _fields, _load_json, _text


def load_bundle(path: str | Path) -> Object:
    return _load_json(path, "renewal")


def _check(packet: Object) -> None:
    _validate(packet, renewal=True)
    states, handoff = packet["states"], packet["handoff"]
    _fields(handoff, set(states), "handoff")
    for outcomes in handoff.values():
        if not isinstance(outcomes, list) or not outcomes:
            raise ValueError("每次提交须列出交接后果，耗尽也要显式列出。")
        for row in outcomes:
            if (not isinstance(row, list) or len(row) != 3 or not isinstance(row[1], str)
                    or row[1] not in states or type(row[2]) is not bool):
                raise ValueError("交接结果须给出可见答复、新状态和新题的真假。")
            _text(row[0], "handoff reply")


def _submit(handoff: Object, b: Belief) -> dict[str, Belief]:
    if len({truth for _, truth in b}) != 1:
        return {}
    grouped = defaultdict(set)
    for state, _ in b:
        for reply, after, new_truth in handoff[state]:
            grouped[reply].add((after, new_truth))
    return {r: frozenset(grouped[r]) for r in sorted(grouped)}


def _explore(packet: Object, root: Belief, limit: int):
    todo = [root]
    ids = {root: 0}
    probes, handoffs = {}, {}
    for b in todo:
        # A settled state may need a further action before a safe submission.
        probes[b] = _advance(packet["states"], b)
        handoffs[b] = _submit(packet["handoff"], b)
        for replies in (*probes[b].values(), handoffs[b]):
            for child in replies.values():
                if child not in ids:
                    if len(ids) >= limit:
                        raise _Limit
                    ids[child] = len(todo)
                    todo.append(child)
    return ids, probes, handoffs


def evaluate(packet: Object, *, limit: int = 4096) -> Object:
    """Maximize guaranteed submissions. Minimize first-round depth for renewal.

    Each finite node carries its last successful layer's witness. Its level
    decreases on probes unless the next state guarantees *more* submissions.
    This prevents a probe loop from counting as an infinite series of answers.
    On the final plateau every probe strictly decreases the level.
    """
    _check(packet)
    if type(limit) is not int or limit < 1:
        raise ValueError("请给出正整数探索上限。")
    root = frozenset(packet["initial"].items())
    try:
        ids, probes, handoffs = _explore(packet, root, limit)
    except _Limit:
        return {"kind": "unknown", "limit": limit}

    def links(replies):
        return {r: ids[c] for r, c in replies.items()}

    nodes = [{"possible": [[s, t] for s, t in sorted(b)],
              "probes": {a: links(rs) for a, rs in probes[b].items()},
              "handoff": links(handoffs[b])} for b in ids]

    def record(b, rounds, rank):
        node = nodes[ids[b]]
        node["rounds"] = rounds
        node["level"] = rank.get(b)
        if rounds == 0:
            return
        if rank[b] == 0:
            node["answer"] = next(iter(b))[1]
        else:
            costs = _costs(probes[b], rank)
            node["ask"] = next(a for a, d in costs.items() if d == rank[b])

    # With zero obligations every state suffices. Each outer iteration
    # requires one actual answer followed by the previous guarantee.
    keep = set(ids)
    previous = {}
    n = 0
    while True:
        goals = {b for b, rs in handoffs.items() if rs and all(c in keep for c in rs.values())}
        rank = _rank(probes, goals)
        if n == 0:
            once = rank.get(root)
        if len(rank) == len(keep):  # descending chain, hence fixed
            for b in keep:
                record(b, None, rank)
            break
        for b in keep.difference(rank):
            record(b, n, previous)
        previous, keep = rank, set(rank)
        n += 1

    def guaranteed(replies):
        values = (nodes[i]["rounds"] for i in replies.values())
        return min((v for v in values if v is not None), default=None)

    return {"kind": "renewable" if root in keep else "limited",
            "rounds": nodes[0]["rounds"], "once": once, "depth": rank.get(root),
            "first": {a: guaranteed(rs) for a, rs in nodes[0]["probes"].items()},
            "nodes": nodes}


def format_report(packet: Object, result: Object) -> str:
    lines = [packet["question"], "只对所列问法、失误和交接后果作保证。"]
    if result["kind"] == "unknown":
        return "\n".join(lines + [f"超过 {result['limit']} 个信息状态，尚未查明。"])
    if result["once"] is None:
        lines.append("连本轮也没有保证答对的问法。")
    else:
        lines.append(f"只求本轮答对，最坏需要 {result['once']} 问。")
        if result["kind"] == "renewable":
            lines.append(f"可逐轮答对并继续。保住这个条件，首轮最坏需要 {result['depth']} 问。")
        else:
            lines.append(f"最多能保证连续答对 {result['rounds']} 轮。")
        step = result["nodes"][0]
        lines.append("先问 " + step["ask"] if "ask" in step else "现在提交" + ("是" if step["answer"] else "否"))
    for action, n in result["first"].items():
        lines.append(f"  先问 {action}　" + ("可持续" if n is None else f"最多保证 {n} 轮"))
    lines.append("用 --json 查各条答复和下一轮可沿用的问法。")
    return "\n".join(lines)
