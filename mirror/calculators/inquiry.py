"""Can one history-dependent inquiry determine a fact about the initial state?

A question can change the world. Keep the initial label on each possible
current state, including both labels if the same state can result from either.
Branches of one action with the same visible reply are not separate options.
"""

from __future__ import annotations

from collections import defaultdict, deque
from itertools import product
from pathlib import Path

from mirror.calculators.reading import Object, _fields, _ID, _load_json, _text

Belief = frozenset[tuple[str, bool]]
Edges = dict[str, dict[str, Belief]]


def _validate(packet: Object, *, renewal: bool = False) -> None:
    fields = {"schema", "question", "initial", "states"}
    if renewal:
        fields.add("handoff")
    _fields(packet, fields, "packet")
    schema = "dao-renewal-v1" if renewal else "dao-inquiry-v1"
    if packet["schema"] != schema:
        raise ValueError(f"expected {schema}")
    _text(packet["question"], "question")
    states, initial = packet["states"], packet["initial"]

    def keyed(obj):
        return isinstance(obj, dict) and obj and all(isinstance(k, str) and _ID.fullmatch(k) for k in obj)

    if not keyed(states) or not keyed(initial) or not initial.keys() <= states.keys():
        raise ValueError("请列出状态和非空的初始候选，使用合法编号。")
    if any(type(x) is not bool for x in initial.values()):
        raise ValueError("初始判断须为布尔值。")
    actions = next(iter(states.values()))
    if not keyed(actions):
        raise ValueError("请列出可问的问题。")
    for state, menu in states.items():
        _fields(menu, set(actions), state)
        for branches in menu.values():
            if not isinstance(branches, list) or not branches:
                raise ValueError("每一问都须列出可能结果，超时也须显式列出。")
            for pair in branches:
                if (not isinstance(pair, list) or len(pair) != 2
                        or not isinstance(pair[1], str) or pair[1] not in states):
                    raise ValueError("每个结果须给出答复和已列出的后继状态。")
                _text(pair[0], "reply")


def load_bundle(path: str | Path) -> Object:
    return _load_json(path, "inquiry")


def _advance(states: Object, belief: Belief) -> Edges:
    choices = {}
    for action in next(iter(states.values())):
        grouped = defaultdict(set)
        for state, truth in belief:
            for reply, after in states[state][action]:
                grouped[reply].add((after, truth))
        choices[action] = {r: frozenset(grouped[r]) for r in sorted(grouped)}
    return choices


class _Limit(Exception):
    pass


def _expand(states: Object, root: Belief, graph: dict[Belief, Edges], limit: int) -> None:
    if root in graph:
        return
    todo = [root]
    seen = {root}
    for b in todo:
        if len(graph) >= limit:
            raise _Limit
        graph[b] = {} if len({truth for _, truth in b}) == 1 else _advance(states, b)
        for replies in graph[b].values():
            for child in replies.values():
                if child not in graph and child not in seen:
                    seen.add(child)
                    todo.append(child)


def _evidence(root: Belief, graph: dict[Belief, Edges]) -> Object:
    """Find a shortest possible conclusive transcript for each attainable verdict."""
    previous = {}
    result = {}
    for b, actions in graph.items():  # Inserted in breadth-first order from root.
        for action, replies in actions.items():
            for reply, child in replies.items():
                previous.setdefault(child, (b, action, reply))
        if not actions:
            answer = "yes" if next(iter(b))[1] else "no"
            if answer not in result:
                path = []
                while b != root:
                    b, action, reply = previous[b]
                    path.append([action, reply])
                result[answer] = path[::-1]
    return result


def _rank(graph: dict[Belief, Edges], goals: set[Belief] | None = None) -> dict[Belief, int]:
    """Cover ALL replies to one action. Explicit goals may still have outgoing edges."""
    parents = defaultdict(list)
    missing = {}
    if goals is None:
        goals = {b for b, actions in graph.items() if not actions}
    rank = {b: 0 for b in graph if b in goals}
    for b, actions in graph.items():
        for action, replies in actions.items():
            missing[b, action] = len(replies)
            for child in replies.values():
                parents[child].append((b, action))
    todo = deque(rank)
    while todo:
        child = todo.popleft()
        for b, action in parents[child]:
            missing[b, action] -= 1
            if not missing[b, action] and b not in rank:
                rank[b] = 1 + rank[child]
                todo.append(b)
    return rank


def _costs(actions: Edges, rank: dict[Belief, int]) -> dict[str, int | None]:
    return {a: 1 + max(rank[c] for c in replies.values())
            if all(c in rank for c in replies.values()) else None
            for a, replies in actions.items()}


def _certificate(root: Belief, graph: dict[Belief, Edges], rank: dict[Belief, int]) -> list[Object]:
    # A winning node covers every reply to one move. A losing node shows
    # one reply per move staying in the unresolved region, possibly cyclic.
    todo = [root]
    ids = {root: 0}

    def link(c: Belief) -> int:
        if c not in ids:
            ids[c] = len(todo)
            todo.append(c)
        return ids[c]

    nodes = []
    for b in todo:
        node = {"possible": [[s, t] for s, t in sorted(b)], "depth": rank.get(b)}
        if not graph[b]:
            node["answer"] = next(iter(b))[1]
        elif b in rank:
            action = next(a for a, n in _costs(graph[b], rank).items() if n == rank[b])
            node["ask"] = action
            node["follow"] = {r: link(c) for r, c in graph[b][action].items()}
        else:
            node["trap"] = {a: next([r, link(c)] for r, c in replies.items() if c not in rank)
                            for a, replies in graph[b].items()}
        nodes.append(node)
    return nodes


def evaluate(packet: Object, *, limit: int = 4096) -> Object:
    """The exploration limit applies to information states, not to elapsed questions."""
    _validate(packet)
    if type(limit) is not int or limit < 1:
        raise ValueError("请给出正整数探索上限。")
    root = frozenset(packet["initial"].items())
    graph = {}
    try:
        _expand(packet["states"], root, graph, limit)
    except _Limit:
        return {"kind": "unknown", "limit": limit, "depth": None, "pairwise": None}
    rank = _rank(graph)
    result = {"kind": "possible" if root in rank else "blocked", "depth": rank.get(root),
              "evidence": _evidence(root, graph),
              "first": _costs(graph[root], rank), "nodes": _certificate(root, graph, rank),
              "pairwise": True if root in rank else None}
    if root not in rank:
        # A failed auxiliary search must not erase a complete proof for the full set.
        yes = sorted(x for x in root if x[1])
        no = sorted(x for x in root if not x[1])
        try:
            for x, y in product(yes, no):
                _expand(packet["states"], frozenset((x, y)), graph, limit)
        except _Limit:
            return result
        rank = _rank(graph)
        pair = next(([x[0], y[0]] for x, y in product(yes, no)
                     if frozenset((x, y)) not in rank), None)
        result["pairwise"] = pair is None
        if pair:
            result["blockedPair"] = pair
    return result


def format_report(packet: Object, result: Object) -> str:
    lines = [packet["question"], "只判起初的事实，限于所列处境、可见答复和操作后果。"]
    if result["kind"] == "unknown":
        lines.append(f"超过 {result['limit']} 个信息状态，尚未查明。")
    elif result["kind"] == "possible":
        lines.append(f"最坏需要 {result['depth']} 问。")
        node = result["nodes"][0]
        lines.append("先问 " + node["ask"] if "ask" in node else "已知答案为" + ("是" if node["answer"] else "否"))
    else:
        lines.append("没有保证查清的问法。")
        verdicts = ["是" if label == "yes" else "否" for label in result["evidence"]]
        lines.append("仍有可能确证的答案为" + "、".join(verdicts) if verdicts
                     else "没有任何可达的有限问答记录能确定答案。")
        if result["pairwise"]:
            lines.append("每对真相相反的候选都能分别查清，但这些查法无法在同一次经历里兼得。")
        elif "blockedPair" in result:
            lines.append("即使只剩这对候选也没有保证　" + "、".join(result["blockedPair"]))
    for action, n in result.get("first", {}).items():
        lines.append(f"  先问 {action}　" + (f"最坏共 {n} 问" if n is not None else "不能保证查清"))
    if "nodes" in result:
        lines.append("用 --json 查看逐答问法或每一问仍可能留下的分歧。")
    return "\n".join(lines)
