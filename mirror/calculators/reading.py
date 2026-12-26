"""Replay a finite Boolean reader. A table is evidence only for its listed rows."""

from __future__ import annotations

import json
from pathlib import Path
import re
from typing import Any

from mirror import thermometer

_MAX_BYTES = 1 << 20
_ID = re.compile(r"[a-z][a-z0-9_]{0,31}")
# Python also treats four separators outside Unicode White_Space as whitespace.
_NONSPACE = re.compile(r"\S|[\x1c-\x1f]")
Object = dict[str, Any]


def _unique_object(pairs: list[tuple[str, Any]]) -> Object:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field {key!r}")
        result[key] = value
    return result


def _fields(value: Any, expected: set[str], path: str) -> None:
    if not isinstance(value, dict) or value.keys() != expected:
        raise ValueError(f"{path} must have exactly these fields: {', '.join(sorted(expected))}")


def _text(value: Any, path: str) -> None:
    if (
        not isinstance(value, str)
        or not 1 <= len(value) <= 500
        or not _NONSPACE.search(value)
        or any(0xD800 <= ord(c) <= 0xDFFF for c in value)
    ):
        raise ValueError(f"{path} must be nonblank text of 1–500 Unicode code points")


def _entries(items: Any, path: str, limit: int, fields: set[str]) -> set[str]:
    if not isinstance(items, list) or not 1 <= len(items) <= limit:
        raise ValueError(f"{path} must contain 1–{limit} items")
    ids = set()
    for index, item in enumerate(items):
        prefix = f"{path}[{index}]"
        _fields(item, fields, prefix)
        key = item["id"]
        if not isinstance(key, str) or not _ID.fullmatch(key) or key in ids:
            raise ValueError(f"{prefix}.id must be unique in {path} and match {_ID.pattern}")
        ids.add(key)
        _text(item["label"], f"{prefix}.label")
    return ids


def _boolean_map(value: Object, keys: set[str], path: str) -> None:
    _fields(value, keys, path)
    for key, item in value.items():
        if item is not None and not isinstance(item, bool):
            raise ValueError(f"{path}.{key} requires true, false or null")


def _table(snapshot: Object, path: str, row_field: str, *extra: str) -> None:
    """Validate the observations shared by the reading and response handoffs."""
    _fields(snapshot, {"question", "observer", "scope", "columns", "visible", "rows", *extra}, path)
    for key in ("question", "observer", "scope"):
        _text(snapshot[key], f"{path}.{key}")
    columns = _entries(snapshot["columns"], f"{path}.columns", 12, {"id", "label"})
    visible = snapshot["visible"]
    if (
        not isinstance(visible, list)
        or not all(isinstance(c, str) and c in columns for c in visible)
        or len(set(visible)) != len(visible)
    ):
        raise ValueError(f"{path}.visible must be an array of distinct column IDs")
    _entries(snapshot["rows"], f"{path}.rows", 128, {"id", "label", "values", row_field})
    for index, row in enumerate(snapshot["rows"]):
        _boolean_map(row["values"], columns, f"{path}.rows[{index}].values")


def _snapshot(snapshot: Object, path: str) -> None:
    _table(snapshot, path, "answer")
    for index, row in enumerate(snapshot["rows"]):
        if row["answer"] is not None and not isinstance(row["answer"], bool):
            raise ValueError(f"{path}.rows[{index}].answer requires true, false or null")


def _validate(bundle: Object) -> None:
    _fields(bundle, {"schema", "before", "current"}, "bundle")
    if bundle["schema"] != "dao-reading-v1":
        raise ValueError("expected schema dao-reading-v1")
    for key in ("before", "current"):
        _snapshot(bundle[key], key)


def _load_json(path: str | Path, name: str) -> Object:
    """Read up to 1 MiB of UTF-8, rejecting duplicate JSON keys at every depth."""
    try:
        with Path(path).open("rb") as stream:
            raw = stream.read(_MAX_BYTES + 1)
    except OSError as exc:
        raise ValueError(f"cannot read the handoff file: {exc}") from exc
    if len(raw) > _MAX_BYTES:
        raise ValueError(f"{name} input exceeds 1 MiB")
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_object)
    except RecursionError as exc:
        raise ValueError(f"{name} input is too deeply nested") from exc


def load_bundle(path: str | Path) -> Object:
    """Read and validate a dao-reading-v1 handoff."""
    bundle = _load_json(path, "reading")
    _validate(bundle)
    return bundle


def project(snapshot: Object) -> list[Object]:
    """Keep only known observations and answers in the given row and visible-column order."""
    _snapshot(snapshot, "snapshot")
    return _known_rows(snapshot)


def _known_rows(snapshot: Object) -> list[Object]:
    known = []
    for row in snapshot["rows"]:
        seen = [row["values"][key] for key in snapshot["visible"]]
        if row["answer"] is not None and None not in seen:
            known.append({"id": row["id"], "seen": seen, "answer": row["answer"]})
    return known


def _solve(snapshot: Object) -> Object:
    known = _known_rows(snapshot)
    ids = {row["id"] for row in known}
    # The probe stops at a split. Report unresolved rows from the whole table.
    unresolved = [row["id"] for row in snapshot["rows"] if row["id"] not in ids]
    # Underscores keep metadata separate even for columns called "id" or "answer".
    rows = [{"_id": r["id"], "_answer": r["answer"], **r["values"]} for r in snapshot["rows"]]
    # Match Lean findFiberWitness: first conflicting yes, then its first no.
    # Other pairs can also refute the same reader.
    rows.sort(key=lambda r: r["_answer"] is True)
    probe = thermometer.probe_observation_split(rows, snapshot["visible"], "_answer")
    witness = None
    rule = []
    if probe["verdict"] == "SPLIT":
        kind = "split"
        witness = [probe["witness_b"]["_id"], probe["witness_a"]["_id"]]
    elif unresolved:
        kind = "pending"
    else:
        kind = "rule"
        table = {tuple(r["seen"]): r["answer"] for r in known}
        rule = [{"seen": list(seen), "answer": answer} for seen, answer in table.items()]
    return {
        "kind": kind, "unresolved": unresolved, "witness": witness,
        "rule": rule, "probe": probe["verdict"],
    }


def _replay(before: Object, current: Object, rule: list[Object]) -> list[Object]:
    table = {tuple(entry["seen"]): entry["answer"] for entry in rule}
    visible = before["visible"]
    old = {col["id"]: col["label"] for col in before["columns"]}
    new = {col["id"]: col["label"] for col in current["columns"]}
    changed = (
        any(before[key] != current[key] for key in ("question", "observer"))
        or any(key in new and old[key] != new[key] for key in visible)
    )
    replay = []
    for row in current["rows"]:
        # The installed reader still uses its own columns, in their old order.
        seen = tuple(row["values"].get(key) for key in visible)
        output = table.get(seen)
        if changed:
            status = "changed"
        elif None in seen:
            status = "unknown"
        elif output is None:
            status = "unseen"
        elif row["answer"] is None:
            status = "unknown"
        else:
            status = "correct" if output == row["answer"] else "wrong"
        replay.append({"id": row["id"], "output": output, "status": status})
    return replay


def evaluate(bundle: Object) -> Object:
    """Solve both tables afresh and run the original reader on the current rows."""
    _validate(bundle)
    before, current = bundle["before"], bundle["current"]
    old = _solve(before)
    replay = _replay(before, current, old["rule"]) if old["kind"] == "rule" else []
    return {"before": old, "current": _solve(current), "replay": replay}


def format_report(bundle: Object, result: Object) -> str:
    """Keep the question, available inputs and limit of the claim beside each result."""
    word = {True: "是", False: "否", None: "—"}
    lines = ["只核对所列情形。未附独立回执，不能据此断言列全了所有可能。"]
    for key, title in (("before", "原表"), ("current", "现表")):
        snapshot, audit = bundle[key], result[key]
        labels = {col["id"]: col["label"] for col in snapshot["columns"]}
        visible = "、".join(f"{c} {labels[c]!r}" for c in snapshot["visible"]) or "无"
        lines.extend([
            f"\n{title} · {snapshot['question']!r}  [{audit['kind']} · {audit['probe']}]",
            f"  观察者 {snapshot['observer']!r}  范围 {snapshot['scope']!r}  可见列（按序）{visible}",
        ])
        rows = {row["id"]: row for row in snapshot["rows"]}
        if audit["witness"]:
            yes, no = audit["witness"]
            seen = "，".join(word[rows[yes]["values"][c]] for c in snapshot["visible"])
            lines.append(f"  同读异答（举一对），两行读数都是 [{seen}]。")
            lines.append(f"  {yes} {rows[yes]['label']!r} → 是")
            lines.append(f"  {no} {rows[no]['label']!r} → 否")
        for row_id in audit["unresolved"]:
            row = rows[row_id]
            missing = [c for c in snapshot["visible"] if row["values"][c] is None]
            if row["answer"] is None:
                missing.append("本题答案")
            lines.append(f"  {row_id} {row['label']!r} 待补 {'、'.join(missing)}")
        for entry in audit["rule"]:
            seen = "，".join(word[value] for value in entry["seen"])
            lines.append(f"  [{seen}] → {word[entry['answer']]}")
        if audit["rule"]:
            lines.append("  未见读数不作答。")
    if not result["replay"]:
        lines.append("\n原表没有可重放的完整读法。")
    else:
        status = {
            "correct": "答对", "wrong": "答错", "unseen": "未见读数",
            "unknown": "缺读数或答案", "changed": "问题、观察者或列名已变，仅供对照",
        }
        lines.append("\n用原表读法重放现表（— 表示无输出）")
        if not set(bundle["before"]["visible"]) <= set(bundle["current"]["visible"]):
            lines.append("  重放假定还能取得原来的读数。")
        for item, row in zip(result["replay"], bundle["current"]["rows"], strict=True):
            lines.append(
                f"  {item['id']} {row['label']!r} → {word[item['output']]}  {status[item['status']]}"
            )
    return "\n".join(lines)
