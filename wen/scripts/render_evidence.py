#!/usr/bin/env python3
"""Single-source evidence selector renderer & drift checker (L5 / L8 pilot).

Reads `empirical/evidence_selectors_pilot.json`, resolves typed selectors directly from
source `results/*.json` files without float rounding, and verifies that rendered facts
stay synchronized with `docs/LOOP.md`.

Pure Python 3 stdlib; zero bare `assert`s; zero float literals.
"""

from __future__ import annotations

import argparse
from decimal import Decimal
import json
from pathlib import Path
import re
import sys
from typing import Any, Sequence

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_SELECTORS = REPO_ROOT / "empirical" / "evidence_selectors_pilot.json"
DEFAULT_LOOP = REPO_ROOT / "docs" / "LOOP.md"
ROW_ID_RE = re.compile(r"^\*\*([^*]+)\*\*")


def resolve_selector(data: Any, dotted_path: str) -> Any:
    """Resolve a dot-delimited JSON path (supporting integer list indices)."""
    cur = data
    for part in dotted_path.split("."):
        if isinstance(cur, dict):
            if part not in cur:
                raise KeyError(f"Missing dict key {part!r} in path {dotted_path!r}")
            cur = cur[part]
        elif isinstance(cur, list):
            try:
                idx = int(part)
            except ValueError as exc:
                raise KeyError(f"Expected integer list index, got {part!r}") from exc
            if idx < 0 or idx >= len(cur):
                raise KeyError(f"List index {idx} out of range for path {dotted_path!r}")
            cur = cur[idx]
        else:
            raise KeyError(f"Cannot traverse non-container at {part!r} in {dotted_path!r}")
    return cur


def _canonical_str(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, Decimal):
        return str(value)
    return str(value)


def parse_loop_rows(loop_text: str) -> dict[str, str]:
    """Extract raw markdown line per `L*` row from docs/LOOP.md."""
    rows: dict[str, str] = {}
    for raw_line in loop_text.splitlines():
        line = raw_line.strip()
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) < 2:
            continue
        m = ROW_ID_RE.match(cells[0])
        if m:
            row_id = m.group(1).strip()
            rows[row_id] = raw_line
    return rows


def render_and_check(
    *,
    repo_root: Path = REPO_ROOT,
    selectors_path: Path = DEFAULT_SELECTORS,
    loop_path: Path = DEFAULT_LOOP,
) -> dict[str, Any]:
    """Resolve all selectors and verify parity with docs/LOOP.md."""
    errors: list[str] = []
    rendered_snippets: list[str] = []
    selector_spec = json.loads(selectors_path.read_text(encoding="utf-8"), parse_float=Decimal)
    if not loop_path.is_file():
        return {"status": "FAIL", "errors": [f"Missing loop file: {loop_path}"], "rendered": []}

    loop_rows = parse_loop_rows(loop_path.read_text(encoding="utf-8"))
    entries = selector_spec.get("entries") or []
    checked_selectors = 0
    if not isinstance(entries, list) or not entries:
        errors.append("Selector file must contain non-empty 'entries' list")

    for entry in entries:
        entry_id = str(entry.get("id") or "unknown")
        row_id = str(entry.get("loop_row") or "")
        src_rel = str(entry.get("source_json") or "")
        src_path = repo_root / src_rel
        if not src_path.is_file():
            errors.append(f"{entry_id}: missing source JSON {src_rel}")
            continue

        payload = json.loads(src_path.read_text(encoding="utf-8"), parse_float=Decimal)
        row_line = loop_rows.get(row_id)
        if row_line is None:
            errors.append(f"{entry_id}: missing row {row_id!r} in {loop_path.name}")

        selectors = entry.get("selectors") or []
        if not selectors:
            errors.append(f"{entry_id}: selectors list must be non-empty")

        for sel in selectors:
            path = str(sel["path"])
            expected = str(sel["expected"])
            must_contain = sel.get("loop_must_contain")
            try:
                actual = _canonical_str(resolve_selector(payload, path))
            except KeyError as exc:
                errors.append(f"{entry_id}: {exc}")
                continue
            checked_selectors += 1
            if actual != expected:
                errors.append(f"{entry_id}.{path}: expected {expected!r}, got {actual!r}")
            if not must_contain:
                errors.append(f"{entry_id}.{path}: missing 'loop_must_contain' binding")
            elif row_line is not None and must_contain not in row_line:
                errors.append(f"{entry_id}: {row_id} missing bound token {must_contain!r}")

        args = []
        ok_render = True
        for arg_path in entry.get("render_args") or []:
            try:
                args.append(_canonical_str(resolve_selector(payload, str(arg_path))))
            except KeyError as exc:
                errors.append(f"{entry_id} render: {exc}")
                ok_render = False
        if ok_render and entry.get("render_template"):
            rendered_snippets.append(str(entry["render_template"]).format(*args))

    if checked_selectors == 0:
        errors.append("Zero selectors checked; pilot requires >= 1 verified selector")

    return {
        "status": "PASS" if not errors else "FAIL",
        "entries_checked": len(entries),
        "selectors_checked": checked_selectors,
        "rendered": rendered_snippets,
        "errors": errors,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Render & verify L5/L8 evidence selectors against docs/LOOP.md.")
    parser.add_argument("--check", action="store_true", help="Exit non-zero if any selector or LOOP row drifted.")
    parser.add_argument("--selectors", type=Path, default=DEFAULT_SELECTORS)
    parser.add_argument("--loop", type=Path, default=DEFAULT_LOOP)
    args = parser.parse_args(argv)

    res = render_and_check(repo_root=REPO_ROOT, selectors_path=args.selectors, loop_path=args.loop)
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
