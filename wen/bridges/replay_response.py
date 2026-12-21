#!/usr/bin/env python3
"""Replay both complete dao-response-v1 tables with FiniteResponse.ask.

Send only IDs, visible readings and the Boolean matrix as data. Neither
the original question nor a Wen export is part of the Lean calculation.
"""

from __future__ import annotations

import argparse
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mirror.response import Object, evaluate, load_bundle  # noqa: E402
from wen.bridges import verify_bridges as bridges  # noqa: E402
from wen.bridges.replay_reading import same_json  # noqa: E402

SIDES = ("before", "current")
SOURCE = bridges.REPO / "wen/proofs/ResponseReplay.lean"
LOCAL = bridges.REPO / "formal"


def project(snapshot: Object, side: str) -> Object:
    """Reject incomplete projections even when a known obstruction already exists."""
    menu = [a["id"] for a in snapshot["actions"]]
    rows = []
    for row in snapshot["rows"]:
        for field, keys in (("values", snapshot["visible"]), ("ok", menu)):
            for key in keys:
                if row[field][key] is None:
                    raise ValueError(f"{side}.{row['id']}.{field}.{key} 待补。Lean 只重放可见读数与行动表已填全的两版。")
        rows.append({"id": row["id"], "seen": [row["values"][k] for k in snapshot["visible"]],
                     "ok": [[a, row["ok"][a]] for a in menu]})
    return {"menu": menu, "rows": rows}


def run_lean(jobs: list[Object], formal: Path, *, build: bool) -> list[Object]:
    """Reuse checked outputs by default. Only build this worktree's import on request."""
    targets = bridges.DAO_IMPORT.findall(SOURCE.read_text(encoding="utf-8"))
    if targets != ["Dao.Core.Kernel.FiniteResponse"]:
        raise ValueError("unexpected Dao imports in ResponseReplay")
    if build:
        if formal.resolve() != LOCAL.resolve():
            raise ValueError("--build requires this worktree's formal/ directory")
        if subprocess.run(["./lakew", "build", *targets], cwd=formal, stdout=sys.stderr).returncode:
            raise ValueError("the focused Dao build failed")
    bridges.check_lake_packages(formal)
    if formal.resolve() != LOCAL.resolve():
        bridges.check_dao_fresh(formal, bridges.dao_closure(formal, targets))
    toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    command = ["lake", "+" + toolchain, "--no-build", "--no-cache", "--rehash", "build", *targets]
    if subprocess.run(command, cwd=formal, stdout=sys.stderr).returncode:
        raise ValueError("missing or stale Dao outputs. Retry with --build")
    with tempfile.TemporaryDirectory(prefix="wen-response-") as tmp:
        root = Path(tmp)
        shutil.copyfile(SOURCE, root / SOURCE.name)
        src, dest = root / "jobs.json", root / "result.json"
        src.write_text(json.dumps(jobs), encoding="utf-8")
        bridges.lean(formal, toolchain, root, SOURCE.stem, root, run_args=(src, dest))
        return json.loads(dest.read_text(encoding="utf-8"))


def check_table(snapshot: Object, lean: Object, mirror: Object) -> Object:
    """Allow different picks and repeated witnesses, checking each against the source."""
    menu = [a["id"] for a in snapshot["actions"]]
    job = lean["job"]
    if job["menu"] != menu:
        raise ValueError("Lean menu differs from the original")
    groups = {}
    ok = {}
    for row, echo in zip(snapshot["rows"], job["rows"], strict=True):
        seen = tuple(row["values"][k] for k in snapshot["visible"])
        key = row["id"]
        if (echo["id"] != key or not same_json(echo["seen"], seen)
                or not same_json(echo["ok"], [(a, row["ok"][a]) for a in menu])):
            raise ValueError("Lean projection differs from the original rows")
        groups.setdefault(seen, []).append(key)
        ok[key] = row["ok"]

    cells, expected = [], []
    for (seen, rows), reply in zip(groups.items(), lean["cells"], strict=True):
        lower = [a for a in menu if all(ok[r][a] for r in rows)]
        if (not isinstance(reply, dict) or not same_json(reply["seen"], seen)
                or reply["lower"] != lower):
            raise ValueError("Lean singleton queries disagree on an occupied reading")
        pick, witness = reply["pick"], reply["obstruction"]
        if lower:
            if pick not in lower or witness != []:
                raise ValueError("invalid Lean common action")
        elif (pick is not None or not isinstance(witness, list) or len(witness) > len(menu)
              or any(r not in rows for r in witness)
              or any(all(ok[r][a] for r in witness) for a in menu)):
            raise ValueError("invalid Lean obstruction")
        cell = {"seen": list(seen), "rows": rows, "lower": lower}
        cells.append({**cell, "action": lower[0] if lower else None,
                      "leanPick": pick, "obstruction": witness})
        rejects = [{"action": a, "row": next(r for r in rows if not ok[r][a])}
                   for a in menu if a not in lower]
        expected.append({**cell, "upper": lower, "missing": [], "rejects": rejects})

    kind = "rule" if all(c["lower"] for c in cells) else "blocked"
    no_action = [r for r in ok if not any(ok[r].values())]
    if not same_json(mirror, {"kind": kind, "cells": expected, "unresolved": [], "noAction": no_action}):
        raise ValueError("Mirror differs on the complete table")
    return {**{k: snapshot[k] for k in ("question", "observer", "scope", "visible")},
            "kind": kind, "cells": cells}


def replay(bundle: Object, formal: Path, *, build: bool = False) -> Object:
    mirror = evaluate(bundle)
    jobs = [project(bundle[k], k) for k in SIDES]
    lean = run_lean(jobs, formal, build=build)
    if not isinstance(lean, list) or len(lean) != 2:
        raise ValueError("expected both tables from Lean")
    checked = {k: check_table(bundle[k], result, mirror[k]) for k, result in zip(SIDES, lean, strict=True)}
    return {"scope": "Lean 分别重算两版所列情形的共同动作或阻碍。action 按菜单取首项，leanPick 可取任一共同动作。"
                     "只核对表内投影，未证明题意、数据转换、跨版重放或《文》导出。", **checked}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-json", required=True, type=Path)
    parser.add_argument("--formal-dir")
    parser.add_argument("--build", action="store_true", help="build FiniteResponse in this worktree")
    args = parser.parse_args()
    formal = LOCAL if args.build and not args.formal_dir else bridges.find_formal(args.formal_dir)
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        with redirect_stdout(sys.stderr):
            result = replay(load_bundle(args.input_json), formal, build=args.build)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
