#!/usr/bin/env python3
"""Run the committed 读出判 export and FiniteReading on a dao-reading-v1 handoff.

Send Lean the known rows and the current readings in the old column order.
No user text becomes source code. This check neither regenerates the export
nor writes a receipt.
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
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mirror.reading import evaluate, load_bundle, project  # noqa: E402
from wen.bridges import verify_bridges as bridges  # noqa: E402

SIDES = ("before", "current")
LAW = "reads_off_iff_fibers"
BRIDGE = "ReadsOffIffFibers"
Object = dict[str, Any]


def check_dao(formal: Path, toolchain: str, *, build: bool = False) -> None:
    """Build only on explicit request. Check content even for cloned worktrees."""
    roots = set()
    for src in (bridges.HERE / "Common.lean", bridges.HERE / f"{BRIDGE}.lean",
                bridges.REPO / "wen/proofs/ReadingFromWen.lean"):
        roots.update(bridges.DAO_IMPORT.findall(src.read_text(encoding="utf-8")))
    if not roots:
        raise ValueError("no Dao import targets found")
    local = formal.resolve() == (bridges.REPO / "formal").resolve()
    if build:
        if not local:
            raise ValueError("--build requires this worktree's formal/ directory")
        if subprocess.run(["./lakew", "build", *sorted(roots)], cwd=formal, stdout=sys.stderr).returncode:
            raise ValueError("the focused Dao build failed")
    bridges.check_lake_packages(formal)
    if not local:
        bridges.check_dao_fresh(formal, bridges.dao_closure(formal, roots))
    cmd = ["lake", "+" + toolchain, "--no-build", "--no-cache", "--rehash", "build", *sorted(roots)]
    if subprocess.run(cmd, cwd=formal, stdout=sys.stderr).returncode:
        raise ValueError("missing or stale Dao outputs. Retry with --build or run in formal/ ./lakew build "
                         + " ".join(sorted(roots)))


def check_bridge(formal: Path, toolchain: str, root: Path, reports: Path) -> Object:
    """Compile just this bridge and check its export against the committed ledger."""
    pkg = root / "WenBridges"
    (pkg / "Export").mkdir(parents=True)
    export = pkg / "Export/NativeCorpus.lean"
    shutil.copyfile(bridges.EXPORT, export)
    digest = bridges.sha256(export)
    ledger = json.loads(bridges.LEDGER.read_text(encoding="utf-8"))
    records = [rec for rec in ledger["bridges"] if rec["id"] == LAW]
    if (len(records) != 1 or digest != ledger["export"]["sha256"]
            or digest != records[0]["export_sha256"]):
        raise ValueError("the Wen export differs from the bridge ledger")
    expected = records[0]
    bridges.lean(formal, toolchain, root, "WenBridges.Export.NativeCorpus", reports)
    for name in (bridges.COMMON, BRIDGE):
        shutil.copyfile(bridges.HERE / f"{name}.lean", pkg / f"{name}.lean")
        out = bridges.lean(formal, toolchain, root, "WenBridges." + name, reports)
    if f"bridge {LAW}: guard passed" not in out:
        raise ValueError("missing 读出判 bridge guard")
    clean = bridges.check_axiom_lines(BRIDGE, out)
    rec = json.loads((reports / f"{LAW}.json").read_text(encoding="utf-8"))
    if (rec["id"] != LAW or len(clean) != expected["print_axioms_clean"]
            or any(rec[k] != expected[k] for k in ("wen", "bridge_theorems", "axioms"))):
        raise ValueError("unexpected 读出判 bridge report")
    bridges.check_exported_as(rec, export.read_text(encoding="utf-8"))
    bridges.check_wen_source(rec)
    return {"export": rec["wen"]["exported_as"], "export_sha256": digest,
            "regenerated": False, "usage_agrees": rec["usage_cross_check"]["agree"],
            "source_freshness": "未核对当前 .wenz 能否生成同一份导出。可另行运行 "
                                "python3 -B wen/bridges/verify_bridges.py --check --require-fresh",
            "dependencies": "静态检查证明与程序的依赖关系。运行时证明会被擦除。"}


def same_json(left: Any, right: Any) -> bool:
    # Python treats 0 and False as equal. The Lean wire format does not.
    return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)


def check_table(snapshot: Object, result: Object, mirror: Object) -> Object:
    """Check the full projection and either side's witness, allowing multiple valid pairs."""
    # Derive this from the original table, independently of Mirror's project().
    rows = []
    for raw in snapshot["rows"]:
        values = [raw["values"][col] for col in snapshot["visible"]]
        if raw["answer"] is not None and None not in values:
            rows.append({"id": raw["id"], "seen": values, "answer": raw["answer"]})
    if (not isinstance(result, dict) or set(result) != {"rows", "witness", "answers"}
            or not same_json(result["rows"], rows)):
        raise ValueError("Lean did not return the exact projected rows")
    by_id = {r["id"]: r for r in rows}
    unresolved = [r["id"] for r in snapshot["rows"] if r["id"] not in by_id]
    kind = "split" if result["witness"] is not None else "pending" if unresolved else "rule"
    if mirror["kind"] != kind or mirror["unresolved"] != unresolved:
        raise ValueError("Lean and Mirror disagree on the result or the unresolved rows")
    rule = []
    if kind == "split":
        if result["answers"] is not None:
            raise ValueError("unexpected reader on conflicting rows")
        for pair in (result["witness"], mirror["witness"]):
            if (not isinstance(pair, list) or len(pair) != 2
                    or not all(isinstance(key, str) and key in by_id for key in pair)):
                raise ValueError("split witness outside the known rows")
            yes, no = (by_id[key] for key in pair)
            if yes["seen"] != no["seen"] or not yes["answer"] or no["answer"]:
                raise ValueError("split witness is not a same-record yes/no pair")
    else:
        if mirror["witness"] is not None or not same_json(result["answers"], [r["answer"] for r in rows]):
            raise ValueError("Lean reader failed to reproduce the known answers")
        lookup = {}
        for r in rows:
            key = tuple(r["seen"])
            if kind == "rule" and key not in lookup:
                rule.append({"seen": r["seen"], "answer": r["answer"]})
            if lookup.setdefault(key, r["answer"]) != r["answer"]:
                raise ValueError("conflict in rows reported as readable")
    if not same_json(rule, mirror["rule"]):
        raise ValueError("Mirror rule differs from the known rows in first-occurrence order")
    return {**{k: snapshot[k] for k in ("question", "observer", "scope", "visible")},
            "kind": kind, "known": len(rows), "total": len(snapshot["rows"]),
            "unresolved": unresolved, "rows": rows, "witness": result["witness"],
            "answers": result["answers"] if kind == "rule" else None,
            "refuted_by": "WenBridges.ReadsOffIffFibers.daoFromWen" if kind == "split" else None}


def check_replay(bundle: Object, old: Object, lean: list[Object], mirror: list[Object]) -> list[Object]:
    """Independently check the old reader on all current rows, even those without labels."""
    before, current = bundle["before"], bundle["current"]
    expected_lean, expected_mirror = [], []
    if old["kind"] == "rule":
        lookup = {tuple(r["seen"]): answer for r, answer in zip(old["rows"], old["answers"], strict=True)}
        labels = {c["id"]: c["label"] for c in current["columns"]}
        changed = (before["observer"] != current["observer"] or before["question"] != current["question"]
                   or any(c["id"] in before["visible"] and labels.get(c["id"], c["label"]) != c["label"]
                          for c in before["columns"]))
        for row in current["rows"]:
            seen = [row["values"].get(col) for col in before["visible"]]
            output = lookup.get(tuple(seen))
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
            expected_lean.append({"id": row["id"], "seen": seen, "output": output})
            expected_mirror.append({"id": row["id"], "output": output, "status": status})
    if not same_json(lean, expected_lean) or not same_json(mirror, expected_mirror):
        raise ValueError("replay differs from the original reader on the current rows")
    return expected_mirror


def replay(bundle: Object, formal: Path, *, build: bool = False) -> Object:
    toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    check_dao(formal, toolchain, build=build)
    mirror = evaluate(bundle)
    with tempfile.TemporaryDirectory(prefix="wen-reading-") as tmp:
        root = Path(tmp)
        reports = root / "reports"
        reports.mkdir()
        bridge = check_bridge(formal, toolchain, root, reports)
        src, dest = root / "input.json", root / "result.json"
        jobs = [{"rows": project(bundle[k]), "queries": []} for k in SIDES]
        before = bundle["before"]
        if len(jobs[0]["rows"]) == len(before["rows"]):
            jobs[0]["queries"] = [
                {"id": r["id"], "seen": [r["values"].get(col) for col in before["visible"]]}
                for r in bundle["current"]["rows"]]
        src.write_text(json.dumps(jobs), encoding="utf-8")
        bridges.check_reading_example(formal, toolchain, root, reports, run_args=(src, dest))
        result = json.loads(dest.read_text(encoding="utf-8"))
    if not isinstance(result, list) or len(result) != 2 or not all(isinstance(r, dict) for r in result):
        raise ValueError("expected both tables from Lean")
    outputs = result[0].pop("replay")
    if result[1].pop("replay") != []:
        raise ValueError("unexpected replay from the current table")
    checked = {k: check_table(bundle[k], r, mirror[k]) for k, r in zip(SIDES, result, strict=True)}
    return {"scope": "Lean 对已知行的投影求解，并按原列重放旧读法。原问的解释、JSON 解析、"
                     "投影转换和重放状态的判定未形式化。",
            "bridge": bridge, **checked,
            "replay": check_replay(bundle, checked["before"], outputs, mirror["replay"])}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-json", required=True, type=Path)
    parser.add_argument("--formal-dir")
    parser.add_argument("--build", action="store_true", help="build just the required Dao modules in this worktree")
    args = parser.parse_args()
    if args.build:
        formal = bridges.REPO / "formal"
        if args.formal_dir and Path(args.formal_dir).resolve() != formal.resolve():
            parser.error("--build cannot use --formal-dir outside this worktree")
    else:
        formal = bridges.find_formal(args.formal_dir)
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        with redirect_stdout(sys.stderr):
            result = replay(load_bundle(args.input_json), formal, build=args.build)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
