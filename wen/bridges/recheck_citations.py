"""Revisit two public Lean citations at their original coordinates.

Default: verify the shipped pair of Git snapshots. --live emits a claim about
the working tree. --excerpts [quote|transfer] prints only verified headers
from that tree, exiting 1 if any requested citation was withheld. The Mirror
reader checks source headers, not bodies, elaboration, or proof validity.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from mirror.second_checker import extract_lean_declaration_statement_sha256 as header  # noqa: E402
from wen.bridges.replay_review import show  # noqa: E402

BEFORE, AFTER = "44091d2067", "b208cd78fa"
OUTPUT = ROOT / "wen/web/use-citations.json"
# The fourth field is a bounded lookup hint. It may never supply an excerpt.
CITATIONS = {
    "quote": ("Dao.Core.WenSemantics.SituationOperator.QuoteSeam.wellStratified",
              "formal/Dao/Core/WenSemantics/SituationOperator.lean", 129,
              "formal/Dao/Core/Structure/Carrier.lean"),
    "transfer": ("Dao.Core.Communication.CrossModelTransfer.groundingIffUniversalTransfer",
                 "formal/Dao/Core/Communication/CrossModelTransfer.lean", 209, None),
}
CONTEXT = {
    "question": "接手人还能在原文件的原行找到所引声明吗？",
    "observer": "准备沿用旧引文的人",
    "scope": "沿用 44091d2067 的两处引文。按全名、原路径、起始行与声明头核对。"
             "只查原文件和已知迁入文件。声明头相同不保证定义体、证明或含义相同。",
}
OUTCOME = "旧位置仍能定位到声明"


def check(key, directory, read):
    """Read each file once. The decision and excerpt use the same bytes."""
    name, path, number, hint = CITATIONS[key]
    snapshot = directory / "source.lean"
    old = show(BEFORE, path)
    snapshot.write_bytes(old)
    prior = header(snapshot, name)
    if prior["start_line"] != number:
        raise ValueError(f"{BEFORE} 原引文与声明不符，{path}:{number}")
    label = f"{path}:{number} · {name.rsplit('.', 1)[-1]}"
    before = {"id": key, "label": label, "values": {"header": True, "file": True}, "answer": True}
    values = {"header": None, "file": None}
    current = {**before, "values": values, "answer": None}
    held = f"暂缓 · {label}\n"
    # No unrestricted search for another declaration with the same short name.
    try:
        data = read(path)
        values["file"] = old == data
        snapshot.write_bytes(data)
        try:
            found = header(snapshot, name)
            location = path
        except ValueError as exc:
            if not str(exc).startswith(f"Declaration {name!r} not found in "):
                return before, current, held + "无法唯一核定原文件中的声明头。"
            current["answer"] = False
            if not hint:
                return before, current, held + "原文件未找到此全名。"
            snapshot.write_bytes(read(hint))
            found = header(snapshot, name)
            location = hint
    except (OSError, ValueError):
        return before, current, held + "原件缺失或无法核定声明头，请重新查证。"

    values["header"] = prior["header_text"] == found["header_text"]
    start = found["start_line"]
    if location != path or start != number:
        current["answer"] = False
        return before, current, held + f"原位置失效。候选 {location}:{start} 需另行复核。"
    if not values["header"]:
        current["answer"] = False
        return before, current, held + "全名和位置相同，声明头已变。"
    current["answer"] = True
    return before, current, f"原位 · {label}\n{found['header_text']}"


def claim(results):
    def table(which):
        return {**CONTEXT, "columns": [{"id": "header", "label": "声明头未变"},
                                       {"id": "file", "label": "原文件未变"}],
                "visible": ["header"], "rows": [result[which] for result in results]}

    return {"schema": "wen-claim-v1", "sentence": f"只要「声明头未变」，就「{OUTCOME}」。",
            "meaning": OUTCOME, "binding": {**CONTEXT, "columns": ["header"], "action": None},
            "bundle": {"schema": "dao-reading-v1", "before": table(0), "current": table(1)}}


def main(args=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--live", action="store_true", help="用工作树原件生成单句文件")
    mode.add_argument("--excerpts", nargs="*", metavar="ID",
                        help="只摘录工作树中仍有效的声明头，默认两处，或选 quote、transfer")
    opts = parser.parse_args(args)
    keys = opts.excerpts or list(CITATIONS)
    if len(set(keys)) != len(keys) or any(k not in CITATIONS for k in keys):
        parser.error("请选 quote 或 transfer，各写一次。")
    live = opts.live or opts.excerpts is not None

    def read(path):
        return (ROOT / path).read_bytes() if live else show(AFTER, path)

    try:
        with tempfile.TemporaryDirectory() as tmp:
            results = [check(key, Path(tmp), read) for key in keys]
        if opts.excerpts is not None:
            print("\n\n".join(text for _, _, text in results))
            return int(any(current["answer"] is not True for _, current, _ in results))
        wire = json.dumps(claim(results), ensure_ascii=False, indent=2) + "\n"
        if live:
            sys.stdout.write(wire)
        elif OUTPUT.read_bytes() != wire.encode("utf-8"):
            raise ValueError(f"请核对 {OUTPUT.name} 与 {BEFORE}、{AFTER} 的引文。")
        else:
            print(f"{BEFORE} → {AFTER} 两处旧引文均已复算，与交接样例一致。")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
