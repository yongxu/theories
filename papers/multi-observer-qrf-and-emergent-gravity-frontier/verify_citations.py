#!/usr/bin/env python3
"""-O-safe multi-receipt Lean citation & EN/ZH parity verifier for PF1-PF2 Frontier Paper.

Zero bare `assert` statements and zero literal home paths.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from papers.paperkit import citations as paperkit_citations  # noqa: E402
from papers.paperkit import lean as paperkit_lean  # noqa: E402
from papers.paperkit import receipts as paperkit_receipts  # noqa: E402

LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
CITATIONS_PATH = HERE / "citations.json"
PAPER_EN = HERE / "paper-en.md"
PAPER_ZH = HERE / "paper-zh.md"
README_PATH = HERE / "README.md"
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PF2 FRONTIER PAPER VERIFICATION FAILURE: {msg}")


def extract_headings(text: str) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    in_fence = False
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("```") or s.startswith("~~~"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        m = HEADING_RE.match(line)
        if m:
            out.append((len(m.group(1)), m.group(2)))
    return out


def verify_manuscript_citations(text: str, label: str, anchors: list[dict]) -> None:
    for a in anchors:
        cid = str(a["id"])
        full_name = str(a["full_name"])
        short_name = full_name.split(".")[-1]
        require(
            f"`{cid}`" in text or f"[{cid}]" in text or f"| {cid} |" in text,
            f"[{label}] Missing anchor ID {cid!r}",
        )
        require(short_name in text, f"[{label}] Missing theorem symbol {short_name!r} for {cid}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Verify PF1-PF2 Frontier Paper Lean citations and EN/ZH parity."
    )
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--gate", action="store_true", help="Refactor-resilient gate mode.")
    mode.add_argument("--strict-lines", action="store_true", help="Require exact manifest line numbers.")
    args = ap.parse_args(argv)
    gate_mode = args.gate and not args.strict_lines

    require(CITATIONS_PATH.is_file(), f"Missing {CITATIONS_PATH}")
    require(PAPER_EN.is_file(), f"Missing {PAPER_EN}")
    require(PAPER_ZH.is_file(), f"Missing {PAPER_ZH}")
    require(README_PATH.is_file(), f"Missing {README_PATH}")

    manifest = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    rec_map = manifest.get("receipts", {})
    anchors_raw = manifest.get("anchors", [])
    require(isinstance(rec_map, dict) and len(rec_map) >= 4, "Expected >= 4 receipts in PF2 manifest")
    require(isinstance(anchors_raw, list) and len(anchors_raw) >= 24, "Expected >= 24 anchors in PF2 manifest")

    errors: list[str] = []
    receipt_cache: dict[str, dict[str, tuple[str, list[str]]]] = {}
    for key, info in rec_map.items():
        rrel = str(info["receipt_file"])
        rsha = str(info["receipt_sha256"])
        _data, dmap = paperkit_receipts.load_receipt(
            rrel,
            repo_root=REPO_ROOT,
            lean_root=LEAN_ROOT,
            expected_sha256=rsha,
            expected_toolchain=paperkit_lean.EXPECTED_TOOLCHAIN,
            check_sources=True,
            errors=errors,
            label=f"PF2:{key}",
        )
        if dmap is not None:
            receipt_cache[rrel] = dmap

    anchors = paperkit_citations.from_anchors(manifest)
    res = paperkit_citations.verify_anchors(
        anchors,
        gate_mode=gate_mode,
        repo_root=REPO_ROOT,
        lean_root=LEAN_ROOT,
        label="PF2",
        receipt_cache=receipt_cache,
    )
    errors.extend(res["errors"])
    require(not errors, "; ".join(errors))

    en_text = PAPER_EN.read_text(encoding="utf-8")
    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    en_h = extract_headings(en_text)
    zh_h = extract_headings(zh_text)
    require(len(en_h) == len(zh_h), f"EN/ZH heading count mismatch: {len(en_h)} != {len(zh_h)}")
    for idx, ((el, _), (zl, _)) in enumerate(zip(en_h, zh_h), 1):
        require(el == zl, f"EN/ZH heading level mismatch at #{idx}: h{el} != h{zl}")

    verify_manuscript_citations(en_text, "paper-en.md", anchors_raw)
    verify_manuscript_citations(zh_text, "paper-zh.md", anchors_raw)

    payload = {
        "status": "passed",
        "paper": "PF2-Frontier",
        "citations_verified": int(res["citations_verified"]),
        "total": int(res["total"]),
        "receipts_verified": len(rec_map),
        "headings_matched": len(en_h),
        "notices": res["notices"],
    }
    print(json.dumps(payload, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
