#!/usr/bin/env python3
"""-B -O-safe citation, Lean receipt, empirical receipt SHA-256, and EN/ZH parity verifier for Row AF3.

Zero bare `assert` statements and zero literal home paths.
Compatible with `papers/verify_collection.py --gate` and `--strict-lines`.
Supports both pre-L2-seal `[AF3_PENDING_INTEGRATION]` planned anchors and post-L2-seal promoted `anchors`.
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
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from papers.paperkit import lean as paperkit_lean  # noqa: E402
from papers.paperkit import receipts as paperkit_receipts  # noqa: E402

PAPER_EN = HERE / "paper-en.md"
PAPER_ZH = HERE / "paper-zh.md"
CITATIONS_PATH = HERE / "citations.json"
PAPER_JSON = HERE / "paper.json"

EXPECTED_TOOLCHAIN = paperkit_lean.EXPECTED_TOOLCHAIN
FORBIDDEN_LEAN_TOKENS_RE = paperkit_lean.FORBIDDEN_TOKENS_RE
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Verification check failed")


sha256_file = paperkit_lean.sha256_file


def extract_headings(text: str) -> list[tuple[int, str]]:
    headings: list[tuple[int, str]] = []
    in_fence = False
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        m = HEADING_RE.match(line)
        if m:
            headings.append((len(m.group(1)), m.group(2)))
    return headings


def verify(gate_mode: bool) -> dict[str, object]:
    for req_path in (PAPER_EN, PAPER_ZH, CITATIONS_PATH, PAPER_JSON):
        require(req_path.is_file(), f"Missing required file: {req_path}")

    home_needle = "/" + "Users/"
    for p in (PAPER_EN, PAPER_ZH, CITATIONS_PATH, PAPER_JSON, Path(__file__)):
        require(home_needle not in p.read_text(encoding="utf-8"), f"Home path literal leaked in {p.name}")

    pmeta = json.loads(PAPER_JSON.read_text(encoding="utf-8"))
    require("series_number" not in pmeta and "id" not in pmeta, "paper.json must omit series_number and id")

    en_text = PAPER_EN.read_text(encoding="utf-8")
    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    manifest = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(manifest.get("toolchain") == EXPECTED_TOOLCHAIN, "Toolchain mismatch in citations.json")
    require(
        manifest.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "citations.json must enforce NEVER_CERTIFIED_BY_FINITE_LOGS",
    )

    for label, text in (("paper-en.md", en_text), ("paper-zh.md", zh_text)):
        require("NEVER_CERTIFIED_BY_FINITE_LOGS" in text, f"{label} missing NEVER_CERTIFIED_BY_FINITE_LOGS")
        require("独 ⊭" in text, f"{label} missing Is-Ought firewall (独 ⊭)")
        require("验 ⊭" in text, f"{label} missing Model-World firewall (验 ⊭)")

    # 1. Verify Lean receipts and all sealed anchors
    lean_receipts_meta = manifest.get("lean_receipts", {})
    require(len(lean_receipts_meta) >= 11, "Expected >=11 Lean receipts")
    receipt_decls: dict[str, dict[str, list[str]]] = {}
    for rkey, rmeta in lean_receipts_meta.items():
        rpath = REPO_ROOT / rmeta["path"]
        require(rpath.is_file(), f"Missing Lean receipt: {rmeta['path']}")
        actual_sha = sha256_file(rpath)
        require(
            actual_sha == rmeta["sha256"],
            f"SHA-256 mismatch on Lean receipt {rmeta['path']}: got {actual_sha}, expected {rmeta['sha256']}",
        )
        errs: list[str] = []
        _rdata, raw_map = paperkit_receipts.load_receipt(
            rmeta["path"],
            repo_root=REPO_ROOT,
            lean_root=LEAN_ROOT,
            expected_sha256=rmeta["sha256"],
            expected_toolchain=EXPECTED_TOOLCHAIN,
            check_sources=True,
            errors=errs,
            label=rkey,
        )
        require(not errs and raw_map is not None, f"Receipt load failed for {rkey}: {errs}")
        decls = {name: axs for name, (_kind, axs) in raw_map.items()}
        for dname, axs in decls.items():
            require("sorryAx" not in axs, f"sorryAx found on {dname} in {rmeta['path']}")
        receipt_decls[rkey] = decls

    anchors = manifest.get("anchors", [])
    require(len(anchors) >= 49, "Expected >=49 anchored Lean declarations")
    checked_files: dict[str, list[str]] = {}
    notices: list[str] = []

    for anchor in anchors:
        aid = anchor["id"]
        rkey = anchor["receipt_key"]
        kind = anchor["kind"]
        full_name = anchor["full_name"]
        short_name = full_name.split(".")[-1]
        rel_file = anchor["file"]
        line_no = int(anchor["line"])
        exp_axioms = sorted(str(a) for a in anchor["axioms"])

        require(f"[{aid}]" in en_text, f"paper-en.md missing citation anchor [{aid}]")
        require(f"[{aid}]" in zh_text, f"paper-zh.md missing citation anchor [{aid}]")
        require(re.search(rf"\b{re.escape(short_name)}\b", en_text) is not None, f"Theorem {short_name} missing from paper-en.md")
        require(re.search(rf"\b{re.escape(short_name)}\b", zh_text) is not None, f"Theorem {short_name} missing from paper-zh.md")

        decls = receipt_decls.get(rkey)
        require(decls is not None and full_name in decls, f"{full_name} missing in Lean receipt {rkey}")
        got_axioms = sorted(decls[full_name])
        require("sorryAx" not in got_axioms, f"sorryAx found on {full_name}")
        if gate_mode:
            extra = set(got_axioms) - set(exp_axioms)
            require(not extra, f"Axiom regression on {full_name}: got={got_axioms}, expected<={exp_axioms}")
        else:
            require(got_axioms == exp_axioms, f"Axiom mismatch on {full_name}: got={got_axioms}, expected={exp_axioms}")

        fpath = REPO_ROOT / rel_file
        require(fpath.is_file(), f"Missing Lean file {rel_file}")
        if rel_file not in checked_files:
            raw = fpath.read_text(encoding="utf-8")
            stripped = paperkit_lean.mask(raw, mask_strings=True)
            m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(stripped)
            require(m_bad is None, f"Forbidden Lean token `{m_bad.group(1) if m_bad else ''}` in {rel_file}")
            checked_files[rel_file] = raw.splitlines()

        lines = checked_files[rel_file]
        parts = full_name.split(".")
        cand_names = [".".join(parts[i:]) for i in range(len(parts))]
        cand_alt = "|".join(re.escape(c) for c in cand_names)
        pat = re.compile(
            rf"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?{re.escape(kind)}\s+"
            rf"(?:_root_\.)?(?:{cand_alt})(?:[\s:({{\[]|$)"
        )
        if not (1 <= line_no <= len(lines) and pat.match(lines[line_no - 1].strip())):
            found = [i for i, ln in enumerate(lines, 1) if pat.match(ln.strip())]
            require(bool(found), f"Declaration {full_name} ({kind}) not found in {rel_file}")
            if not gate_mode:
                raise ValueError(f"Line shift for {full_name} in {rel_file}: manifest={line_no}, disk={found}")
            notices.append(f"Line shift on {full_name} in {rel_file}: {line_no} -> {found}")

    # 2. Verify pending AF3 anchors (if not yet promoted to anchors)
    pending_anchors = manifest.get("pending_af3_anchors", [])
    for pentry in pending_anchors:
        pid = pentry["id"]
        short_name = pentry["planned_short_name"]
        require(pentry.get("status") == "AF3_PENDING_INTEGRATION", f"Pending entry {pid} must carry AF3_PENDING_INTEGRATION status")
        require(f"[{pid}]" in en_text, f"paper-en.md missing pending anchor [{pid}]")
        require(f"[{pid}]" in zh_text, f"paper-zh.md missing pending anchor [{pid}]")
        require(re.search(rf"\b{re.escape(short_name)}\b", en_text) is not None, f"Pending theorem {short_name} missing from paper-en.md")
        require(re.search(rf"\b{re.escape(short_name)}\b", zh_text) is not None, f"Pending theorem {short_name} missing from paper-zh.md")

    # 3. Verify EN/ZH heading-level parity
    en_headings = extract_headings(en_text)
    zh_headings = extract_headings(zh_text)
    require(len(en_headings) > 0, "No headings found in paper-en.md")
    require(
        [lvl for lvl, _ in en_headings] == [lvl for lvl, _ in zh_headings],
        f"EN/ZH heading mismatch: en={[l for l, _ in en_headings]} vs zh={[l for l, _ in zh_headings]}",
    )

    # 4. Verify empirical summary receipts SHA-256
    emp_receipts = manifest.get("empirical_receipts", {})
    require(len(emp_receipts) >= 12, "Expected >=12 empirical summary receipts")
    for erel, expected_sha in emp_receipts.items():
        epath = REPO_ROOT / erel
        require(epath.is_file(), f"Missing empirical receipt: {erel}")
        actual_sha = sha256_file(epath)
        require(
            actual_sha == expected_sha,
            f"SHA-256 mismatch on empirical receipt {erel}: got {actual_sha}, expected {expected_sha}",
        )

    return {
        "status": "passed",
        "paper": "unified-theory-of-compositional-alignment",
        "row": "AF3",
        "mode": "gate" if gate_mode else "strict-lines",
        "citations_verified": len(anchors),
        "pending_af3_anchors": len(pending_anchors),
        "lean_receipts_verified": len(lean_receipts_meta),
        "empirical_receipts_verified": len(emp_receipts),
        "headings_matched": len(en_headings),
        "notices": notices,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Row AF3 Grand Subtraction Master Treatise citations & receipts.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--gate", action="store_true", help="Refactor-resilient gate mode (default).")
    mode.add_argument("--strict-lines", action="store_true", help="Require exact manifest line numbers.")
    args = parser.parse_args(argv)
    gate_mode = not args.strict_lines
    payload = verify(gate_mode)
    print(json.dumps(payload, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
