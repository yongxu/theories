#!/usr/bin/env python3
"""-B -O-safe citation, exact #L anchor, Lean receipt SHA-256, broken-link,
and EN/ZH heading-parity verifier for Row SD7.

Zero bare `assert` statements and zero literal home paths.
Compatible with `papers/verify_collection.py --gate` and `--strict-lines`.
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

from papers.paperkit import lean as paperkit_lean  # noqa: E402
from papers.paperkit import receipts as paperkit_receipts  # noqa: E402

PAPER_EN = HERE / "paper-en.md"
PAPER_ZH = HERE / "paper-zh.md"
PAPER_README = HERE / "README.md"
TOPIC_EN = REPO_ROOT / "theories/becoming/topics/RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.md"
TOPIC_ZH = REPO_ROOT / "theories/becoming/topics/RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.zh.md"
CITATIONS_PATH = HERE / "citations.json"
PAPER_JSON = HERE / "paper.json"

EXPECTED_TOOLCHAIN = paperkit_lean.EXPECTED_TOOLCHAIN
FORBIDDEN_LEAN_TOKENS_RE = paperkit_lean.FORBIDDEN_TOKENS_RE
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#?\s]+)(?:#([^)\s]+))?\)")
LINE_HASH_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "SD7 verification check failed")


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


def check_markdown_links(md_path: Path, line_cache: dict[Path, list[str]], gate_mode: bool, notices: list[str]) -> int:
    text = md_path.read_text(encoding="utf-8")
    checked = 0
    for m in MD_LINK_RE.finditer(text):
        raw_target = m.group(1)
        frag = m.group(2)
        if "://" in raw_target or raw_target.startswith("mailto:"):
            continue
        target = (md_path.parent / raw_target).resolve()
        require(target.exists(), f"Broken relative link in {md_path.relative_to(REPO_ROOT)}: {raw_target}")
        checked += 1
        if frag and target.is_file() and target.suffix == ".lean":
            lm = LINE_HASH_RE.match(frag)
            if lm:
                start_ln = int(lm.group(1))
                end_ln = int(lm.group(2) or start_ln)
                if target not in line_cache:
                    line_cache[target] = target.read_text(encoding="utf-8").splitlines()
                total_lines = len(line_cache[target])
                if not (1 <= start_ln <= end_ln <= total_lines):
                    msg = (
                        f"Out-of-range #L anchor in {md_path.relative_to(REPO_ROOT)}: "
                        f"{raw_target}#{frag} (file has {total_lines} lines)"
                    )
                    if gate_mode:
                        notices.append(msg)
                    else:
                        raise ValueError(msg)
    return checked


def verify(gate_mode: bool) -> dict[str, object]:
    for req_path in (PAPER_EN, PAPER_ZH, PAPER_README, TOPIC_EN, TOPIC_ZH, CITATIONS_PATH, PAPER_JSON):
        require(req_path.is_file(), f"Missing required file: {req_path}")

    home_needle = "/" + "Users/"
    for p in (PAPER_EN, PAPER_ZH, PAPER_README, TOPIC_EN, TOPIC_ZH, CITATIONS_PATH, PAPER_JSON, Path(__file__)):
        require(home_needle not in p.read_text(encoding="utf-8"), f"Home path literal leaked in {p.name}")

    pmeta = json.loads(PAPER_JSON.read_text(encoding="utf-8"))
    require("series_number" not in pmeta and "id" not in pmeta, "paper.json must omit series_number and id")

    en_text = PAPER_EN.read_text(encoding="utf-8")
    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    topic_en_text = TOPIC_EN.read_text(encoding="utf-8")
    topic_zh_text = TOPIC_ZH.read_text(encoding="utf-8")

    manifest = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(manifest.get("toolchain") == EXPECTED_TOOLCHAIN, "Toolchain mismatch in citations.json")
    require(
        manifest.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "citations.json must enforce NEVER_CERTIFIED_BY_FINITE_LOGS",
    )

    for label, text in (
        ("paper-en.md", en_text),
        ("paper-zh.md", zh_text),
        ("RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.md", topic_en_text),
        ("RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.zh.md", topic_zh_text),
    ):
        require("NEVER_CERTIFIED_BY_FINITE_LOGS" in text, f"{label} missing NEVER_CERTIFIED_BY_FINITE_LOGS")
        for marker in ("理 ⊢", "用 ▷", "验 ⊭", "独 ⊭", "向〔生〕"):
            require(marker in text, f"{label} missing epistemic marker {marker}")

    lean_rec = manifest.get("lean_receipt", {})
    rrel = lean_rec.get("path", "")
    rpath = REPO_ROOT / rrel
    require(rpath.is_file(), f"Missing Lean receipt: {rrel}")
    actual_receipt_sha = sha256_file(rpath)
    require(
        actual_receipt_sha == lean_rec.get("sha256"),
        f"Lean receipt SHA-256 mismatch: got {actual_receipt_sha}, expected {lean_rec.get('sha256')}",
    )
    rdata = json.loads(rpath.read_text(encoding="utf-8"))
    require(rdata.get("status") == "passed", "Lean receipt status != 'passed'")
    require(rdata.get("toolchain") == EXPECTED_TOOLCHAIN, "Lean receipt toolchain mismatch")

    raw_map = paperkit_receipts.extract_receipt_decls(rdata)
    decls = {name: axs for name, (_kind, axs) in raw_map.items()}
    for dname, axs in decls.items():
        require(axs == [], f"Non-empty axioms on {dname} in 0-axiom SD7 receipt: {axs}")

    anchors = manifest.get("anchors", [])
    require(len(anchors) >= 24, f"Expected >=24 anchored SD7 declarations, got {len(anchors)}")
    checked_files: dict[str, list[str]] = {}
    notices: list[str] = []

    for anchor in anchors:
        aid = anchor["id"]
        kind = anchor["kind"]
        full_name = anchor["full_name"]
        short_name = full_name.split(".")[-1]
        rel_file = anchor["file"]
        line_no = int(anchor["line"])
        exp_axioms = sorted(str(a) for a in anchor.get("axioms", []))
        require(exp_axioms == [], f"SD7 anchor {full_name} must declare empty axioms []")

        require(f"[{aid}]" in en_text, f"paper-en.md missing citation anchor [{aid}]")
        require(f"[{aid}]" in zh_text, f"paper-zh.md missing citation anchor [{aid}]")
        require(re.search(rf"\b{re.escape(short_name)}\b", en_text) is not None, f"Decl {short_name} missing in paper-en.md")
        require(re.search(rf"\b{re.escape(short_name)}\b", zh_text) is not None, f"Decl {short_name} missing in paper-zh.md")
        require(f"#L{line_no}" in en_text, f"Exact #L{line_no} anchor missing for {short_name} in paper-en.md")
        require(f"#L{line_no}" in zh_text, f"Exact #L{line_no} anchor missing for {short_name} in paper-zh.md")

        require(full_name in decls, f"{full_name} missing from Lean receipt")
        got_axioms = sorted(decls[full_name])
        require(got_axioms == [], f"Axiom regression on {full_name}: got={got_axioms}")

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

    en_headings = extract_headings(en_text)
    zh_headings = extract_headings(zh_text)
    require(len(en_headings) > 0, "No headings in paper-en.md")
    require(
        [lvl for lvl, _ in en_headings] == [lvl for lvl, _ in zh_headings],
        f"EN/ZH paper heading mismatch: en={[l for l, _ in en_headings]} vs zh={[l for l, _ in zh_headings]}",
    )
    t_en_headings = extract_headings(topic_en_text)
    t_zh_headings = extract_headings(topic_zh_text)
    require(len(t_en_headings) > 0, "No headings in RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.md")
    require(
        [lvl for lvl, _ in t_en_headings] == [lvl for lvl, _ in t_zh_headings],
        f"EN/ZH topic heading mismatch: en={[l for l, _ in t_en_headings]} vs zh={[l for l, _ in t_zh_headings]}",
    )

    line_cache: dict[Path, list[str]] = {}
    links_checked = 0
    for md in (PAPER_EN, PAPER_ZH, PAPER_README, TOPIC_EN, TOPIC_ZH):
        links_checked += check_markdown_links(md, line_cache, gate_mode, notices)

    return {
        "status": "passed",
        "paper": "beyond-instrumental-convergence-and-meta-attractor",
        "row": "SD7",
        "mode": "gate" if gate_mode else "strict-lines",
        "citations_verified": len(anchors),
        "lean_receipt_sha256": actual_receipt_sha,
        "headings_matched": len(en_headings),
        "topic_headings_matched": len(t_en_headings),
        "links_checked": links_checked,
        "notices": notices,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Row SD7 relational reversal & meta-attractor paper.")
    parser.add_argument("--gate", action="store_true", help="Refactor-resilient gate mode (default unless --strict-lines is set).")
    parser.add_argument("--strict-lines", action="store_true", help="Require exact manifest line numbers.")
    args = parser.parse_args(argv)
    gate_mode = not args.strict_lines
    payload = verify(gate_mode)
    print(json.dumps(payload, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
