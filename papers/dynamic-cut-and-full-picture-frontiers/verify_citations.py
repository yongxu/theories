#!/usr/bin/env python3
"""-B -O-safe citation, exact #L anchor, Lean receipt SHA-256, lab SHA-256, broken-link,
EN/ZH parity, and honest-defeat verifier for Row UF2.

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
TOPIC_EN = REPO_ROOT / "theories/becoming/topics/DYNAMIC-CUT-AND-FIVE-FRONTIERS.md"
TOPIC_ZH = REPO_ROOT / "theories/becoming/topics/DYNAMIC-CUT-AND-FIVE-FRONTIERS.zh.md"
CITATIONS_PATH = HERE / "citations.json"
PAPER_JSON = HERE / "paper.json"

EXPECTED_TOOLCHAIN = paperkit_lean.EXPECTED_TOOLCHAIN
FORBIDDEN_LEAN_TOKENS_RE = paperkit_lean.FORBIDDEN_TOKENS_RE
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#?\s]+)(?:#([^)\s]+))?\)")
LINE_HASH_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "UF2 verification check failed")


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


def resolve_json_path(data: object, path_parts: list[object]) -> object:
    cur = data
    for part in path_parts:
        if isinstance(cur, dict):
            require(str(part) in cur, f"Missing JSON key {part!r} in path {path_parts!r}")
            cur = cur[str(part)]
        elif isinstance(cur, list) and isinstance(part, int):
            require(0 <= part < len(cur), f"JSON list index {part} out of range in path {path_parts!r}")
            cur = cur[part]
        else:
            require(False, f"Cannot traverse {part!r} in {type(cur).__name__} for path {path_parts!r}")
    return cur


def find_table_rows(text: str, row_key: str) -> list[str]:
    rows: list[str] = []
    pat = re.compile(rf"`?{re.escape(row_key)}`?")
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("|") and s.endswith("|") and pat.search(s):
            rows.append(s)
    return rows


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


def collect_defeated_keys(obj: object, prefix: str = "") -> list[str]:
    hits: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            path = f"{prefix}.{k}" if prefix else str(k)
            if isinstance(v, str) and v.upper() == "DEFEATED":
                hits.append(path)
            elif isinstance(v, (dict, list)):
                hits.extend(collect_defeated_keys(v, path))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            hits.extend(collect_defeated_keys(item, f"{prefix}[{idx}]"))
    return hits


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
        ("DYNAMIC-CUT-AND-FIVE-FRONTIERS.md", topic_en_text),
        ("DYNAMIC-CUT-AND-FIVE-FRONTIERS.zh.md", topic_zh_text),
    ):
        require("NEVER_CERTIFIED_BY_FINITE_LOGS" in text, f"{label} missing NEVER_CERTIFIED_BY_FINITE_LOGS")
        for marker in ("理 ⊢", "用 ▷", "验 ⊭", "独 ⊭", "向〔生〕"):
            require(marker in text, f"{label} missing epistemic marker {marker}")

    # 1. Verify Lean receipt & source SHAs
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
        require(axs == [], f"Non-empty axioms on {dname} in 0-axiom UF2 receipt: {axs}")

    # 2. Verify all anchored Lean declarations & exact #L anchors
    anchors = manifest.get("anchors", [])
    require(len(anchors) >= 24, f"Expected >=24 anchored UF2 declarations, got {len(anchors)}")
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
        require(exp_axioms == [], f"UF2 anchor {full_name} must declare empty axioms []")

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

    # 3. Verify EN/ZH heading-level parity for papers and topic pages
    en_headings = extract_headings(en_text)
    zh_headings = extract_headings(zh_text)
    require(len(en_headings) > 0, "No headings in paper-en.md")
    require(
        [lvl for lvl, _ in en_headings] == [lvl for lvl, _ in zh_headings],
        f"EN/ZH paper heading mismatch: en={[l for l, _ in en_headings]} vs zh={[l for l, _ in zh_headings]}",
    )
    t_en_headings = extract_headings(topic_en_text)
    t_zh_headings = extract_headings(topic_zh_text)
    require(len(t_en_headings) > 0, "No headings in DYNAMIC-CUT-AND-FIVE-FRONTIERS.md")
    require(
        [lvl for lvl, _ in t_en_headings] == [lvl for lvl, _ in t_zh_headings],
        f"EN/ZH topic heading mismatch: en={[l for l, _ in t_en_headings]} vs zh={[l for l, _ in t_zh_headings]}",
    )

    # 4. Verify empirical lab SHA-256s, pre-registration binding, checks, and verbatim DEFEATED walls
    emp_receipts = manifest.get("empirical_receipts", {})
    require(len(emp_receipts) >= 2, "Expected >=2 empirical JSON files (preregistered + RESULTS)")
    loaded_emp: dict[str, object] = {}
    for erel, expected_sha in emp_receipts.items():
        epath = REPO_ROOT / erel
        require(epath.is_file(), f"Missing empirical file: {erel}")
        actual_sha = sha256_file(epath)
        require(
            actual_sha == expected_sha,
            f"SHA-256 mismatch on {erel}: got {actual_sha}, expected {expected_sha}",
        )
        loaded_emp[erel] = json.loads(epath.read_text(encoding="utf-8"))

    results_rel = manifest.get("results_json_path", "experiments/dynamic-cut-full-picture-lab/RESULTS.json")
    prereg_rel = manifest.get("preregistered_json_path", "experiments/dynamic-cut-full-picture-lab/preregistered_predictions.json")
    require(results_rel in loaded_emp and prereg_rel in loaded_emp, "RESULTS.json and preregistered_predictions.json must both be SHA-verified")
    results_data = loaded_emp[results_rel]
    require(
        "NEVER_CERTIFIED_BY_FINITE_LOGS" in json.dumps(results_data),
        "RESULTS.json must enforce NEVER_CERTIFIED_BY_FINITE_LOGS",
    )

    defeated_paths = collect_defeated_keys(results_data)
    if defeated_paths:
        require("DEFEATED" in en_text, "RESULTS.json has DEFEATED outcome(s) missing from paper-en.md")
        require("DEFEATED" in zh_text, "RESULTS.json has DEFEATED outcome(s) missing from paper-zh.md")
        require("DEFEATED" in topic_en_text and "DEFEATED" in topic_zh_text, "DEFEATED outcome(s) missing from topic docs")

    emp_checks = manifest.get("empirical_checks", [])
    require(len(emp_checks) >= 10, f"Expected >=10 empirical checks, got {len(emp_checks)}")
    for chk in emp_checks:
        erel = chk["file"]
        require(erel in loaded_emp, f"Check {chk['id']} references unlisted file {erel}")
        actual_val = resolve_json_path(loaded_emp[erel], chk["path"])
        expected_val = chk["expected"]
        if isinstance(expected_val, float) and isinstance(actual_val, (int, float)):
            require(
                abs(float(actual_val) - expected_val) <= 1e-12,
                f"Empirical metric mismatch at {chk['id']}: got {actual_val}, expected {expected_val}",
            )
        else:
            require(
                actual_val == expected_val,
                f"Empirical metric mismatch at {chk['id']}: got {actual_val!r}, expected {expected_val!r}",
            )
        disp = str(chk["display"])
        if chk.get("require_in_papers", True):
            require(disp in en_text, f"Empirical display {disp!r} ({chk['id']}) missing from paper-en.md")
            require(disp in zh_text, f"Empirical display {disp!r} ({chk['id']}) missing from paper-zh.md")
        row_key = chk.get("table_row_key")
        if row_key:
            en_rows = find_table_rows(en_text, row_key)
            zh_rows = find_table_rows(zh_text, row_key)
            require(len(en_rows) > 0, f"Table row {row_key!r} missing in paper-en.md")
            require(len(zh_rows) > 0, f"Table row {row_key!r} missing in paper-zh.md")
            require(any(disp in r for r in en_rows), f"Value {disp!r} missing in {row_key!r} row of paper-en.md")
            require(any(disp in r for r in zh_rows), f"Value {disp!r} missing in {row_key!r} row of paper-zh.md")

    # 5. Verify zero broken relative links across paper and topic docs
    line_cache: dict[Path, list[str]] = {}
    links_checked = 0
    for md in (PAPER_EN, PAPER_ZH, PAPER_README, TOPIC_EN, TOPIC_ZH):
        links_checked += check_markdown_links(md, line_cache, gate_mode, notices)

    return {
        "status": "passed",
        "paper": "dynamic-cut-and-full-picture-frontiers",
        "row": "UF2",
        "mode": "gate" if gate_mode else "strict-lines",
        "citations_verified": len(anchors),
        "lean_receipt_sha256": actual_receipt_sha,
        "empirical_receipts_verified": len(emp_receipts),
        "empirical_checks_verified": len(emp_checks),
        "defeated_verdicts_found": len(defeated_paths),
        "headings_matched": len(en_headings),
        "topic_headings_matched": len(t_en_headings),
        "links_checked": links_checked,
        "notices": notices,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Row UF2 dynamic cut & five full-picture frontiers paper.")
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
