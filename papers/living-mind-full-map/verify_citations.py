#!/usr/bin/env python3
"""-O-safe citation, empirical-metric, EN/ZH parity, and character-map honesty gate for Row LMM1.

Zero bare `assert` statements and zero literal home paths.
Verifies:
1. Every cited Lean theorem in `paper-zh.md` and `paper-en.md` matches `citations.json`,
   live `LivingMindMap` `.lean` sources, and `living-mind-map-verification.json`
   with `axioms == []`.
2. Every empirical metric and table entry matches
   `experiments/living-mind-map-lab/results/summary.json`.
3. Exact EN/ZH heading-level parity on both papers and both `LIVING-MIND-FULL-MAP{.zh}.md` topic atlases.
4. `character_map.json` honesty invariants (`exact_operator` / `structural_locus` /
   `partial_open_edge`, non-empty `what_remains_open` on non-exact entries, `ETH` zero anchors,
   valid `LivingMindMap.*` anchors, and preserved `"unmapped_yet": "如"`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_REL = Path("experiments/integrated-correction/general-framework/generative-basis/lean/living-mind-map")


def resolve_lean_dir() -> Path:
    override = os.environ.get("LMM1_LEAN_DIR")
    if override:
        return Path(override).expanduser().resolve()
    local_dir = REPO_ROOT / LEAN_REL
    if (local_dir / "living-mind-map-verification.json").is_file():
        return local_dir
    sibling_dir = REPO_ROOT.parent / "lmm1-lean" / LEAN_REL
    if (sibling_dir / "living-mind-map-verification.json").is_file():
        return sibling_dir
    return local_dir


LEAN_DIR = resolve_lean_dir()
RECEIPT_PATH = LEAN_DIR / "living-mind-map-verification.json"
LAB_SUMMARY_PATH = REPO_ROOT / "experiments/living-mind-map-lab/results/summary.json"
PAPER_ZH = HERE / "paper-zh.md"
PAPER_EN = HERE / "paper-en.md"
TOPIC_ZH = REPO_ROOT / "theories/becoming/topics/LIVING-MIND-FULL-MAP.zh.md"
TOPIC_EN = REPO_ROOT / "theories/becoming/topics/LIVING-MIND-FULL-MAP.md"
CHAR_MAP_PATH = HERE / "character_map.json"
CITATIONS_PATH = HERE / "citations.json"
DAG_PATH = REPO_ROOT / "theories/becoming/results/data/daoli-glyph-dag.json"

HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$")
EXPLICIT_LMM_REF_RE = re.compile(r"\bLivingMindMap\.([A-Za-z0-9_.]+)\b")

VALID_FIT_TIERS = {"exact_operator", "structural_locus", "partial_open_edge"}
VALID_DIMS = {"① 形", "② 动", "③ 关", "④ 限", "⑤ 用"}
VALID_PILLARS = {f"P{i:02d}" for i in range(1, 13)}
VALID_FW2 = {"MECH", "ETH", "DUAL"}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LMM1 PAPER VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def verify_character_map(
    all_receipt_full_names: set[str],
    zh_text: str,
    en_text: str,
    topic_zh_text: str,
    topic_en_text: str,
) -> dict[str, int]:
    require(CHAR_MAP_PATH.exists(), f"Missing {CHAR_MAP_PATH}")
    require(DAG_PATH.exists(), f"Missing {DAG_PATH}")
    dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
    require(
        dag.get("lexical_substrate", {}).get("unmapped_yet") == "如",
        "daoli-glyph-dag.json unmapped_yet != '如'",
    )

    cmap = json.loads(CHAR_MAP_PATH.read_text(encoding="utf-8"))
    require(cmap.get("daoli_glyph_dag_unmapped_yet_preserved") == "如", "character_map unmapped_yet mismatch")
    chars = cmap.get("characters", [])
    require(len(chars) >= 45, f"Expected >= 45 mapped characters, got {len(chars)}")

    seen_chars: set[str] = set()
    tier_counts = {"exact_operator": 0, "structural_locus": 0, "partial_open_edge": 0}
    for entry in chars:
        ch = entry.get("char", "")
        require(len(ch) == 1 and ch not in seen_chars, f"Duplicate or invalid char {ch!r}")
        seen_chars.add(ch)
        require(entry.get("full_map_dim") in VALID_DIMS, f"Invalid full_map_dim for {ch}: {entry.get('full_map_dim')}")
        require(entry.get("pillar") in VALID_PILLARS, f"Invalid pillar for {ch}: {entry.get('pillar')}")
        fw2 = entry.get("firewall_tier")
        require(fw2 in VALID_FW2, f"Invalid firewall_tier for {ch}: {fw2}")
        ft = entry.get("fit_tier")
        require(ft in VALID_FIT_TIERS, f"Invalid fit_tier for {ch}: {ft}")
        tier_counts[ft] += 1
        require(bool(str(entry.get("what_fits", "")).strip()), f"Empty what_fits for {ch}")

        open_note = str(entry.get("what_remains_open", "")).strip()
        if ft in ("structural_locus", "partial_open_edge"):
            require(len(open_note) >= 20, f"Insufficient what_remains_open for {ch} ({ft})")

        anchors = entry.get("lean_anchors", [])
        if fw2 == "ETH":
            require(anchors == [], f"ETH character {ch} must have empty lean_anchors, got {anchors}")
        for anc in anchors:
            if anc.startswith("LivingMindMap."):
                require(anc in all_receipt_full_names, f"LivingMindMap anchor {anc} for {ch} missing from receipt")

        require(ch in topic_zh_text, f"Character {ch} missing from LIVING-MIND-FULL-MAP.zh.md")
        require(ch in topic_en_text, f"Character {ch} missing from LIVING-MIND-FULL-MAP.md")

    total = len(chars)
    for text_label, text_body in (
        ("paper-zh.md", zh_text),
        ("paper-en.md", en_text),
        ("LIVING-MIND-FULL-MAP.zh.md", topic_zh_text),
        ("LIVING-MIND-FULL-MAP.md", topic_en_text),
    ):
        require(str(total) in text_body, f"Total character count {total} missing from {text_label}")
        for ft, cnt in tier_counts.items():
            require(ft in text_body and str(cnt) in text_body, f"Fit tier {ft}={cnt} missing from {text_label}")

    return tier_counts


def verify_citations(strict_lines: bool = True) -> dict:
    require(RECEIPT_PATH.exists(), f"Missing Lean receipt {RECEIPT_PATH}")
    require(LAB_SUMMARY_PATH.exists(), f"Missing empirical summary {LAB_SUMMARY_PATH}")
    require(CITATIONS_PATH.exists(), f"Missing {CITATIONS_PATH}")
    require(PAPER_ZH.exists() and PAPER_EN.exists(), "Missing paper-zh.md or paper-en.md")
    require(TOPIC_ZH.exists() and TOPIC_EN.exists(), "Missing LIVING-MIND-FULL-MAP{.zh}.md")

    home_needle = "/" + "Users/"
    for p in (PAPER_ZH, PAPER_EN, TOPIC_ZH, TOPIC_EN, CHAR_MAP_PATH, CITATIONS_PATH, HERE / "README.md", HERE / "paper.json", Path(__file__)):
        require(home_needle not in p.read_text(encoding="utf-8"), f"Home path literal leaked in {p.name}")

    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Lean receipt status != passed")
    require(receipt.get("python_optimize") is True, "Lean receipt python_optimize != True")
    require(receipt.get("tampers_checked") is True, "Lean receipt tampers_checked != True")
    require(receipt.get("schema_version") == 3, "Expected schema_version == 3 Lean receipt")

    actual_receipt_sha = sha256_file(RECEIPT_PATH)
    cits = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(cits.get("receipt_sha256") == actual_receipt_sha, "citations.json receipt_sha256 mismatch")

    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    en_text = PAPER_EN.read_text(encoding="utf-8")
    topic_zh_text = TOPIC_ZH.read_text(encoding="utf-8")
    topic_en_text = TOPIC_EN.read_text(encoding="utf-8")

    anchors = cits.get("anchors", [])
    require(len(anchors) > 0, "No citation anchors found")

    raw_modules = receipt.get("modules", [])
    if isinstance(raw_modules, list):
        modules = {m["module"]: m for m in raw_modules if isinstance(m, dict) and "module" in m}
    elif isinstance(raw_modules, dict):
        modules = raw_modules
    else:
        modules = {}

    all_receipt_theorems: dict[str, tuple[str, list[str]]] = {}
    all_receipt_defs: set[str] = set()
    all_receipt_full_names: set[str] = set()
    for mod_name, mod_rec in modules.items():
        require(mod_rec.get("layer") == "L1", f"Module {mod_name} layer != L1")
        for full_name, axs in mod_rec.get("authored_theorems", {}).items():
            require(axs == [], f"Receipt theorem {full_name} has non-empty axioms {axs}")
            short_name = full_name.split(".")[-1]
            all_receipt_theorems[short_name] = (full_name, axs)
            all_receipt_full_names.add(full_name)
        for full_name, axs in mod_rec.get("authored_defs", {}).items():
            require(axs == [], f"Receipt def {full_name} has non-empty axioms {axs}")
            all_receipt_defs.add(full_name.split(".")[-1])
            all_receipt_full_names.add(full_name)

    anchored_full_names: set[str] = set()
    for a in anchors:
        mod_short = a["module"]
        mod_rec = modules.get(mod_short) or modules.get(f"LivingMindMap.{mod_short}")
        require(mod_rec is not None, f"Module {mod_short} missing in receipt")
        fpath = LEAN_DIR.parent / a["file"]
        require(fpath.exists(), f"Missing source file {fpath}")
        require(sha256_file(fpath) == mod_rec.get("sha256"), f"Source SHA mismatch for {a['file']}")
        short_thm = a["full_name"].split(".")[-1]
        require(re.search(rf"\b{re.escape(short_thm)}\b", zh_text) is not None, f"Theorem {short_thm} missing from paper-zh.md")
        require(re.search(rf"\b{re.escape(short_thm)}\b", en_text) is not None, f"Theorem {short_thm} missing from paper-en.md")
        src_lines = fpath.read_text(encoding="utf-8").splitlines()
        if strict_lines:
            ln = int(a["line"])
            require(1 <= ln <= len(src_lines), f"Line out of range for {a['full_name']}")
            require(
                re.search(rf"\b(?:theorem|def)\s+{re.escape(short_thm)}\b", src_lines[ln - 1]) is not None,
                f"Line {ln} in {a['file']} does not declare {short_thm}",
            )
        axs = mod_rec.get("authored_theorems", {}).get(a["full_name"])
        if axs is None:
            axs = mod_rec.get("authored_defs", {}).get(a["full_name"])
        require(axs is not None, f"{a['full_name']} missing from receipt authored_theorems/defs")
        require(axs == [], f"L1 declaration {a['full_name']} has non-empty axioms {axs}")
        anchored_full_names.add(a["full_name"])

    zh_cited = {
        short for short in all_receipt_theorems
        if re.search(rf"\b{re.escape(short)}\b", zh_text) is not None
    }
    en_cited = {
        short for short in all_receipt_theorems
        if re.search(rf"\b{re.escape(short)}\b", en_text) is not None
    }
    require(
        zh_cited == en_cited,
        f"EN/ZH cited LMM1 theorem mismatch: zh_only={sorted(zh_cited - en_cited)}, en_only={sorted(en_cited - zh_cited)}",
    )
    for short in sorted(zh_cited):
        full_name, _ = all_receipt_theorems[short]
        require(full_name in anchored_full_names, f"Cited theorem {full_name} missing from citations.json anchors")

    known_mod_suffixes = {m.split(".")[-1] for m in modules}
    for label, text in (("paper-zh.md", zh_text), ("paper-en.md", en_text)):
        for ref in EXPLICIT_LMM_REF_RE.findall(text):
            tail = ref.split(".")[-1]
            is_known = (
                tail in all_receipt_theorems
                or tail in all_receipt_defs
                or tail in known_mod_suffixes
                or f"LivingMindMap.{ref}" in modules
            )
            require(is_known, f"Unknown explicit reference LivingMindMap.{ref} in {label}")

    upstream = cits.get("upstream_theorems", [])
    for uthm in upstream:
        require(re.search(rf"\b{re.escape(uthm)}\b", zh_text) is not None, f"Upstream theorem {uthm} missing from paper-zh.md")
        require(re.search(rf"\b{re.escape(uthm)}\b", en_text) is not None, f"Upstream theorem {uthm} missing from paper-en.md")

    zh_headings = extract_headings(zh_text)
    en_headings = extract_headings(en_text)
    require(len(zh_headings) > 0, "No headings found in paper-zh.md")
    require(
        [lvl for lvl, _ in zh_headings] == [lvl for lvl, _ in en_headings],
        f"EN/ZH paper heading mismatch: zh={[l for l, _ in zh_headings]} vs en={[l for l, _ in en_headings]}",
    )
    t_zh_headings = extract_headings(topic_zh_text)
    t_en_headings = extract_headings(topic_en_text)
    require(
        [lvl for lvl, _ in t_zh_headings] == [lvl for lvl, _ in t_en_headings],
        f"EN/ZH topic atlas heading mismatch: zh={[l for l, _ in t_zh_headings]} vs en={[l for l, _ in t_en_headings]}",
    )

    actual_summary_sha = sha256_file(LAB_SUMMARY_PATH)
    emp = cits.get("empirical_summary", {})
    require(emp.get("summary_sha256") == actual_summary_sha, "citations.json empirical_summary.summary_sha256 mismatch")
    summary = json.loads(LAB_SUMMARY_PATH.read_text(encoding="utf-8"))
    emp_checks = emp.get("checks", [])
    require(len(emp_checks) > 0, "No empirical_summary checks found in citations.json")

    for chk in emp_checks:
        actual_val = resolve_json_path(summary, chk["path"])
        expected_val = chk["expected"]
        if isinstance(expected_val, float) and isinstance(actual_val, (int, float)):
            require(
                abs(float(actual_val) - expected_val) <= 1e-12,
                f"Empirical metric mismatch at {chk['path']}: got {actual_val}, expected {expected_val}",
            )
        else:
            require(
                actual_val == expected_val,
                f"Empirical metric mismatch at {chk['path']}: got {actual_val!r}, expected {expected_val!r}",
            )
        disp = str(chk["display"])
        if chk.get("require_in_papers", True):
            require(disp in zh_text, f"Empirical value {disp!r} ({chk['id']}) missing from paper-zh.md")
            require(disp in en_text, f"Empirical value {disp!r} ({chk['id']}) missing from paper-en.md")
        row_key = chk.get("table_row_key")
        if row_key:
            zh_rows = find_table_rows(zh_text, row_key)
            en_rows = find_table_rows(en_text, row_key)
            require(len(zh_rows) > 0, f"Empirical table row {row_key!r} missing in paper-zh.md")
            require(len(en_rows) > 0, f"Empirical table row {row_key!r} missing in paper-en.md")
            require(
                any(disp in r for r in zh_rows),
                f"Empirical value {disp!r} missing in {row_key!r} table row of paper-zh.md",
            )
            require(
                any(disp in r for r in en_rows),
                f"Empirical value {disp!r} missing in {row_key!r} table row of paper-en.md",
            )

    tier_counts = verify_character_map(
        all_receipt_full_names=all_receipt_full_names,
        zh_text=zh_text,
        en_text=en_text,
        topic_zh_text=topic_zh_text,
        topic_en_text=topic_en_text,
    )

    return {
        "status": "passed",
        "citations_verified": len(anchors),
        "upstream_theorems_verified": len(upstream),
        "empirical_checks_verified": len(emp_checks),
        "headings_matched": len(zh_headings),
        "topic_headings_matched": len(t_zh_headings),
        "character_map_total": sum(tier_counts.values()),
        "character_map_fit_tiers": tier_counts,
        "receipt_sha256": actual_receipt_sha,
        "empirical_summary_sha256": actual_summary_sha,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-strict-lines", action="store_true")
    ap.add_argument("--strict-lines", action="store_true")
    ap.add_argument("--gate", action="store_true", help="Collection gate mode")
    args = ap.parse_args()
    strict = not args.no_strict_lines
    res = verify_citations(strict_lines=strict)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
