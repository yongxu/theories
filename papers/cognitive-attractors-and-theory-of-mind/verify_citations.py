#!/usr/bin/env python3
"""-O-safe citation & Lean-receipt verifier for Paper 10 (`EA2`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Verifies all 31 anchored theorems cited in `paper-zh.md` against:
1. `cognitive-attractors-verification.json`: status == passed, `python_optimize == True`,
   `frozen_paths_checked_untouched == True`, `tampers_checked == True`,
   `CognitiveAttractorsCore` `authored_union_axioms == []`,
   `CognitiveAttractorsPhaseTransitions` `authored_union_axioms ⊆ STANDARD_AXIOMS`,
   and live SHA-256 of both `.lean` source files;
2. Live `.lean` sources: exact unique declaration kind, exact 1-based line number,
   complete untruncated normalized `header_signature` (up to top-level `:=`, skipping nested
   `let ... :=`), and zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`;
3. `paper-zh.md`: exact 31 unique IDs (`C1.1`–`C8.4`) & 31 unique theorem names matching
   `citations.json` and the §8 Audit Table 1-to-1, exact target `.lean` filename + line anchor
   matching `entry["file"]`, and existence of linked companion files (`README.md`,
   `companion/REFEREE-AUDIT-LOG.md`).

Supports both `--strict-lines` (default) and `--gate` (`papers/verify_collection.py` compatible;
emits `"citations_verified"` in JSON stdout).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_DIR = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors"
RECEIPT_PATH = LEAN_DIR / "cognitive-attractors-verification.json"
PAPER_PATH = HERE / "paper-zh.md"
CITATIONS_PATH = HERE / "citations.json"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

EXPECTED_IDS: tuple[str, ...] = (
    "C1.1",
    "C1.2",
    "C1.3",
    "C1.4",
    "C1.5",
    "C2.1",
    "C2.2",
    "C2.3",
    "C2.4",
    "C2.5",
    "C3.1",
    "C3.2",
    "C3.3",
    "C3.4",
    "C4.1",
    "C4.2",
    "C4.3",
    "C4.4",
    "C5.1",
    "C5.2",
    "C5.3",
    "C6.1",
    "C6.2",
    "C6.3",
    "C7.1",
    "C7.2",
    "C7.3",
    "C8.1",
    "C8.2",
    "C8.3",
    "C8.4",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER10 VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    require(depth == 0, "Unclosed block comment in Lean source")
    require(not in_str, "Unclosed string in Lean source")
    return "".join(out)


def find_top_level_assign(text: str) -> int:
    n = len(text)
    depth = 0
    in_let = False
    i = 0
    while i < n:
        ch = text[i]
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if text[i : i + 3] == "let" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")) and (
                i + 3 == n or text[i + 3].isspace()
            ):
                in_let = True
                i += 3
                continue
            if text[i : i + 2] == ":=":
                if in_let:
                    in_let = False
                    i += 2
                    continue
                return i
        i += 1
    return -1


def extract_complete_header_signature(raw_src: str, start_line_1based: int) -> str:
    cleaned_lines = strip_lean_comments(raw_src).splitlines()
    buf: list[str] = []
    next_decl_re = re.compile(r"^(?:theorem|def|structure|inductive|abbrev|end)\b")
    for idx in range(start_line_1based - 1, len(cleaned_lines)):
        line = cleaned_lines[idx]
        if idx > start_line_1based - 1 and next_decl_re.match(line):
            break
        if not line.strip():
            continue
        buf.append(line.strip())
        joined = " ".join(buf)
        pos = find_top_level_assign(joined)
        if pos != -1:
            header = re.sub(r"\s+", " ", joined[:pos]).strip()
            require(bool(header) and not header.endswith(":"), f"Truncated header at L{start_line_1based}: {header!r}")
            return header
    raise RuntimeError(f"Could not locate top-level `:=` for declaration at line {start_line_1based}")


def parse_paper_audit_table(paper_text: str) -> dict[str, dict]:
    """Parse §8 Audit Table rows of form: | `C1.1` | `FullName` | `axioms` | [file#L123](...) | ... |"""
    rows: dict[str, dict] = {}
    pat = re.compile(
        r"^\|\s*`(C\d+\.\d+)`\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|\s*\[([^\]]+)\]\(([^)]+)\)\s*\|"
    )
    # Restrict a full paper to section 8; isolated table snippets remain useful in tests.
    if re.search(r"^## ", paper_text, re.M):
        section = re.search(r"^## 8\. [^\n]*Audit Table[^\n]*\n(.*?)(?=^## |\Z)",
                            paper_text, re.M | re.S)
        require(section is not None, "Missing paper section 8 Audit Table")
        paper_text = section.group(1)
    for line in paper_text.splitlines():
        m = pat.match(line.strip())
        if not m:
            require(re.match(r"^\|\s*`C\d+\.\d+`", line.strip()) is None,
                    f"Malformed citation row in section 8: {line}")
            continue
        cid, full_name, ax_label, link_text, link_href = m.groups()
        require(cid not in rows, f"Duplicate ID {cid} in paper §8 Audit Table")
        line_m = re.search(r"#L(\d+)$", link_href)
        require(line_m is not None, f"Missing #L<line> anchor in §8 row {cid}: {link_href}")
        rows[cid] = {
            "full_name": full_name,
            "ax_label": ax_label,
            "link_text": link_text,
            "link_href": link_href,
            "line": int(line_m.group(1)),
        }
    return rows


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict-lines", action="store_true", default=True)
    ap.add_argument("--gate", action="store_true", default=False)
    _args = ap.parse_args(argv)

    require(RECEIPT_PATH.exists(), f"Missing receipt {RECEIPT_PATH}")
    require(CITATIONS_PATH.exists(), f"Missing citations {CITATIONS_PATH}")
    require(PAPER_PATH.exists(), f"Missing paper {PAPER_PATH}")
    require((HERE / "README.md").exists(), "Missing README.md")
    require((HERE / "companion/REFEREE-AUDIT-LOG.md").exists(), "Missing companion/REFEREE-AUDIT-LOG.md")

    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Receipt status != passed")
    require(receipt.get("python_optimize") is True, "Receipt not generated under -O")
    require(receipt.get("frozen_paths_checked_untouched") is True, "Receipt missing frozen_paths_checked_untouched")
    require(receipt.get("tampers_checked") is True, "Receipt missing tampers_checked")

    require(set(receipt["modules"]) == {"CognitiveAttractorsCore", "CognitiveAttractorsPhaseTransitions"},
            "Receipt must contain exactly the two CognitiveAttractors modules")
    core_mod = receipt["modules"]["CognitiveAttractorsCore"]
    phase_mod = receipt["modules"]["CognitiveAttractorsPhaseTransitions"]
    require(core_mod["authored_union_axioms"] == [], f"Core authored axioms non-empty: {core_mod['authored_union_axioms']}")
    require(
        set(phase_mod["authored_union_axioms"]).issubset(STANDARD_AXIOMS),
        f"PhaseTransitions non-standard axioms: {phase_mod['authored_union_axioms']}",
    )

    sources: dict[str, str] = {}
    for mod_key, mod_info in receipt["modules"].items():
        require(mod_info["file"] == f"cognitive-attractors/{mod_key}.lean",
                f"Unexpected receipt source path for {mod_key}")
        fpath = LEAN_DIR.parent / mod_info["file"]
        require(fpath.exists(), f"Missing Lean file {fpath}")
        live_sha = sha256_file(fpath)
        require(live_sha == mod_info["sha256"], f"SHA-256 drift in {mod_key}: {live_sha} != {mod_info['sha256']}")
        raw = fpath.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bunsafe\b", r"\bnative_decide\b"):
            require(re.search(bad, cleaned) is None, f"Forbidden token {bad} in {fpath.name}")
        sources[mod_key] = raw

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(citations.get("receipt_sha256") == sha256_file(RECEIPT_PATH), "citations.json receipt_sha256 drift")
    require(citations.get("receipt_file") == RECEIPT_PATH.relative_to(REPO_ROOT).as_posix(),
            "citations.json receipt_file mismatch")
    entries = citations["anchors"]
    require(len(entries) == len(EXPECTED_IDS), f"Expected {len(EXPECTED_IDS)} anchors, got {len(entries)}")

    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    by_id: dict[str, dict] = {}
    for entry in entries:
        cid = entry["id"]
        full_name = entry["full_name"]
        mod_key = entry["module"]
        require(type(entry["line"]) is int, f"Non-integer line for {cid}")
        line_no = entry["line"]
        require(entry.get("kind") == "theorem", f"Declaration kind mismatch for {cid}")
        require(mod_key in sources, f"Unknown module for {cid}: {mod_key}")
        require(cid not in seen_ids, f"Duplicate citation id {cid}")
        require(full_name not in seen_names, f"Duplicate theorem name {full_name}")
        seen_ids.add(cid)
        seen_names.add(full_name)
        by_id[cid] = entry

        mod_info = receipt["modules"][mod_key]
        require(
            entry["file"] == mod_info["file"],
            f"Citation file mismatch for {cid}: entry has {entry['file']!r}, receipt {mod_key} has {mod_info['file']!r}",
        )
        require(full_name in mod_info["authored_theorems"], f"{full_name} missing from receipt {mod_key}")
        receipt_axs = mod_info["authored_theorems"][full_name]
        require(entry["axioms"] == receipt_axs, f"Axiom mismatch for {cid} ({full_name})")

        raw = sources[mod_key]
        raw_lines = strip_lean_comments(raw).splitlines()
        short = full_name.split(".")[-1]
        require(1 <= line_no <= len(raw_lines), f"Line out of bounds for {cid}")
        require(
            re.match(rf"^theorem\s+{re.escape(short)}\b", raw_lines[line_no - 1]) is not None,
            f"Line {line_no} does not declare theorem {short}: {raw_lines[line_no - 1]!r}",
        )
        declarations = re.findall(rf"^theorem\s+{re.escape(short)}(?=\s|[:({{])", strip_lean_comments(raw), re.M)
        require(len(declarations) == 1, f"Expected one declaration of {full_name}")
        live_sig = extract_complete_header_signature(raw, line_no)
        require(
            live_sig == entry["header_signature"],
            f"Header signature mismatch for {cid}:\n  expected: {entry['header_signature']}\n  live:     {live_sig}",
        )

    require(seen_ids == set(EXPECTED_IDS), f"Citation ID set mismatch: {sorted(seen_ids ^ set(EXPECTED_IDS))}")

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    table_rows = parse_paper_audit_table(paper_text)
    require(
        set(table_rows.keys()) == set(EXPECTED_IDS),
        f"Paper §8 Audit Table ID mismatch: {sorted(set(table_rows.keys()) ^ set(EXPECTED_IDS))}",
    )
    for cid, entry in by_id.items():
        row = table_rows[cid]
        mod_info = receipt["modules"][entry["module"]]
        require(row["full_name"] == entry["full_name"], f"§8 name mismatch for {cid}")
        require(row["line"] == int(entry["line"]), f"§8 line mismatch for {cid}: {row['line']} != {entry['line']}")
        expected_ax_tag = "[]" if entry["axioms"] == [] else "Std 3"
        require(row["ax_label"] == expected_ax_tag, f"§8 axiom label mismatch for {cid}: {row['ax_label']} != {expected_ax_tag}")
        require(row["link_text"] == f"{Path(entry['file']).name}#L{entry['line']}",
                f"Section 8 source label mismatch for {cid}")
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = (HERE / rel_target).resolve()
        expected_target = (LEAN_DIR.parent / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§8 link target does not exist for {cid}: {resolved_target}")
        require(
            resolved_target == expected_target,
            f"§8 target file mismatch for {cid}: {resolved_target} != {expected_target}",
        )

    print(json.dumps({
        "status": "passed",
        "python_optimize": not __debug__,
        "citations_verified": len(entries),
        "verified_anchors": len(entries),
        "zero_axiom_anchors": sum(1 for e in entries if e["axioms"] == []),
        "mathlib_std3_anchors": sum(1 for e in entries if e["axioms"] != []),
        "receipt_sha256": sha256_file(RECEIPT_PATH),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
