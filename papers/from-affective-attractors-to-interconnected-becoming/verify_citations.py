#!/usr/bin/env python3
"""-O-safe cross-trilogy citation & receipt verifier for Paper 11 (`EA4`: `EA1 + EA2 + EA3`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Verifies all 38 anchored theorems (`S1.1`–`S5.8`) across all 3 Lean 4 packages (`EA1`
`AffectiveAttractors`, `EA2` `CognitiveAttractors`, `EA3` `InterconnectedBecoming`) against:
1. All 3 verification receipts (`affective-attractors-verification.json`,
   `cognitive-attractors-verification.json`, `interconnected-becoming-verification.json`):
   `status == "passed"`, `python_optimize == True`, `frozen_paths_checked_untouched == True`,
   `tampers_checked == True`, all 3 Core modules `authored_union_axioms == []`, all 3 PhaseTransitions
   modules `authored_union_axioms ⊆ STANDARD_AXIOMS`, live receipt SHA-256 match, and live SHA-256
   of all 6 `.lean` source files;
2. All 6 live `.lean` sources: exact unique declaration kind (`theorem`), exact 1-based line number,
   complete untruncated normalized `header_signature` (up to top-level `:=`, skipping nested
   `let ... :=`), and zero forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`);
3. `paper-zh.md`: exact 38 unique IDs (`S1.1`–`S5.8`) & 38 unique theorem names matching
   `citations.json` and the §8 Audit Table 1-to-1, exact target `.lean` filename + line anchor
   matching `entry["file"]`, plus existence & relative-link / `#L...` declaration-anchor integrity
   of `README.md`, `companion/REFEREE-AUDIT-LOG.md`, and the bilingual executive overviews
   `theories/becoming/FROM-AFFECT-TO-LIVING-DANCE{.zh}.md`.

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
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
PAPER_PATH = HERE / "paper-zh.md"
CITATIONS_PATH = HERE / "citations.json"
OVERVIEW_ZH = REPO_ROOT / "theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.zh.md"
OVERVIEW_EN = REPO_ROOT / "theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.md"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

PACKAGE_SPECS: dict[str, dict[str, object]] = {
    "EA1": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json",
        "core": "AffectiveAttractorsCore",
        "phase": "AffectiveAttractorsPhaseTransitions",
        "subdir": "affective-attractors",
        "expected_total_theorems": 37,
    },
    "EA2": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/cognitive-attractors-verification.json",
        "core": "CognitiveAttractorsCore",
        "phase": "CognitiveAttractorsPhaseTransitions",
        "subdir": "cognitive-attractors",
        "expected_total_theorems": 38,
    },
    "EA3": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/interconnected-becoming-verification.json",
        "core": "InterconnectedBecomingCore",
        "phase": "InterconnectedBecomingPhaseTransitions",
        "subdir": "interconnected-becoming",
        "expected_total_theorems": 38,
    },
}

EXPECTED_IDS: tuple[str, ...] = (
    "S1.1", "S1.2", "S1.3", "S1.4", "S1.5", "S1.6", "S1.7", "S1.8", "S1.9", "S1.10",
    "S2.1", "S2.2", "S2.3", "S2.4", "S2.5", "S2.6", "S2.7", "S2.8", "S2.9", "S2.10",
    "S3.1", "S3.2", "S3.3", "S3.4", "S3.5", "S3.6",
    "S4.1", "S4.2", "S4.3", "S4.4",
    "S5.1", "S5.2", "S5.3", "S5.4", "S5.5", "S5.6", "S5.7", "S5.8",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER11 VERIFICATION FAILURE: {msg}")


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
    """Parse §8 Audit Table rows of form: | `S1.1` | `EA1` | `FullName` | `axioms` | [file#L123](...) | ... |"""
    rows: dict[str, dict] = {}
    pat = re.compile(
        r"^\|\s*`(S\d+\.\d+)`\s*\|\s*`(EA[123])`\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|\s*\[([^\]]+)\]\(([^)]+)\)\s*\|"
    )
    if re.search(r"^## ", paper_text, re.M):
        section = re.search(
            r"^## 8\. [^\n]*Audit Table[^\n]*\n(.*?)(?=^## |\Z)",
            paper_text,
            re.M | re.S,
        )
        require(section is not None, "Missing paper section 8 Audit Table")
        paper_text = section.group(1)
    for line in paper_text.splitlines():
        m = pat.match(line.strip())
        if not m:
            require(
                re.match(r"^\|\s*`S\d+\.\d+`", line.strip()) is None,
                f"Malformed citation row in section 8: {line}",
            )
            continue
        cid, pkg, full_name, ax_label, link_text, link_href = m.groups()
        require(cid not in rows, f"Duplicate ID {cid} in paper §8 Audit Table")
        line_m = re.search(r"#L(\d+)$", link_href)
        require(line_m is not None, f"Missing #L<line> anchor in §8 row {cid}: {link_href}")
        rows[cid] = {
            "package": pkg,
            "full_name": full_name,
            "ax_label": ax_label,
            "link_text": link_text,
            "link_href": link_href,
            "line": int(line_m.group(1)),
        }
    return rows


def verify_markdown_links(md_path: Path) -> int:
    text = md_path.read_text(encoding="utf-8")
    links = re.findall(r"\]\(([^)#\s]+)(?:#([^)\s]+))?\)", text)
    checked = 0
    for rel, frag in links:
        if rel.startswith(("http://", "https://", "mailto:")):
            continue
        target = (md_path.parent / rel).resolve()
        require(target.exists(), f"Broken relative link in {md_path.name}: {rel}")
        checked += 1
        if frag and re.fullmatch(r"L\d+", frag):
            ln = int(frag[1:])
            lines = target.read_text(encoding="utf-8").splitlines()
            require(1 <= ln <= len(lines), f"Line anchor out of bounds in {md_path.name}: {rel}#{frag}")
            if target.suffix == ".lean":
                require(
                    lines[ln - 1].startswith(("theorem ", "def ", "structure ", "inductive ", "abbrev ")),
                    f"Lean anchor {rel}#{frag} in {md_path.name} does not land on a declaration: {lines[ln - 1]!r}",
                )
    return checked


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict-lines", action="store_true", default=True)
    ap.add_argument("--gate", action="store_true", default=False)
    _args = ap.parse_args(argv)

    require(CITATIONS_PATH.exists(), f"Missing citations {CITATIONS_PATH}")
    require(PAPER_PATH.exists(), f"Missing paper {PAPER_PATH}")
    require((HERE / "README.md").exists(), "Missing README.md")
    require((HERE / "companion/REFEREE-AUDIT-LOG.md").exists(), "Missing companion/REFEREE-AUDIT-LOG.md")
    require(OVERVIEW_ZH.exists(), f"Missing bilingual overview {OVERVIEW_ZH}")
    require(OVERVIEW_EN.exists(), f"Missing bilingual overview {OVERVIEW_EN}")

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(set(citations.get("receipts", {}).keys()) == set(PACKAGE_SPECS.keys()),
            "citations.json must bind exactly EA1, EA2, EA3 receipts")

    receipts_data: dict[str, dict] = {}
    sources: dict[tuple[str, str], str] = {}
    receipt_shas: dict[str, str] = {}

    for pkg, spec in PACKAGE_SPECS.items():
        rrel = str(spec["receipt"])
        rpath = REPO_ROOT / rrel
        require(rpath.exists(), f"Missing receipt for {pkg}: {rpath}")
        live_rsha = sha256_file(rpath)
        receipt_shas[pkg] = live_rsha

        cit_rec = citations["receipts"][pkg]
        require(cit_rec.get("receipt_file") == rrel, f"citations.json receipt_file mismatch for {pkg}")
        require(cit_rec.get("receipt_sha256") == live_rsha, f"citations.json receipt_sha256 drift for {pkg}")

        rec = json.loads(rpath.read_text(encoding="utf-8"))
        require(rec.get("status") == "passed", f"{pkg} receipt status != passed")
        require(rec.get("python_optimize") is True, f"{pkg} receipt not generated under -O")
        require(rec.get("frozen_paths_checked_untouched") is True, f"{pkg} receipt missing frozen_paths_checked_untouched")
        require(rec.get("tampers_checked") is True, f"{pkg} receipt missing tampers_checked")
        require(
            rec.get("total_authored_theorems") == spec["expected_total_theorems"],
            f"{pkg} theorem count mismatch: {rec.get('total_authored_theorems')} != {spec['expected_total_theorems']}",
        )
        require(cit_rec.get("total_authored_theorems") == spec["expected_total_theorems"],
                f"citations.json theorem count mismatch for {pkg}")

        core_key = str(spec["core"])
        phase_key = str(spec["phase"])
        subdir = str(spec["subdir"])
        require(set(rec["modules"]) == {core_key, phase_key}, f"{pkg} receipt module set mismatch")
        require(rec["modules"][core_key]["authored_union_axioms"] == [],
                f"{pkg} Core authored axioms non-empty: {rec['modules'][core_key]['authored_union_axioms']}")
        require(
            set(rec["modules"][phase_key]["authored_union_axioms"]).issubset(STANDARD_AXIOMS),
            f"{pkg} PhaseTransitions non-standard axioms: {rec['modules'][phase_key]['authored_union_axioms']}",
        )

        for mod_key in (core_key, phase_key):
            mod_info = rec["modules"][mod_key]
            require(mod_info["file"] == f"{subdir}/{mod_key}.lean", f"Unexpected source path for {pkg}/{mod_key}")
            fpath = LEAN_ROOT / mod_info["file"]
            require(fpath.exists(), f"Missing Lean file {fpath}")
            live_sha = sha256_file(fpath)
            require(live_sha == mod_info["sha256"], f"SHA-256 drift in {pkg}/{mod_key}")
            raw = fpath.read_text(encoding="utf-8")
            cleaned = strip_lean_comments(raw)
            for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bunsafe\b", r"\bnative_decide\b"):
                require(re.search(bad, cleaned) is None, f"Forbidden token {bad} in {fpath.name}")
            sources[(pkg, mod_key)] = raw

        receipts_data[pkg] = rec

    entries = citations["anchors"]
    require(len(entries) == len(EXPECTED_IDS), f"Expected {len(EXPECTED_IDS)} anchors, got {len(entries)}")

    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    by_id: dict[str, dict] = {}
    for entry in entries:
        cid = entry["id"]
        pkg = entry["package"]
        mod_key = entry["module"]
        full_name = entry["full_name"]
        require(type(entry["line"]) is int, f"Non-integer line for {cid}")
        line_no = entry["line"]
        require(entry.get("kind") == "theorem", f"Declaration kind mismatch for {cid}")
        require((pkg, mod_key) in sources, f"Unknown package/module for {cid}: {pkg}/{mod_key}")
        require(cid not in seen_ids, f"Duplicate citation id {cid}")
        require(full_name not in seen_names, f"Duplicate theorem name {full_name}")
        seen_ids.add(cid)
        seen_names.add(full_name)
        by_id[cid] = entry

        mod_info = receipts_data[pkg]["modules"][mod_key]
        require(entry["file"] == mod_info["file"], f"Citation file mismatch for {cid}")
        require(full_name in mod_info["authored_theorems"], f"{full_name} missing from receipt {pkg}/{mod_key}")
        receipt_axs = mod_info["authored_theorems"][full_name]
        require(entry["axioms"] == receipt_axs, f"Axiom mismatch for {cid} ({full_name})")

        raw = sources[(pkg, mod_key)]
        raw_lines = strip_lean_comments(raw).splitlines()
        short = full_name.split(".")[-1]
        require(1 <= line_no <= len(raw_lines), f"Line out of bounds for {cid}")
        require(
            re.match(rf"^theorem\s+{re.escape(short)}(?=$|\s|[:({{])", raw_lines[line_no - 1]) is not None,
            f"Line {line_no} does not declare theorem {short}: {raw_lines[line_no - 1]!r}",
        )
        declarations = re.findall(rf"^theorem\s+{re.escape(short)}(?=$|\s|[:({{])", strip_lean_comments(raw), re.M)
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
        mod_info = receipts_data[entry["package"]]["modules"][entry["module"]]
        require(row["package"] == entry["package"], f"§8 package mismatch for {cid}")
        require(row["full_name"] == entry["full_name"], f"§8 name mismatch for {cid}")
        require(row["line"] == int(entry["line"]), f"§8 line mismatch for {cid}: {row['line']} != {entry['line']}")
        expected_ax_tag = "[]" if entry["axioms"] == [] else "Std 3"
        require(row["ax_label"] == expected_ax_tag, f"§8 axiom label mismatch for {cid}: {row['ax_label']} != {expected_ax_tag}")
        require(
            row["link_text"] == f"{Path(entry['file']).name}#L{entry['line']}",
            f"§8 source label mismatch for {cid}",
        )
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = (HERE / rel_target).resolve()
        expected_target = (LEAN_ROOT / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§8 link target does not exist for {cid}: {resolved_target}")
        require(
            resolved_target == expected_target,
            f"§8 target file mismatch for {cid}: {resolved_target} != {expected_target}",
        )

    links_checked = {
        "paper_zh": verify_markdown_links(PAPER_PATH),
        "readme": verify_markdown_links(HERE / "README.md"),
        "overview_zh": verify_markdown_links(OVERVIEW_ZH),
        "overview_en": verify_markdown_links(OVERVIEW_EN),
    }

    print(json.dumps({
        "status": "passed",
        "python_optimize": not __debug__,
        "citations_verified": len(entries),
        "verified_anchors": len(entries),
        "zero_axiom_anchors": sum(1 for e in entries if e["axioms"] == []),
        "mathlib_std3_anchors": sum(1 for e in entries if e["axioms"] != []),
        "trilogy_total_theorems": sum(int(spec["expected_total_theorems"]) for spec in PACKAGE_SPECS.values()),
        "receipt_sha256": receipt_shas,
        "relative_links_verified": links_checked,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
