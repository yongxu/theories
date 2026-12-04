#!/usr/bin/env python3
"""-O-safe citation & Lean-receipt verifier for CFP3 (`papers/inevitable-laws-and-information-loss`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Verifies all 51 anchored theorems (`L1.1`–`L6.9`) cited in `paper-en.md` §7.2 against:
1. `inevitable-laws-verification.json`: status == passed, `python_optimize == True`,
   `headline_contracts_verified == True`, `frozen_paths_checked_untouched == True`,
   `tampers_checked == True`, live SHA-256 of ALL 3 `checker_files` (`check_inevitable_laws.py`,
   `test_inevitable_laws_tampers.py`, `HeadlineContracts.lean`), exact 23/23 mandatory tamper
   results all equal to `"passed"`, verified declaration/contract counts, `union_axioms ⊆ STANDARD_AXIOMS`,
   and live SHA-256 of all 6 `.lean` source files;
2. Live `.lean` sources: exact unique declaration kind (`theorem`), exact 1-based line number,
   complete untruncated normalized `source_header` (source-level header up to top-level `:=` or
   `where`, skipping nested `let ... :=`; full elaborated types including section binders and
   bundle-field projections are independently locked in `HeadlineContracts.lean`), and zero
   forbidden tokens outside comments;
3. `paper-en.md` §7.2 Audit Ledger: exact 51 unique IDs (`L1.1`–`L6.9`) & 51 unique theorem names
   matching `citations.json` 1-to-1, exact target `.lean#L<line>` link resolving to the expected
   module file, exact axiom label (`[]` or `Std k`), exact 12-char module SHA-256 prefix, exact
   reviewed `claim` text in the final column, and existence of companion files (`README.md`,
   `companion/REFEREE-AUDIT-LOG.md`, and bilingual overviews in `theories/becoming/`).

Supports `--strict-lines` (default) and `--gate` (`papers/verify_collection.py` compatible).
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
LEAN_DIR = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/inevitable-laws"
RECEIPT_PATH = LEAN_DIR / "inevitable-laws-verification.json"
PAPER_PATH = HERE / "paper-en.md"
CITATIONS_PATH = HERE / "citations.json"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
EXPECTED_CHECKER_FILES = frozenset({
    "check_inevitable_laws.py",
    "test_inevitable_laws_tampers.py",
    "HeadlineContracts.lean",
})
EXPECTED_MANDATORY_TAMPERS = frozenset({
    "lexical_injection", "forbidden_imports", "source_hygiene",
    "mixed_bath_saturation", "hbar_scale_entailment", "rayleigh_jeans_equipartition_cap",
    "null_cone_antisymmetric_wall", "periodic_primality_classifier", "evaluative_independence",
    "unused_variable_warning", "unreferenced_axiom_leak", "unused_kernel_premise",
    "environment_attribute", "environment_extern", "environment_implemented_by",
    "environment_unsafe", "char_literal_positive_control", "headline_type_drift",
    "bundle_field_drop", "frozen_paper_catalog_guard", "upstream_cache_stale_and_cold",
    "missing_or_renamed_tamper_receipt", "positive_control",
})
FORBIDDEN_PATTERNS = (
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial|lemma|private|class|instance)\b",
    r"skipKernelTC",
    r"@\s*\[[^\]]*\b(?:implemented_by|extern)\b",
)

EXPECTED_IDS: tuple[str, ...] = (
    "L1.1", "L1.2", "L1.3", "L1.4", "L1.5", "L1.6", "L1.7", "L1.8",
    "L2.1", "L2.2", "L2.3", "L2.4", "L2.5", "L2.6", "L2.7", "L2.8",
    "L3.1", "L3.2", "L3.3", "L3.4", "L3.5", "L3.6", "L3.7", "L3.8", "L3.9",
    "L4.1", "L4.2", "L4.3", "L4.4", "L4.5", "L4.6", "L4.7", "L4.8",
    "L5.1", "L5.2", "L5.3", "L5.4", "L5.5", "L5.6", "L5.7", "L5.8", "L5.9",
    "L6.1", "L6.2", "L6.3", "L6.4", "L6.5", "L6.6", "L6.7", "L6.8", "L6.9",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CFP3 CITATION VERIFICATION FAILURE: {msg}")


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
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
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
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    require(depth == 0, "Unclosed block comment in Lean source")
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
            if (
                text[i : i + 3] == "let"
                and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))
                and (i + 3 == n or text[i + 3].isspace())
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
            if (
                text[i : i + 5] == "where"
                and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))
                and (i + 5 == n or text[i + 5].isspace())
            ):
                return i
        i += 1
    return -1


def extract_complete_header_signature(raw_src: str, start_line_1based: int) -> str:
    cleaned_lines = strip_lean_comments(raw_src).splitlines()
    buf: list[str] = []
    next_decl_re = re.compile(r"^(?:noncomputable\s+)?(?:theorem|def|structure|inductive|abbrev|end)\b")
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
            require(bool(header) and not header.endswith(":"),
                    f"Truncated source header at L{start_line_1based}: {header!r}")
            return header
    raise RuntimeError(f"Could not locate top-level `:=`/`where` for declaration at line {start_line_1based}")


def parse_paper_audit_table(paper_text: str) -> dict[str, dict]:
    """Parse §7.2 Audit Ledger rows including the final Mathematical claim column:
    | `L1.1` | `InevitableLaws.foo` | `Std 3` | [File.lean#L123](...) | `abcdef012345` | claim |
    """
    rows: dict[str, dict] = {}
    pat = re.compile(
        r"^\|\s*`(L\d+\.\d+)`\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|\s*\[([^\]]+)\]\(([^)]+)\)\s*\|\s*`([0-9a-f]{12})`\s*\|\s*(.+?)\s*\|$"
    )
    for line in paper_text.splitlines():
        m = pat.match(line.strip())
        if not m:
            continue
        cid, full_name, ax_label, link_text, link_href, sha_prefix, claim_text = m.groups()
        require(cid not in rows, f"Duplicate ID {cid} in paper §7.2 Audit Ledger")
        line_m = re.search(r"#L(\d+)$", link_href)
        require(line_m is not None, f"Missing #L<line> anchor in §7.2 row {cid}: {link_href}")
        rows[cid] = {
            "full_name": full_name,
            "ax_label": ax_label,
            "link_text": link_text,
            "link_href": link_href,
            "line": int(line_m.group(1)),
            "sha_prefix": sha_prefix,
            "claim": claim_text.strip(),
        }
    return rows


def axiom_badge(axioms: list[str]) -> str:
    if not axioms:
        return "[]"
    if set(axioms).issubset(STANDARD_AXIOMS):
        return f"Std {len(axioms)}"
    raise RuntimeError(f"Disallowed axioms: {axioms}")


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
    require((REPO_ROOT / "theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.md").exists(),
            "Missing theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.md")
    require((REPO_ROOT / "theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.zh.md").exists(),
            "Missing theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.zh.md")

    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Receipt status != passed")
    require(receipt.get("python_optimize") is True, "Receipt not generated under -O")
    require(receipt.get("headline_contracts_verified") is True, "Receipt missing headline_contracts_verified")
    require(receipt.get("frozen_paths_checked_untouched") is True, "Receipt missing frozen_paths_checked_untouched")
    require(receipt.get("tampers_checked") is True, "Receipt missing tampers_checked")

    # Verify live SHA-256 of ALL 3 checker/contract files against receipt
    checker_files = receipt.get("checker_files")
    require(isinstance(checker_files, dict) and set(checker_files.keys()) == EXPECTED_CHECKER_FILES,
            f"checker_files key mismatch: {sorted(checker_files.keys()) if isinstance(checker_files, dict) else checker_files!r}")
    for fname, recorded_sha in checker_files.items():
        cpath = LEAN_DIR / fname
        require(cpath.exists(), f"Missing checker file {cpath}")
        live_csha = sha256_file(cpath)
        require(live_csha == recorded_sha, f"Live checker/contract drift in {fname}: {live_csha} != {recorded_sha}")

    # Verify all 23 mandatory tamper controls individually passed
    tests = receipt.get("tests")
    require(isinstance(tests, dict) and set(tests.keys()) == EXPECTED_MANDATORY_TAMPERS,
            f"Mandatory tamper key mismatch: missing={sorted(EXPECTED_MANDATORY_TAMPERS - set(tests or {}))}, "
            f"extra={sorted(set(tests or {}) - EXPECTED_MANDATORY_TAMPERS)}")
    failed_tests = {k: v for k, v in tests.items() if v != "passed"}
    require(not failed_tests, f"Failed tamper tests in receipt: {failed_tests}")

    # Verify frozen evidence structure in receipt
    frozen = receipt.get("frozen", {})
    require(frozen.get("diff_merge_base") == [] and frozen.get("status") == [],
            f"Receipt records dirty/edited frozen paths: {frozen}")
    require("papers/CATALOG.json" in frozen.get("frozen_repo_paths", [])
            and "papers/README.md" in frozen.get("frozen_repo_paths", []),
            "Receipt frozen_repo_paths missing papers/CATALOG.json or papers/README.md")

    # Verify counts & contract totals match modules
    expected_thm_count = sum(m["authored_theorem_count"] for m in receipt["modules"].values())
    expected_def_count = sum(m["authored_def_count"] for m in receipt["modules"].values())
    expected_type_count = sum(m["authored_type_count"] for m in receipt["modules"].values())
    expected_contracts = sum(len(m["expected_theorems"]) for m in receipt["modules"].values())
    require(receipt["counts"] == {"theorem": expected_thm_count, "def": expected_def_count, "type": expected_type_count},
            f"Receipt counts mismatch: {receipt['counts']}")
    require(receipt["headline_contract_count"] == expected_contracts,
            f"headline_contract_count mismatch: {receipt['headline_contract_count']} != {expected_contracts}")
    require(receipt.get("projection_contract_count") == 4,
            f"projection_contract_count mismatch: {receipt.get('projection_contract_count')} != 4")

    sources: dict[str, str] = {}
    for mod_key, mod_info in receipt["modules"].items():
        require(
            set(mod_info["union_axioms"]).issubset(STANDARD_AXIOMS),
            f"{mod_key} non-standard axioms: {mod_info['union_axioms']}",
        )
        fpath = LEAN_DIR / mod_info["file"]
        require(fpath.exists(), f"Missing Lean file {fpath}")
        live_sha = sha256_file(fpath)
        require(live_sha == mod_info["sha256"], f"SHA-256 drift in {mod_key}: {live_sha} != {mod_info['sha256']}")
        raw = fpath.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        for bad in FORBIDDEN_PATTERNS:
            require(re.search(bad, cleaned) is None, f"Forbidden token {bad} in {fpath.name}")
        sources[mod_key] = raw

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(citations.get("receipt_sha256") == sha256_file(RECEIPT_PATH), "citations.json receipt_sha256 drift")
    require(citations.get("total_authored_theorems_in_package") == expected_thm_count,
            "citations.json total_authored_theorems_in_package drift")
    require(citations.get("headline_contract_count") == expected_contracts,
            "citations.json headline_contract_count drift")
    require(citations.get("projection_contract_count") == 4,
            "citations.json projection_contract_count drift")
    entries = citations["anchors"]
    require(len(entries) == len(EXPECTED_IDS), f"Expected {len(EXPECTED_IDS)} anchors, got {len(entries)}")

    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    by_id: dict[str, dict] = {}
    for entry in entries:
        cid = entry["id"]
        full_name = entry["full_name"]
        mod_key = entry["module"]
        line_no = int(entry["line"])
        require(cid not in seen_ids, f"Duplicate citation id {cid}")
        require(full_name not in seen_names, f"Duplicate theorem name {full_name}")
        seen_ids.add(cid)
        seen_names.add(full_name)
        by_id[cid] = entry

        mod_info = receipt["modules"][mod_key]
        expected_rel = f"inevitable-laws/{mod_info['file']}"
        require(
            entry["file"] == expected_rel,
            f"Citation file mismatch for {cid}: entry has {entry['file']!r}, expected {expected_rel!r}",
        )
        require(full_name in mod_info["authored"], f"{full_name} missing from receipt {mod_key}")
        decl_info = mod_info["authored"][full_name]
        require(decl_info["kind"] == "theorem", f"{full_name} kind is {decl_info['kind']!r}, expected 'theorem'")
        require(entry["axioms"] == decl_info["axioms"], f"Axiom mismatch for {cid} ({full_name})")
        if "line" in decl_info:
            require(line_no == int(decl_info["line"]),
                    f"Receipt line mismatch for {cid}: {line_no} != {decl_info['line']}")

        raw = sources[mod_key]
        raw_lines = raw.splitlines()
        short = full_name.split(".")[-1]
        require(1 <= line_no <= len(raw_lines), f"Line out of bounds for {cid}")
        require(
            re.match(rf"^theorem\s+{re.escape(short)}\b", raw_lines[line_no - 1]) is not None,
            f"Line {line_no} does not declare theorem {short}: {raw_lines[line_no - 1]!r}",
        )
        live_sig = extract_complete_header_signature(raw, line_no)
        require(
            live_sig == entry["source_header"],
            f"Source header mismatch for {cid}:\n  expected: {entry['source_header']}\n  live:     {live_sig}",
        )
        require(bool(entry.get("claim", "").strip()), f"Missing reviewed claim text for {cid}")

    require(seen_ids == set(EXPECTED_IDS), f"Citation ID set mismatch: {sorted(seen_ids ^ set(EXPECTED_IDS))}")

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    table_rows = parse_paper_audit_table(paper_text)
    require(
        set(table_rows.keys()) == set(EXPECTED_IDS),
        f"Paper §7.2 Audit Ledger ID mismatch: {sorted(set(table_rows.keys()) ^ set(EXPECTED_IDS))}",
    )
    for cid, entry in by_id.items():
        row = table_rows[cid]
        mod_info = receipt["modules"][entry["module"]]
        require(row["full_name"] == entry["full_name"], f"§7.2 name mismatch for {cid}")
        require(row["line"] == int(entry["line"]), f"§7.2 line mismatch for {cid}: {row['line']} != {entry['line']}")
        expected_badge = axiom_badge(entry["axioms"])
        require(row["ax_label"] == expected_badge,
                f"§7.2 axiom label mismatch for {cid}: {row['ax_label']!r} != {expected_badge!r}")
        require(row["sha_prefix"] == mod_info["sha256"][:12],
                f"§7.2 sha prefix mismatch for {cid}: {row['sha_prefix']} != {mod_info['sha256'][:12]}")
        require(row["claim"] == entry["claim"],
                f"§7.2 claim mismatch for {cid}:\n  table:    {row['claim']!r}\n  expected: {entry['claim']!r}")
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = (HERE / rel_target).resolve()
        expected_target = (LEAN_DIR / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§7.2 link target does not exist for {cid}: {resolved_target}")
        require(
            resolved_target == expected_target,
            f"§7.2 target file mismatch for {cid}: {resolved_target} != {expected_target}",
        )

    print(json.dumps({
        "status": "passed",
        "python_optimize": not __debug__,
        "citations_verified": len(entries),
        "verified_anchors": len(entries),
        "headline_contracts_verified": receipt["headline_contract_count"],
        "projection_contracts_verified": receipt["projection_contract_count"],
        "checker_files_verified": len(checker_files),
        "mandatory_tampers_verified": len(tests),
        "zero_axiom_anchors": sum(1 for e in entries if e["axioms"] == []),
        "mathlib_std_anchors": sum(1 for e in entries if e["axioms"] != []),
        "receipt_sha256": sha256_file(RECEIPT_PATH),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
