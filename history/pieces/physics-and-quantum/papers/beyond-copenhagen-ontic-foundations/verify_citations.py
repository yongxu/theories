#!/usr/bin/env python3
"""Machine-checkable verifier linking CFP6 Paper 18, citations.json, Lean 4 sources,
and the -O verification receipt (AGENTS.md + HC1 non-tampering standards)."""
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
LEAN_DIR = LEAN_ROOT / "quantum-ontic-foundations"
RECEIPT_PATH = LEAN_DIR / "quantum-ontic-foundations-verification.json"
CITATIONS_PATH = HERE / "citations.json"
PAPER_PATH = HERE / "paper-en.md"

STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
ZERO_AXIOM_ANCHORS = {
    "QuantumOnticFoundations.magicSquare_linearGluing_not_glues",
    "QuantumOnticFoundations.magicSquare_indexed_world_not_glues",
}
CHAR_LITERAL_RE = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")
PROSE_SYMBOL_PREFIXES = (
    "QuantumOnticFoundations.",
    "pbrTwoCopy",
    "pbrGeneral",
    "pbrAngle",
    "pbrProd",
    "pbr_",
    "singleCopy",
    "single_copy_",
    "deterministicOnticPBR",
    "msObs",
    "msContext",
    "msModel",
    "peresMermin",
    "peres_mermin_",
    "magicSquare",
    "fiveContext",
    "busch_",
    "psd_le_",
    "nonBornProjectiveVal",
    "qubit_projective_",
    "EffectProbabilityMeasure",
    "OperationalEffectProbability",
    "OrthogonalProjectorValuation",
    "IsEffectMatrix",
    "collapseChannel",
    "collapseApply",
    "collapseEnvBath",
    "collapseHeating",
    "collapsePointerSplit",
    "collapse_visibility_",
    "collapse_traceDist_",
    "collapse_rate_",
    "collapse_stinespring_",
    "collapse_entropy_",
    "collapse_scale_",
    "collapse_blind_",
    "PureUnitaryStructureLaw",
    "pure_label_",
    "quantumOntic",
    "quantum_ontic_",
    "OnticProductModel",
    "OnticOverlapWitness",
    "no_epistemic_overlap_",
)
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"\bnative_decide\b",
    r"\bskipKernelTC\b",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\bUniversalKernel\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
]

EXPECTED_CHECKER_FILES = {
    "check_quantum_ontic_foundations.py",
    "test_quantum_ontic_foundations_tampers.py",
    "HeadlineContracts.lean",
}

EXPECTED_MANDATORY_TAMPERS = {
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
    "pbr_single_copy_epistemic_wall",
    "ks_five_contexts_satisfiable_wall",
    "qubit_projective_nonborn_wall",
    "collapse_pointer_only_blindness_wall",
    "collapse_undetectability_window_wall",
    "evaluative_independence_wall",
    "unused_variable_warning",
    "unreferenced_axiom_leak",
    "unused_kernel_premise",
    "environment_attribute",
    "environment_extern",
    "environment_implemented_by",
    "environment_unsafe",
    "char_literal_positive_control",
    "headline_type_drift",
    "missing_or_renamed_tamper_receipt",
    "check_only_receipt_mismatch",
    "positive_control",
}

EXPECTED_IDS = (
    [f"L1.{i}" for i in range(1, 10)]
    + [f"L2.{i}" for i in range(1, 15)]
    + [f"L3.{i}" for i in range(1, 6)]
    + [f"L4.{i}" for i in range(1, 12)]
    + [f"L5.{i}" for i in range(1, 7)]
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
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
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'":
            m_char = CHAR_LITERAL_RE.match(src, i)
            if m_char:
                out.append(" " * (m_char.end() - i))
                i = m_char.end()
            else:
                out.append(ch)
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def find_top_level_assign(sig: str) -> int:
    """Return byte index of declaration `:=` or ` where`, skipping `let ... :=` bindings."""
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    pending_lets = 0
    i = 0
    n = len(sig)
    while i < n:
        ch = sig[i]
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif depth_paren == 0 and depth_brack == 0 and depth_brace == 0:
            if sig.startswith("let", i) and (i == 0 or not sig[i - 1].isalnum()) and (i + 3 < n and sig[i + 3].isspace()):
                pending_lets += 1
                i += 3
                continue
            if sig.startswith(":=", i):
                if pending_lets > 0:
                    pending_lets -= 1
                    i += 2
                    continue
                return i
            if sig.startswith(" where", i) and (i + 6 == n or sig[i + 6].isspace()):
                return i
        i += 1
    return -1


def extract_complete_header_signature(raw: str, start_line_1based: int) -> str:
    lines = raw.splitlines()
    buf: list[str] = []
    for idx in range(start_line_1based - 1, min(len(lines), start_line_1based + 35)):
        line = strip_lean_comments(lines[idx])
        if not line.strip():
            continue
        buf.append(line.strip())
        joined = " ".join(buf)
        pos = find_top_level_assign(joined)
        if pos != -1:
            header = re.sub(r"\s+", " ", joined[:pos]).strip()
            require(
                bool(header) and not header.endswith(":"),
                f"Truncated source header at L{start_line_1based}: {header!r}",
            )
            return header
    raise RuntimeError(f"Could not locate top-level `:=`/`where` for declaration at line {start_line_1based}")


def parse_paper_audit_table(paper_text: str) -> dict[str, dict]:
    """Parse §6.2 Audit Ledger rows:
    | `L1.1` | `QuantumOnticFoundations.foo` | `Std 3` | [File.lean#L123](...) | `abcdef012345` | claim |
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
        require(cid not in rows, f"Duplicate ID {cid} in paper §6.2 Audit Ledger")
        line_m = re.search(r"#L(\d+)$", link_href)
        require(line_m is not None, f"Missing #L<line> anchor in §6.2 row {cid}: {link_href}")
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


def check_local_markdown_links(md_path: Path) -> None:
    text = md_path.read_text(encoding="utf-8")
    # Strip fenced code blocks before scanning links
    cleaned = re.sub(r"```.*?```", "", text, flags=re.S)
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", cleaned):
        href = m.group(1).strip()
        if href.startswith(("http://", "https://", "mailto:", "#")):
            continue
        rel = href.split("#", 1)[0]
        if not rel:
            continue
        target = (md_path.parent / rel).resolve()
        require(target.exists(), f"Broken relative link in {md_path}: {href} -> {target}")


def check_prose_identifiers(paper_text: str, receipt: dict) -> None:
    """Verify code-quoted QuantumOnticFoundations symbols cited in prose exist in audited modules."""
    known_short: set[str] = set()
    known_full: set[str] = set()
    for mod_info in receipt["modules"].values():
        for full_name in mod_info["authored"]:
            known_full.add(full_name)
            known_short.add(full_name.split(".")[-1])
        for full_name in mod_info.get("other_constants", {}):
            known_full.add(full_name)
            known_short.add(full_name.split(".")[-1])
    cleaned = re.sub(r"```.*?```", "", paper_text, flags=re.S)
    for tok in re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)`", cleaned):
        if tok in {"QuantumOnticFoundations", "QuantumOnticFoundations.PBRTheorem",
                   "QuantumOnticFoundations.ContextualityMagicSquare",
                   "QuantumOnticFoundations.BornRuleUniqueness",
                   "QuantumOnticFoundations.ObjectiveCollapseBounds"}:
            continue
        if any(tok.startswith(pfx) for pfx in PROSE_SYMBOL_PREFIXES):
            base = tok.split(".")[0] if "." in tok and not tok.startswith("QuantumOnticFoundations.") else tok
            require(
                base in known_full or base in known_short,
                f"Paper cites unknown CFP6 Lean identifier `{tok}`",
            )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict-lines", action="store_true", default=False)
    ap.add_argument("--gate", action="store_true", default=False)
    args = ap.parse_args(argv)
    strict_lines = args.strict_lines or args.gate

    en_guide = REPO_ROOT / "theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.md"
    zh_guide = REPO_ROOT / "theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.zh.md"

    require(RECEIPT_PATH.exists(), f"Missing receipt {RECEIPT_PATH}")
    require(CITATIONS_PATH.exists(), f"Missing citations {CITATIONS_PATH}")
    require(PAPER_PATH.exists(), f"Missing paper {PAPER_PATH}")
    require((HERE / "README.md").exists(), "Missing README.md")
    require((HERE / "companion/REFEREE-AUDIT-LOG.md").exists(), "Missing companion/REFEREE-AUDIT-LOG.md")
    require(en_guide.exists(), f"Missing {en_guide}")
    require(zh_guide.exists(), f"Missing {zh_guide}")

    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Receipt status != passed")
    require(receipt.get("python_optimize") is True, "Receipt not generated under -O")
    require(receipt.get("headline_contracts_verified") is True, "Receipt missing headline_contracts_verified")
    require(receipt.get("frozen_paths_checked_untouched") is True, "Receipt missing frozen_paths_checked_untouched")
    require(receipt.get("tampers_checked") is True, "Receipt missing tampers_checked")
    scope = receipt.get("scope", "")
    require(isinstance(scope, str) and len(scope) >= 80, f"Receipt scope too short: {len(scope)}")

    checker_files = receipt.get("checker_files")
    require(
        isinstance(checker_files, dict) and set(checker_files.keys()) == EXPECTED_CHECKER_FILES,
        f"checker_files key mismatch: {checker_files!r}",
    )
    for fname, recorded_sha in checker_files.items():
        cpath = LEAN_DIR / fname
        require(cpath.exists(), f"Missing checker file {cpath}")
        live_csha = sha256_file(cpath)
        require(live_csha == recorded_sha, f"Live checker/contract drift in {fname}: {live_csha} != {recorded_sha}")

    tests = receipt.get("tests")
    require(
        isinstance(tests, dict) and set(tests.keys()) == EXPECTED_MANDATORY_TAMPERS,
        f"Mandatory tamper key mismatch: missing={sorted(EXPECTED_MANDATORY_TAMPERS - set(tests or {}))}, "
        f"extra={sorted(set(tests or {}) - EXPECTED_MANDATORY_TAMPERS)}",
    )
    failed_tests = {k: v for k, v in tests.items() if v != "passed"}
    require(not failed_tests, f"Failed tamper tests in receipt: {failed_tests}")

    frozen = receipt.get("frozen", {})
    require(
        frozen.get("diff_merge_base") == [] and frozen.get("status") == [],
        f"Receipt records dirty/edited frozen paths: {frozen}",
    )
    require(
        "papers/CATALOG.json" in frozen.get("frozen_repo_paths", [])
        and "papers/README.md" in frozen.get("frozen_repo_paths", []),
        "Receipt frozen_repo_paths missing papers/CATALOG.json or papers/README.md",
    )

    expected_thm_count = sum(m["authored_theorem_count"] for m in receipt["modules"].values())
    expected_def_count = sum(m["authored_def_count"] for m in receipt["modules"].values())
    expected_type_count = sum(m["authored_type_count"] for m in receipt["modules"].values())
    expected_contracts = sum(len(m["expected_theorems"]) for m in receipt["modules"].values())
    require(
        receipt["counts"] == {"theorem": expected_thm_count, "def": expected_def_count, "type": expected_type_count},
        f"Receipt counts mismatch: {receipt['counts']}",
    )
    require(
        receipt["headline_contract_count"] == expected_contracts == 45,
        f"headline_contract_count mismatch: {receipt['headline_contract_count']} != {expected_contracts} / 45",
    )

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
    require(
        citations.get("total_authored_theorems_in_package") == expected_thm_count,
        "citations.json total_authored_theorems_in_package drift",
    )
    require(
        citations.get("headline_contract_count") == expected_contracts,
        "citations.json headline_contract_count drift",
    )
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
        expected_rel = f"quantum-ontic-foundations/{mod_info['file']}"
        require(
            entry["file"] == expected_rel,
            f"Citation file mismatch for {cid}: entry has {entry['file']!r}, expected {expected_rel!r}",
        )
        require(full_name in mod_info["authored"], f"{full_name} missing from receipt {mod_key}")
        decl_info = mod_info["authored"][full_name]
        require(decl_info["kind"] == "theorem", f"{full_name} kind is {decl_info['kind']!r}, expected 'theorem'")
        require(entry["axioms"] == decl_info["axioms"], f"Axiom mismatch for {cid} ({full_name})")
        if full_name in ZERO_AXIOM_ANCHORS:
            require(entry["axioms"] == [], f"Zero-axiom anchor {cid} ({full_name}) gained axioms: {entry['axioms']}")
        if strict_lines and "line" in decl_info:
            require(line_no == int(decl_info["line"]), f"Receipt line mismatch for {cid}: {line_no} != {decl_info['line']}")

        raw = sources[mod_key]
        raw_lines = raw.splitlines()
        short = full_name.split(".")[-1]
        require(1 <= line_no <= len(raw_lines), f"Line out of bounds for {cid}")
        if strict_lines:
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
    for mod_key, mod_info in receipt["modules"].items():
        cited_in_mod = {e["full_name"] for e in entries if e["module"] == mod_key}
        require(
            cited_in_mod == set(mod_info["expected_theorems"]),
            f"Cited theorem set mismatch against expected_theorems in {mod_key}: "
            f"{sorted(cited_in_mod ^ set(mod_info['expected_theorems']))}",
        )

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    table_rows = parse_paper_audit_table(paper_text)
    if args.gate:
        check_prose_identifiers(paper_text, receipt)
        for md_doc in (PAPER_PATH, HERE / "README.md", HERE / "companion/REFEREE-AUDIT-LOG.md", en_guide, zh_guide):
            check_local_markdown_links(md_doc)
    require(
        set(table_rows.keys()) == set(EXPECTED_IDS),
        f"Paper §6.2 Audit Ledger ID mismatch: {sorted(set(table_rows.keys()) ^ set(EXPECTED_IDS))}",
    )
    for cid, entry in by_id.items():
        row = table_rows[cid]
        mod_info = receipt["modules"][entry["module"]]
        require(row["full_name"] == entry["full_name"], f"§6.2 name mismatch for {cid}")
        require(row["line"] == int(entry["line"]), f"§6.2 line mismatch for {cid}: {row['line']} != {entry['line']}")
        expected_badge = axiom_badge(entry["axioms"])
        require(row["ax_label"] == expected_badge, f"§6.2 axiom label mismatch for {cid}: {row['ax_label']!r} != {expected_badge!r}")
        require(row["sha_prefix"] == mod_info["sha256"][:12], f"§6.2 sha prefix mismatch for {cid}")
        require(
            row["claim"] == entry["claim"],
            f"§6.2 claim mismatch for {cid}:\n  table:    {row['claim']!r}\n  expected: {entry['claim']!r}",
        )
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = (HERE / rel_target).resolve()
        expected_target = (LEAN_DIR / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§6.2 link target does not exist for {cid}: {resolved_target}")
        require(resolved_target == expected_target, f"§6.2 target file mismatch for {cid}")

    print(
        json.dumps(
            {
                "status": "passed",
                "python_optimize": not __debug__,
                "citations_verified": len(entries),
                "verified_anchors": len(entries),
                "headline_contracts_verified": receipt["headline_contract_count"],
                "checker_files_verified": len(checker_files),
                "mandatory_tampers_verified": len(tests),
                "zero_axiom_anchors": sum(1 for e in entries if e["axioms"] == []),
                "mathlib_std_anchors": sum(1 for e in entries if e["axioms"] != []),
                "receipt_sha256": sha256_file(RECEIPT_PATH),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
