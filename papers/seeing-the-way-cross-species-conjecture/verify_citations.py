#!/usr/bin/env python3
"""-O-safe citation & Lean-receipt verifier for Paper 8 (`PP5`).

Verifies every anchored `SeeingTheWay` declaration cited in `paper-zh.md` against:
1. `seeing-the-way-verification.json`: status, `-O`, 116-module closure header audit,
   acceptance contracts, `authored_axioms == []`, `compiler_inj_eq_propext_count == 6`,
   and live SHA-256 of ALL 116 closure `.lean` sources listed in `source_sha256`;
2. Live `.lean` sources: exact unique declaration kind, line number, COMPLETE untruncated
   normalized `header_signature` (capturing all conclusions up to top-level `:=` / `where` / `|`,
   never stopping at blank/comment lines or nested `let ... :=` / struct literals, and rejecting
   truncated `:` headers), and zero `sorry`/`sorryAx`/`axiom`;
3. `paper-zh.md`: exact 40 unique fixed IDs (`S1.1`–`S5.7`) & 40 unique names matching
   `citations.json` and the §8 Audit Table 1-to-1, plus all 8 Table 1 `scoped notation` links.

Explicitly out of automated scope (covered by peer review): Chinese prose nuance in §8 column 6,
body prose interpretation, and external bibliography verification.

Modes:
  --strict-lines  Fail on any mismatch including line-number drift (default).
  --gate          Fail on any mathematical/receipt/signature/missing-decl/table-only-line tamper;
                  emit [NOTICE] only for synchronized harmless source line shifts.
  --sync          Update line numbers in `citations.json` and `paper-zh.md` when a Lean
                  refactor only shifted lines without changing complete `header_signature`.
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
REPO_ROOT = HERE.parent.parent
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
PAPER_PATH = HERE / "paper-zh.md"
CITATIONS_PATH = HERE / "citations.json"
RECEIPT_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way/seeing-the-way-verification.json"
STW_DIR_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way"

EXPECTED_IDS: tuple[str, ...] = (
    *(f"S1.{i}" for i in range(1, 9)),
    *(f"S2.{i}" for i in range(1, 10)),
    *(f"S3.{i}" for i in range(1, 8)),
    *(f"S4.{i}" for i in range(1, 10)),
    *(f"S5.{i}" for i in range(1, 8)),
)


def fail(msg: str) -> None:
    raise RuntimeError(f"PAPER8 VERIFICATION FAILURE: {msg}")


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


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
    return "".join(out)


def _find_top_level_assign(text: str) -> int:
    """Return index of the declaration-terminating `:=` at delimiter depth 0, skipping `let ... :=`."""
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


def extract_complete_header_signature(raw_src: str, start_line_1based: int, kind: str) -> str:
    """Extract COMPLETE declaration header + return type (never truncated at blank/comment lines
    or nested `let ... :=` / struct literals)."""
    cleaned_lines = strip_lean_comments(raw_src).splitlines()
    buf: list[str] = []
    # Bound by next top-level declaration or end-of-file (no artificial 45-line cap!)
    next_decl_re = re.compile(r"^(?:theorem|def|structure|inductive|abbrev|end)\b")
    for idx in range(start_line_1based - 1, len(cleaned_lines)):
        line = cleaned_lines[idx]
        stripped = line.strip()
        if idx > start_line_1based - 1 and next_decl_re.match(line):
            break
        if not stripped:
            continue
        if idx > start_line_1based - 1 and stripped.startswith("|") and not line.startswith("    "):
            break
        buf.append(stripped)
        joined_so_far = " ".join(buf)
        if kind in ("structure", "inductive"):
            m_where = re.search(r"\bwhere\b", joined_so_far)
            if m_where:
                sig = re.sub(r"\s+", " ", joined_so_far[: m_where.end()]).strip()
                require(not sig.endswith(":"), f"Truncated header signature: {sig}")
                return sig
        else:
            pos = _find_top_level_assign(joined_so_far)
            m_where = re.search(r"\bwhere\b", joined_so_far) if kind == "def" else None
            if m_where and (pos == -1 or m_where.start() < pos):
                sig = re.sub(r"\s+", " ", joined_so_far[: m_where.end()]).strip()
                require(not sig.endswith(":"), f"Truncated header signature: {sig}")
                return sig
            if pos != -1:
                sig = re.sub(r"\s+", " ", joined_so_far[:pos]).strip()
                require(not sig.endswith(":"), f"Truncated header signature: {sig}")
                return sig
    sig = re.sub(r"\s+", " ", " ".join(buf)).strip()
    require(bool(sig) and not sig.endswith(":"), f"Failed to extract complete header signature at L{start_line_1based}: {sig}")
    return sig


def find_decl_line(lines: list[str], short_name: str, kind: str) -> int:
    pat = re.compile(rf"^{re.escape(kind)}\s+{re.escape(short_name)}(?:\s|:|\(|{{|$)")
    matches = [i + 1 for i, ln in enumerate(lines) if pat.match(ln.strip())]
    require(len(matches) == 1, f"Expected unique `{kind} {short_name}` declaration, found lines {matches}")
    return matches[0]


def parse_audit_table(paper_text: str) -> list[dict]:
    rows: list[dict] = []
    in_section8 = False
    for line in paper_text.splitlines():
        if line.startswith("## 8."):
            in_section8 = True
            continue
        if in_section8 and line.startswith("## 9."):
            break
        if not in_section8:
            continue
        m = re.match(
            r"^\|\s*`(S\d+\.\d+)`\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+):(\d+)`\s*\|\s*`([^`]+)`\s*\|\s*`(\[\])`\s*\|",
            line.strip(),
        )
        if m:
            rows.append(
                {
                    "id": m.group(1),
                    "name": m.group(2),
                    "rel_file": m.group(3),
                    "line": int(m.group(4)),
                    "kind": m.group(5),
                    "axioms": m.group(6),
                }
            )
    return rows


EXPECTED_TABLE1_NOTATIONS: tuple[tuple[str, str, str, str, str], ...] = (
    ("闭[R] P", "Becoming.Kernel.Modal.Closed R P", "SeeingTheWay/Glyphs.lean", '"闭["', "Becoming.Kernel.Modal.Closed R P"),
    ("承[R] P x", "Becoming.Kernel.Modal.Box R P x", "SeeingTheWay/Glyphs.lean", '"承["', "Becoming.Kernel.Modal.Box R P x"),
    ("核[F]", "Becoming.Kernel.Modal.Gfp F", "SeeingTheWay/Glyphs.lean", '"核["', "Becoming.Kernel.Modal.Gfp F"),
    ("同[L] x y", "Becoming.Kernel.Modal.ContextEq L x y", "SeeingTheWay/Glyphs.lean", '"同["', "Becoming.Kernel.Modal.ContextEq L x y"),
    ("独[L]", "Becoming.Kernel.Modal.ParamIndep L", "SeeingTheWay/Glyphs.lean", '"独["', "Becoming.Kernel.Modal.ParamIndep L"),
    ("通[q, L]", "Becoming.Kernel.Modal.ExactSummary L q", "SeeingTheWay/Glyphs.lean", '"通["', "Becoming.Kernel.Modal.ExactSummary L q"),
    ("前[H] ⊩ C", "H → C", "SeeingTheWay/Glyphs.lean", '"前["', "(H → C)"),
    ("M ⊨道[F]", "«见道».«识道» F M", "SeeingTheWay/MindAndContext.lean", '" ⊨道["', "«见道».«识道» F M"),
)


def verify_table1_notations(paper_text: str) -> int:
    """Bind EVERY Table 1 row's glyph, displayed expansion, displayed anchor, canonical checkout path,
    and line to its exact `scoped notation`."""
    in_section21 = False
    parsed_rows: list[tuple[str, str, str, int, str, int]] = []
    row_re = re.compile(
        r"^\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|[^|]+\|\s*\[([^:\]]+):(\d+)\]\((\.\./\.\./[^)#]+)#L(\d+)\)\s*\|$"
    )
    for line in paper_text.splitlines():
        if line.startswith("### 2.1"):
            in_section21 = True
            continue
        if in_section21 and line.startswith("### 2.2"):
            break
        if not in_section21:
            continue
        m = row_re.match(line.strip())
        if m:
            parsed_rows.append((m.group(1), m.group(2), m.group(3), int(m.group(4)), m.group(5), int(m.group(6))))
    require(
        len(parsed_rows) == len(EXPECTED_TABLE1_NOTATIONS),
        f"Expected {len(EXPECTED_TABLE1_NOTATIONS)} Table 1 notation rows in §2.1, found {len(parsed_rows)}",
    )
    seen_targets: set[tuple[Path, int]] = set()
    for (glyph, defn, disp_file, disp_ln, rel_target, url_ln), (exp_glyph, exp_defn, exp_rel, exp_tok, exp_rhs) in zip(
        parsed_rows, EXPECTED_TABLE1_NOTATIONS
    ):
        require(glyph == exp_glyph, f"Table 1 glyph mismatch: {glyph!r} != {exp_glyph!r}")
        require(defn == exp_defn, f"Table 1 displayed definition mismatch for {glyph}: {defn!r} != {exp_defn!r}")
        require(disp_ln == url_ln, f"Table 1 displayed line {disp_ln} != URL line {url_ln} for {glyph}")
        require(disp_file == Path(exp_rel).name, f"Table 1 displayed file {disp_file!r} != {Path(exp_rel).name!r}")
        canonical_target = (REPO_ROOT / STW_DIR_REL / exp_rel).resolve()
        resolved = (HERE / rel_target).resolve()
        require(
            resolved == canonical_target,
            f"Table 1 link resolves outside canonical checkout path: {resolved} != {canonical_target}",
        )
        require((resolved, url_ln) not in seen_targets, f"Duplicate Table 1 target {(resolved, url_ln)}")
        seen_targets.add((resolved, url_ln))
        require(resolved.is_file(), f"Broken Table 1 link target: {rel_target}")
        file_lines = resolved.read_text(encoding="utf-8").splitlines()
        require(1 <= url_ln <= len(file_lines), f"Table 1 line out of range: {rel_target}#L{url_ln}")
        target_line = file_lines[url_ln - 1]
        require(
            target_line.lstrip().startswith("scoped notation") and exp_tok in target_line and exp_rhs in target_line,
            f"Table 1 link {rel_target}#L{url_ln} does not match expected notation {exp_tok}/{exp_rhs}: {target_line!r}",
        )
    return len(parsed_rows)


def build_lean_module_index() -> dict[str, Path]:
    """Build exact module-name -> file-path map matching `check_becoming.module_index`."""
    index: dict[str, Path] = {}
    for p in LEAN_ROOT.rglob("*.lean"):
        if ".lake" in p.parts or any(part.endswith("-checks") for part in p.parts):
            continue
        rel = p.relative_to(LEAN_ROOT)
        # Try direct dotted path and stripped-top-dir dotted path (e.g. seeing-the-way/SeeingTheWay/Glyphs.lean)
        candidates: list[str] = []
        parts = list(rel.with_suffix("").parts)
        candidates.append(".".join(parts))
        for drop in range(1, len(parts)):
            candidates.append(".".join(parts[drop:]))
        for mod in candidates:
            if mod not in index:
                index[mod] = p
    return index


def verify_all_receipt_source_hashes(receipt: dict) -> int:
    """Re-hash ALL 116 closure modules recorded in `seeing-the-way-verification.json`."""
    src_hashes: dict[str, str] = receipt.get("source_sha256", {})
    require(len(src_hashes) == 116, f"Expected 116 source_sha256 entries in receipt, found {len(src_hashes)}")
    mod_index = build_lean_module_index()
    for mod, expected_hash in src_hashes.items():
        require(mod in mod_index, f"Receipt module {mod} could not be resolved under {LEAN_ROOT}")
        live_hash = sha256_bytes(mod_index[mod].read_bytes())
        require(
            live_hash == expected_hash,
            f"Full-closure SHA-256 mismatch for {mod} ({mod_index[mod]}): live {live_hash} != receipt {expected_hash}",
        )
    return len(src_hashes)


def build_citations_from_paper() -> dict:
    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    rows = parse_audit_table(paper_text)
    require(len(rows) == 40, f"Expected 40 Audit Table rows in paper-zh.md, found {len(rows)}")
    entries = []
    for row in rows:
        file_rel = f"{STW_DIR_REL}/{row['rel_file']}"
        src_path = REPO_ROOT / file_rel
        raw_src = src_path.read_text(encoding="utf-8")
        lines = raw_src.splitlines()
        short = row["name"].split(".")[-1]
        actual_line = find_decl_line(lines, short, row["kind"])
        header = extract_complete_header_signature(raw_src, actual_line, row["kind"])
        mod_name = "SeeingTheWay." + Path(row["rel_file"]).stem
        entries.append(
            {
                "id": row["id"],
                "name": row["name"],
                "module": mod_name,
                "file": file_rel,
                "rel_file": row["rel_file"],
                "line": actual_line,
                "kind": row["kind"],
                "axioms": [],
                "receipt": RECEIPT_REL,
                "header_signature": header,
            }
        )
    return {
        "paper": "Paper 8 (PP5): Seeing the Way and the Cross-Species Convergence Conjecture",
        "lean_package": "SeeingTheWay",
        "receipt": RECEIPT_REL,
        "count": len(entries),
        "entries": entries,
    }


def verify(mode: str) -> None:
    receipt_path = REPO_ROOT / RECEIPT_REL
    require(receipt_path.is_file(), f"Missing SeeingTheWay verification receipt: {receipt_path}")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

    require(receipt.get("status") == "passed", f"Receipt status is not passed: {receipt.get('status')}")
    require(receipt.get("python_optimize") is True, "Receipt was not generated under python -O")
    require(receipt.get("acceptance_contracts_checked") is True, "Acceptance contracts not checked")
    require(
        receipt.get("closure_header_imports_audited") == 116,
        f"Expected 116 closure header imports audited, got {receipt.get('closure_header_imports_audited')}",
    )
    require(receipt.get("authored_axioms") == [], f"Non-empty authored_axioms: {receipt.get('authored_axioms')}")
    require(
        receipt.get("compiler_inj_eq_propext_count") == 6,
        f"Unexpected compiler_inj_eq_propext_count: {receipt.get('compiler_inj_eq_propext_count')}",
    )
    closure_hashes_checked = verify_all_receipt_source_hashes(receipt)

    mod_map: dict[str, dict] = {m["module"]: m for m in receipt["modules"]}
    source_hashes: dict[str, str] = receipt["source_sha256"]

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    entries = citations["entries"]
    require(citations.get("count") == len(entries) and len(entries) == 40, f"Expected 40 citations, got {len(entries)}")

    entry_ids = [e["id"] for e in entries]
    entry_names = [e["name"] for e in entries]
    require(tuple(entry_ids) == EXPECTED_IDS, f"Citation ID set mismatch (duplicates or missing IDs): {entry_ids}")
    require(len(set(entry_names)) == 40, "Duplicate Lean declaration names in citations.json")

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    require("TODO" not in paper_text and "TBD" not in paper_text, "Found TODO/TBD placeholder in paper-zh.md")
    table1_links_checked = verify_table1_notations(paper_text)

    table_rows = parse_audit_table(paper_text)
    require(len(table_rows) == 40, f"Audit table row count {len(table_rows)} != 40")
    table_ids = [r["id"] for r in table_rows]
    table_names = [r["name"] for r in table_rows]
    require(tuple(table_ids) == EXPECTED_IDS, f"Audit Table ID set mismatch (duplicates or missing IDs): {table_ids}")
    require(len(set(table_names)) == 40, "Duplicate Lean declaration names in §8 Audit Table")
    table_by_id = {r["id"]: r for r in table_rows}

    checked_paths: set[str] = set()
    line_shifts: list[tuple[str, int, int]] = []
    updated_paper = paper_text

    for entry in entries:
        cid = entry["id"]
        name = entry["name"]
        mod = entry["module"]
        file_rel = entry["file"]
        rel_file = entry["rel_file"]
        kind = entry["kind"]
        expected_line = entry["line"]
        expected_sig = entry["header_signature"]

        require(file_rel == f"{STW_DIR_REL}/{rel_file}", f"{cid}: file/rel_file path mismatch")
        require(entry.get("receipt") == RECEIPT_REL, f"{cid}: unexpected receipt path {entry.get('receipt')}")
        require(entry.get("axioms") == [], f"{cid}: non-empty axioms in citations.json")
        require(mod in mod_map, f"{cid}: module {mod} missing from receipt")
        mod_rec = mod_map[mod]
        decls_by_name = {d["name"]: d["kind"] for d in mod_rec["declarations"]}
        require(name in decls_by_name, f"{cid}: {name} missing from receipt declarations for {mod}")
        require(decls_by_name[name] == kind, f"{cid}: kind mismatch ({kind} vs receipt {decls_by_name[name]})")
        require(
            mod_rec["axiom_dependencies"].get(name) == [],
            f"{cid}: non-empty axiom dependencies in receipt: {mod_rec['axiom_dependencies'].get(name)}",
        )

        src_path = REPO_ROOT / file_rel
        require(src_path.is_file(), f"{cid}: missing Lean source {src_path}")
        raw_bytes = src_path.read_bytes()
        if file_rel not in checked_paths:
            live_hash = sha256_bytes(raw_bytes)
            require(
                source_hashes.get(mod) == live_hash,
                f"SHA-256 mismatch for {file_rel}: live {live_hash} != receipt {source_hashes.get(mod)}",
            )
            code_only = strip_lean_comments(raw_bytes.decode("utf-8"))
            require(re.search(r"\b(?:sorry|sorryAx|axiom)\b", code_only) is None, f"Disallowed sorry/axiom in {file_rel}")
            checked_paths.add(file_rel)

        raw_src = raw_bytes.decode("utf-8")
        lines = raw_src.splitlines()
        short = name.split(".")[-1]
        actual_line = find_decl_line(lines, short, kind)
        actual_sig = extract_complete_header_signature(raw_src, actual_line, kind)
        require(
            actual_sig == expected_sig,
            f"{cid} ({name}): header_signature drift!\n  expected: {expected_sig}\n  actual:   {actual_sig}",
        )

        if actual_line != expected_line:
            line_shifts.append((cid, expected_line, actual_line))
            if mode == "strict-lines":
                fail(f"{cid} ({name}): line shift {expected_line} -> {actual_line} (use --sync if intentional)")
            elif mode == "gate":
                print(f"[NOTICE] {cid} ({name}) line shifted {expected_line} -> {actual_line}", file=sys.stderr)
            elif mode == "sync":
                entry["line"] = actual_line

        trow = table_by_id[cid]
        require(trow["name"] == name, f"{cid}: Audit Table name mismatch ({trow['name']} != {name})")
        require(trow["rel_file"] == rel_file, f"{cid}: Audit Table file mismatch ({trow['rel_file']} != {rel_file})")
        require(trow["kind"] == kind, f"{cid}: Audit Table kind mismatch ({trow['kind']} != {kind})")
        if trow["line"] != actual_line:
            if mode == "strict-lines":
                fail(f"{cid}: Audit Table line {trow['line']} != actual {actual_line}")
            elif mode == "gate":
                # In gate mode, a table-only mismatch (when citations.json != table row) MUST fail!
                require(
                    trow["line"] == expected_line,
                    f"{cid}: Audit Table line {trow['line']} disagrees with manifest {expected_line} and source {actual_line}",
                )
            elif mode == "sync":
                old_pat = f"| `{cid}` | `{name}` | `{rel_file}:{trow['line']}` |"
                new_pat = f"| `{cid}` | `{name}` | `{rel_file}:{actual_line}` |"
                require(old_pat in updated_paper, f"{cid}: failed to locate table row for sync")
                updated_paper = updated_paper.replace(old_pat, new_pat, 1)

    if mode == "sync":
        CITATIONS_PATH.write_text(json.dumps(citations, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        if updated_paper != paper_text:
            PAPER_PATH.write_text(updated_paper, encoding="utf-8")
        verify("strict-lines")
        return

    print(
        json.dumps(
            {
                "status": "passed",
                "mode": mode,
                "python_optimize": not __debug__,
                "citations_verified": len(entries),
                "unique_ids_verified": len(set(entry_ids)),
                "audit_table_rows_verified": len(table_rows),
                "table1_notation_links_verified": table1_links_checked,
                "closure_source_hashes_verified": closure_hashes_checked,
                "closure_header_imports_audited": receipt["closure_header_imports_audited"],
                "authored_axioms": receipt["authored_axioms"],
                "compiler_inj_eq_propext_count": receipt["compiler_inj_eq_propext_count"],
                "line_shifts": len(line_shifts),
            },
            ensure_ascii=False,
        )
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify Paper 8 (PP5) SeeingTheWay citations.")
    grp = ap.add_mutually_exclusive_group()
    grp.add_argument("--strict-lines", action="store_true", help="Strict line-number verification (default)")
    grp.add_argument("--gate", action="store_true", help="Gate mode (allow synchronized harmless source line shifts)")
    grp.add_argument("--sync", action="store_true", help="Sync line numbers and re-verify strictly")
    grp.add_argument("--generate", action="store_true", help="Generate citations.json from paper-zh.md")
    args = ap.parse_args()

    if args.generate:
        data = build_citations_from_paper()
        CITATIONS_PATH.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"Generated {CITATIONS_PATH} ({data['count']} entries)")
        verify("strict-lines")
        return

    mode = "gate" if args.gate else ("sync" if args.sync else "strict-lines")
    verify(mode)


if __name__ == "__main__":
    main()
