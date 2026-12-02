#!/usr/bin/env python3
"""Refactor-resilient citation & receipt verifier for paper-zh.md (`-O`-safe, stdlib-only).

Modes:
  --strict-lines (default): Enforces exact receipt parity, SHA-256, 0 sorryAx,
      0 forbidden Lean tokens, exact declaration existence, kind, axiom profile,
      normalized `header_signature`, exact line numbers, and §8.1 Audit Table parity.
  --gate: Enforces all hard correctness invariants (receipts, SHA-256, 0 sorryAx,
      forbidden tokens, declaration existence, kind, non-degraded axioms,
      `header_signature`, §8.1 coverage, prose hygiene), while reporting pure
      line-number shifts as `[NOTICE]` with the `--sync` command instead of breaking
      unrelated merge trains.
  --sync: Updates shifted `line` (and `file` if moved within its verified receipt)
      in `citations.json` and `paper-zh.md`, then re-runs `--strict-lines`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent.parent
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
PAPER_PATH = PAPER_DIR / "paper-zh.md"
CITATIONS_PATH = PAPER_DIR / "citations.json"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
FORBIDDEN_LEAN_TOKENS_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_header_signature(lines: list[str], start_line: int) -> str:
    """Extract normalized declaration header from `start_line` up to definition body."""
    chunk = lines[start_line - 1 : min(len(lines), start_line + 120)]
    stripped = strip_lean_comments_and_strings("\n".join(chunk))
    depth = 0
    let_pending = 0
    seen_newline = False
    at_line_start = False
    i = 0
    n = len(stripped)
    end_idx = n
    while i < n:
        ch = stripped[i]
        if ch == "\n":
            seen_newline = True
            at_line_start = True
            i += 1
            continue
        if at_line_start and ch in (" ", "\t"):
            i += 1
            continue
        if ch in "([{⦃":
            depth += 1
            at_line_start = False
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
            at_line_start = False
        elif depth == 0:
            if (
                let_pending == 0
                and seen_newline
                and at_line_start
                and ch == "|"
                and not stripped.startswith("||", i)
            ):
                end_idx = i
                break
            at_line_start = False
            if (
                stripped.startswith("let", i)
                and (i == 0 or not (stripped[i - 1].isalnum() or stripped[i - 1] == "_"))
                and (i + 3 == n or not (stripped[i + 3].isalnum() or stripped[i + 3] == "_"))
            ):
                let_pending += 1
                i += 3
                continue
            if stripped.startswith(":=", i):
                if let_pending > 0:
                    let_pending -= 1
                    i += 2
                    continue
                end_idx = i
                break
            if (
                let_pending == 0
                and stripped.startswith("where", i)
                and (i == 0 or not (stripped[i - 1].isalnum() or stripped[i - 1] == "_"))
                and (i + 5 == n or not (stripped[i + 5].isalnum() or stripped[i + 5] == "_"))
            ):
                end_idx = i
                break
        else:
            at_line_start = False
        i += 1
    return " ".join(stripped[:end_idx].split())


def decl_pattern(decl_id: str, kind: str) -> re.Pattern[str]:
    short = decl_id.split(".")[-1]
    return re.compile(
        rf"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?{re.escape(kind)}\s+"
        rf"(?:[A-Za-z0-9_.]*\.)?{re.escape(short)}(?:[\s:({{\[]|$)"
    )


def verify_receipts(
    citations: list[dict], errors: list[str]
) -> tuple[dict[str, dict[str, tuple[str, list[str]]]], dict[str, list[str]]]:
    receipt_paths = sorted({c["receipt"] for c in citations})
    decl_maps: dict[str, dict[str, tuple[str, list[str]]]] = {}
    receipt_files: dict[str, list[str]] = {}
    for rp in receipt_paths:
        full_rp = LEAN_ROOT / rp
        if not full_rp.is_file():
            errors.append(f"Missing receipt: {rp}")
            continue
        data = json.loads(full_rp.read_text(encoding="utf-8"))
        if data.get("status") != "passed":
            errors.append(f"Receipt {rp} status={data.get('status')!r} != 'passed'")
        if data.get("toolchain") != EXPECTED_TOOLCHAIN:
            errors.append(
                f"Receipt {rp} toolchain={data.get('toolchain')!r} != {EXPECTED_TOOLCHAIN!r}"
            )

        sp = data.get("source_paths", {})
        sh = data.get("source_sha256", {})
        if not sp or not sh:
            errors.append(f"Receipt {rp} missing source_paths or source_sha256")
        else:
            files_list: list[str] = []
            for k, rel_src in sp.items():
                files_list.append(rel_src)
                src_path = LEAN_ROOT / rel_src
                if not src_path.is_file():
                    errors.append(f"Receipt {rp} missing source file {rel_src}")
                else:
                    got_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
                    if got_sha != sh.get(k):
                        errors.append(f"Receipt {rp} SHA-256 mismatch for {rel_src}")
            receipt_files[rp] = sorted(set(files_list))

        dmap: dict[str, tuple[str, list[str]]] = {}
        sorry_hits = 0
        for mod in data.get("modules", []):
            if mod.get("kernel_checked") is False:
                errors.append(
                    f"Receipt {rp} has kernel_checked=False for {mod.get('module')}"
                )
            ax_deps = mod.get("axiom_dependencies", {})
            for d in mod.get("declarations", []):
                axs = (
                    d.get("axioms")
                    if d.get("axioms") is not None
                    else ax_deps.get(d["name"], [])
                )
                if any("sorry" in str(a).lower() for a in axs):
                    sorry_hits += 1
                dmap[d["name"]] = (str(d["kind"]), sorted(str(a) for a in axs))
        if sorry_hits > 0:
            errors.append(f"Receipt {rp} contains {sorry_hits} sorryAx dependencies")
        decl_maps[rp] = dmap
    return decl_maps, receipt_files


def find_decl_in_files(
    decl_id: str,
    kind: str,
    candidate_files: list[str],
    lines_cache: dict[str, list[str]],
    expected_sig: str | None = None,
) -> list[tuple[str, int, str]]:
    """Find matching `(rel_file, line_no, header_sig)` across candidate Lean files."""
    pat = decl_pattern(decl_id, kind)
    matches: list[tuple[str, int, str]] = []
    for rel_file in candidate_files:
        fpath = LEAN_ROOT / rel_file
        if not fpath.is_file():
            continue
        if rel_file not in lines_cache:
            lines_cache[rel_file] = fpath.read_text(encoding="utf-8").splitlines()
        lines = lines_cache[rel_file]
        for idx, raw_line in enumerate(lines, 1):
            if pat.match(raw_line.strip()):
                sig = extract_header_signature(lines, idx)
                matches.append((rel_file, idx, sig))
    if expected_sig and len(matches) > 1:
        exact_sig_matches = [m for m in matches if m[2] == expected_sig]
        if exact_sig_matches:
            return exact_sig_matches
    return matches


def verify_citations(
    citations: list[dict],
    receipt_decls: dict[str, dict[str, tuple[str, list[str]]]],
    receipt_files: dict[str, list[str]],
    gate_mode: bool,
    errors: list[str],
    notices: list[str],
) -> None:
    checked_files: set[str] = set()
    lines_cache: dict[str, list[str]] = {}

    for c in citations:
        aid = c["audit_id"]
        decl_id = c["declaration"]
        rel_file = c["file"]
        line_no = int(c["line"])
        kind = c["kind"]
        exp_axioms = sorted(c["axioms"])
        exp_sig = c["header_signature"]
        rp = c["receipt"]

        # 1. Receipt check (never relaxed in --gate)
        dmap = receipt_decls.get(rp, {})
        got = dmap.get(decl_id)
        if got is None:
            errors.append(f"[{aid}] {decl_id} absent from verified receipt {rp}")
        else:
            got_kind, got_axioms = got
            if got_kind != kind:
                errors.append(
                    f"[{aid}] {decl_id} kind mismatch in receipt: got={got_kind!r}, expected={kind!r}"
                )
            if gate_mode:
                # Fail on any axiom regression (extra axioms not in expected)
                extra_ax = set(got_axioms) - set(exp_axioms)
                if extra_ax:
                    errors.append(
                        f"[{aid}] {decl_id} axiom regression: got={got_axioms}, expected<={exp_axioms}"
                    )
            elif got_axioms != exp_axioms:
                errors.append(
                    f"[{aid}] {decl_id} axiom mismatch: got={got_axioms}, expected={exp_axioms}"
                )

        # 2. Source file & forbidden token check
        fpath = LEAN_ROOT / rel_file
        if fpath.is_file() and rel_file not in checked_files:
            checked_files.add(rel_file)
            raw = fpath.read_text(encoding="utf-8")
            lines_cache[rel_file] = raw.splitlines()
            stripped = strip_lean_comments_and_strings(raw)
            m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(stripped)
            if m_bad:
                bad_ln = stripped[: m_bad.start()].count("\n") + 1
                errors.append(
                    f"[{aid}] Forbidden token `{m_bad.group(1)}` in {rel_file}:{bad_ln}"
                )

        # 3. Exact line / refactor-resilient header signature check
        pat = decl_pattern(decl_id, kind)
        line_ok = False
        if fpath.is_file():
            lines = lines_cache[rel_file]
            if 1 <= line_no <= len(lines) and pat.match(lines[line_no - 1].strip()):
                line_ok = True
                got_sig = extract_header_signature(lines, line_no)
                if got_sig != exp_sig:
                    errors.append(
                        f"[{aid}] {decl_id} header_signature changed at {rel_file}:{line_no} "
                        f"(silent refactor of theorem statement detected)"
                    )

        if not line_ok:
            if not gate_mode:
                errors.append(
                    f"[{aid}] Line/kind mismatch for {decl_id} at {rel_file}:{line_no}"
                )
            else:
                # Search current file first, then other files in the owning verified receipt
                cands = ([rel_file] if fpath.is_file() else []) + [
                    f for f in receipt_files.get(rp, []) if f != rel_file
                ]
                hits = find_decl_in_files(decl_id, kind, cands, lines_cache, exp_sig)
                if not hits:
                    errors.append(
                        f"[{aid}] {decl_id} not found in {rel_file} or receipt files of {rp}"
                    )
                else:
                    # Check that at least one matching declaration still has the exact header_signature
                    sig_hits = [h for h in hits if h[2] == exp_sig]
                    if not sig_hits:
                        errors.append(
                            f"[{aid}] {decl_id} moved to {hits[0][0]}:{hits[0][1]} AND its "
                            f"header_signature changed (theorem statement modified!)"
                        )
                    else:
                        new_f, new_ln, _ = sig_hits[0]
                        notices.append(
                            f"[{aid}] {decl_id} shifted from {rel_file}:{line_no} -> {new_f}:{new_ln} "
                            f"(run `python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --sync`)"
                        )


def verify_paper(
    citations: list[dict], gate_mode: bool, errors: list[str], notices: list[str]
) -> None:
    if not PAPER_PATH.is_file():
        errors.append(f"Missing paper file: {PAPER_PATH}")
        return
    text = PAPER_PATH.read_text(encoding="utf-8")

    marker = "### 8.1 前提—定理—主张—反例审查表"
    pos = text.find(marker)
    if pos == -1:
        errors.append("Missing §8.1 Premise-to-Claim Audit Table header")
        return
    section = text[pos:]
    end_pos = section.find("### 8.2")
    if end_pos != -1:
        section = section[:end_pos]

    rows: list[list[str]] = []
    for raw_line in section.splitlines():
        s = raw_line.strip()
        if not s.startswith("|"):
            continue
        if s.startswith("| 编号与主题") or s.startswith("|---"):
            continue
        cells = [c.strip() for c in s.strip("|").split("|")]
        rows.append(cells)

    if len(rows) != len(citations):
        errors.append(
            f"Audit table row count {len(rows)} != citations.json count {len(citations)}"
        )

    expected_by_id = {c["audit_id"]: c for c in citations}
    seen_ids: set[str] = set()
    for r in rows:
        if len(r) != 6 or any(not c for c in r):
            errors.append(f"Malformed or empty cell in Audit Table row: {r}")
            continue
        m_id = re.search(r"\*\*(P[123]\.\d+)\*\*", r[0])
        if not m_id:
            errors.append(f"Missing Audit ID in row: {r[0]!r}")
            continue
        aid = m_id.group(1)
        seen_ids.add(aid)
        if aid not in expected_by_id:
            errors.append(f"Unexpected Audit ID {aid} in paper")
            continue
        c = expected_by_id[aid]
        decl_id = c["declaration"]
        rel_file = c["file"]
        line_no = int(c["line"])
        rp_name = Path(c["receipt"]).name
        if decl_id not in r[1]:
            errors.append(f"[{aid}] Audit Table missing declaration `{decl_id}`")
        if f"{rel_file}:{line_no}" not in r[1]:
            if gate_mode and Path(rel_file).name in r[1]:
                notices.append(f"[{aid}] Audit Table location differs from citations.json `{rel_file}:{line_no}`")
            else:
                errors.append(
                    f"[{aid}] Audit Table missing exact location `{rel_file}:{line_no}`"
                )
        if rp_name not in r[2]:
            errors.append(f"[{aid}] Audit Table missing receipt `{rp_name}`")

    missing_ids = sorted(set(expected_by_id) - seen_ids)
    if missing_ids:
        errors.append(f"Missing Audit IDs from paper table: {missing_ids}")

    # Prose hygiene lint
    for m in re.finditer(r"RuleCapture\.perturbation_absorbed", text):
        ctx = text[max(0, m.start() - 100) : min(len(text), m.end() + 100)]
        if "严禁" not in ctx and "不引" not in ctx:
            errors.append("Unguarded mention of banned `RuleCapture.perturbation_absorbed`")

    for m in re.finditer(r"NASL-B4", text):
        ctx = text[max(0, m.start() - 120) : min(len(text), m.end() + 120)]
        if "排除" not in ctx and "隔离" not in ctx and "内建缺陷" not in ctx:
            errors.append("Unguarded mention of quarantined `NASL-B4`")

    if "x + f(x)" in text and "结构类比" not in text:
        errors.append(
            "`x + f(x)` must be explicitly labeled as a `结构类比` (not a Lean theorem)"
        )

    if "0/19" not in text and "0/21" not in text:
        errors.append("Missing candid `0/19` or `0/21` disclosure for `THEWAY.md`")

    if "BoundedLinearReserve 1" not in text or "PlantPremise" not in text:
        errors.append(
            "Missing predicate-difference caveat for `recognition_backedge_witness`"
        )


def sync_citations(citations: list[dict]) -> int:
    errors: list[str] = []
    receipt_decls, receipt_files = verify_receipts(citations, errors)
    if errors:
        for e in errors:
            print(f"[SYNC ERROR] {e}")
        return 1

    lines_cache: dict[str, list[str]] = {}
    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    updated = 0

    for c in citations:
        aid = c["audit_id"]
        decl_id = c["declaration"]
        old_file = c["file"]
        old_line = int(c["line"])
        kind = c["kind"]
        exp_sig = c["header_signature"]
        rp = c["receipt"]

        if decl_id not in receipt_decls.get(rp, {}):
            print(f"[SYNC ERROR] [{aid}] {decl_id} missing from receipt {rp}")
            return 1

        cands = [old_file] + [f for f in receipt_files.get(rp, []) if f != old_file]
        hits = find_decl_in_files(decl_id, kind, cands, lines_cache, exp_sig)
        if not hits:
            print(f"[SYNC ERROR] [{aid}] Cannot locate {decl_id} in receipt files")
            return 1
        sig_hits = [h for h in hits if h[2] == exp_sig]
        if not sig_hits:
            print(
                f"[SYNC ERROR] [{aid}] {decl_id} header_signature changed at {hits[0][0]}:{hits[0][1]}; "
                f"manual paper review required!"
            )
            return 1
        new_file, new_line, _ = sig_hits[0]
        if new_file != old_file or new_line != old_line:
            updated += 1
            c["file"] = new_file
            c["line"] = new_line
            old_loc = f"{old_file}:{old_line}"
            new_loc = f"{new_file}:{new_line}"
            paper_text = paper_text.replace(old_loc, new_loc)
            old_short_loc = f"{Path(old_file).name}:{old_line}"
            new_short_loc = f"{Path(new_file).name}:{new_line}"
            if old_short_loc in paper_text:
                paper_text = paper_text.replace(old_short_loc, new_short_loc)
            print(f"[SYNC] {aid} {decl_id}: {old_loc} -> {new_loc}")

    if updated > 0:
        CITATIONS_PATH.write_text(
            json.dumps(citations, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
        PAPER_PATH.write_text(paper_text, encoding="utf-8")
        print(f"[SYNC] Updated {updated} citation location(s).")
    else:
        print(f"[SYNC] All {len(citations)} citations already match live line numbers.")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Paper 7 Lean 4 citations.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--strict-lines", action="store_true", help="Require exact line numbers (default).")
    mode.add_argument("--gate", action="store_true", help="Gate mode: fail on math/receipt drift, warn on pure line shifts.")
    mode.add_argument("--sync", action="store_true", help="Sync shifted line numbers in citations.json and paper-zh.md.")
    args = parser.parse_args(argv)

    if not CITATIONS_PATH.is_file():
        print(f"Missing citations manifest: {CITATIONS_PATH}")
        return 1
    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))

    if args.sync:
        rc = sync_citations(citations)
        if rc != 0:
            return rc
        citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))

    gate_mode = bool(args.gate)
    errors: list[str] = []
    notices: list[str] = []
    receipt_decls, receipt_files = verify_receipts(citations, errors)
    verify_citations(citations, receipt_decls, receipt_files, gate_mode, errors, notices)
    verify_paper(citations, gate_mode, errors, notices)

    receipt_count = len({c["receipt"] for c in citations})
    file_count = len({c["file"] for c in citations})
    print("=== Paper 7 Citation & Receipt Verification Report ===")
    print(f"Mode              : {'gate' if gate_mode else 'strict-lines'}")
    print(f"Paper path        : {PAPER_PATH}")
    print(f"Manifest path     : {CITATIONS_PATH}")
    print(f"Main JSON receipts: {receipt_count} (all checked on disk)")
    print(f"Cited Lean files  : {file_count}")
    print(f"Verified decls    : {len(citations)}")
    print(f"Notices           : {len(notices)}")
    print(f"Errors            : {len(errors)}")
    for n in notices:
        print(f"  [NOTICE] {n}")
    if errors:
        for err in errors:
            print(f"  [FAIL] {err}")
        return 1
    print("Status            : PASS (100% verified on main, 0 skipped)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
