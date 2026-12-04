#!/usr/bin/env python3
"""-B -O-safe citation, Lean receipt, and empirical SHA-256 verifier for Paper 15 (`PP6`).

Zero bare `assert` statements; all checks use runtime `require(...)`.
Compatible with `papers/verify_collection.py --gate` (`--gate` tolerates harmless line-number
shifts with `[NOTICE]` while failing hard on missing/renamed declarations, degraded axioms,
`sorryAx`, forbidden Lean tokens, or broken receipt SHA-256; `--strict-lines` enforces exact lines).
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
PAPER_PATH = HERE / "paper15-compositional-alignment-formal-answer-and-five-walls.md"
CITATIONS_PATH = HERE / "citations.json"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
FORBIDDEN_LEAN_TOKENS_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Verification check failed")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments_and_strings(text: str) -> str:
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


def extract_receipt_decls(receipt: dict) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    mods = receipt.get("modules")
    if isinstance(mods, list):
        for mod in mods:
            for k, v in mod.get("axiom_dependencies", {}).items():
                out[k] = [str(x) for x in v]
    elif isinstance(mods, dict):
        for mod in mods.values():
            for k, v in mod.get("authored_theorems", {}).items():
                out[k] = [str(x) for x in v]
            for k, v in mod.get("authored_defs", {}).items():
                out[k] = [str(x) for x in v]
    return out


def verify(gate_mode: bool) -> dict[str, object]:
    require(PAPER_PATH.is_file(), f"Missing manuscript: {PAPER_PATH}")
    require(CITATIONS_PATH.is_file(), f"Missing citations manifest: {CITATIONS_PATH}")

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    manifest = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(manifest.get("toolchain") == EXPECTED_TOOLCHAIN, "Toolchain mismatch in citations.json")

    lean_receipts_meta = manifest.get("lean_receipts", {})
    require(len(lean_receipts_meta) >= 8, "Expected >=8 Lean receipts")
    receipt_decls: dict[str, dict[str, list[str]]] = {}
    for rkey, rmeta in lean_receipts_meta.items():
        rpath = REPO_ROOT / rmeta["path"]
        require(rpath.is_file(), f"Missing Lean receipt: {rmeta['path']}")
        actual_sha = sha256_file(rpath)
        require(
            actual_sha == rmeta["sha256"],
            f"SHA-256 mismatch on Lean receipt {rmeta['path']}: got {actual_sha}, expected {rmeta['sha256']}",
        )
        rdata = json.loads(rpath.read_text(encoding="utf-8"))
        require(rdata.get("status") == "passed", f"Receipt {rmeta['path']} status != 'passed'")
        require(rdata.get("toolchain") == EXPECTED_TOOLCHAIN, f"Receipt {rmeta['path']} toolchain mismatch")
        decls = extract_receipt_decls(rdata)
        for dname, axs in decls.items():
            require("sorryAx" not in axs, f"sorryAx found on {dname} in {rmeta['path']}")
        receipt_decls[rkey] = decls

    emp_receipts = manifest.get("empirical_receipts", {})
    require(len(emp_receipts) >= 8, "Expected >=8 empirical receipts")
    for erel, expected_sha in emp_receipts.items():
        epath = REPO_ROOT / erel
        require(epath.is_file(), f"Missing empirical receipt: {erel}")
        actual_sha = sha256_file(epath)
        require(
            actual_sha == expected_sha,
            f"SHA-256 mismatch on empirical receipt {erel}: got {actual_sha}, expected {expected_sha}",
        )

    anchors = manifest.get("anchors", [])
    require(len(anchors) >= 48, "Expected >=48 anchored Lean declarations")
    checked_files: dict[str, list[str]] = {}
    notices: list[str] = []

    for anchor in anchors:
        aid = anchor["id"]
        rkey = anchor["receipt_key"]
        kind = anchor["kind"]
        full_name = anchor["full_name"]
        rel_file = anchor["file"]
        line_no = int(anchor["line"])
        exp_axioms = sorted(str(a) for a in anchor["axioms"])

        require(f"[{aid}]" in paper_text, f"Paper manuscript missing citation anchor [{aid}]")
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
            stripped = strip_lean_comments_and_strings(raw)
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

    return {
        "status": "passed",
        "paper": "paper15",
        "mode": "gate" if gate_mode else "strict-lines",
        "citations_verified": len(anchors),
        "lean_receipts_verified": len(lean_receipts_meta),
        "empirical_receipts_verified": len(emp_receipts),
        "notices": notices,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Paper 15 (`PP6`) Lean and empirical citations.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--gate", action="store_true", help="Refactor-resilient gate mode (default).")
    mode.add_argument("--strict-lines", action="store_true", help="Require exact manifest line numbers.")
    args = parser.parse_args(argv)
    gate_mode = not args.strict_lines
    payload = verify(gate_mode)
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
