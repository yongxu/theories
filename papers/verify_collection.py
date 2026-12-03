#!/usr/bin/env python3
"""Unified Paper Collection verifier (`-O`-safe, stdlib-only).

Verifies `papers/CATALOG.json` + `papers/README.md` + every paper present on disk:
- Paper 7 (`paper7_citations_json`): delegates to `verify_citations.py` (`--gate` or `--strict-lines`).
- Papers 1-3 (and Papers 4-6 automatically once merged onto `main`): verifies all `main`
  JSON receipts (`status == "passed"`, `0 sorryAx`, SHA-256 parity on disk), zero forbidden
  Lean tokens (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`), and verifies that every
  `status == "main"` Lean declaration still exists in its receipt with matching `kind` and
  non-degraded `axiom_profile`. Pure line-number shifts emit `[NOTICE]` in `--gate` mode,
  while deleted/renamed declarations, degraded axioms, `sorryAx`, or broken receipts fail hard.
- Queued papers (`queued_for_main`) whose directory is not yet merged onto `main`: verifies
  recorded branch/commit metadata is intact and reports `QUEUED` (never silently dropped).
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

PAPERS_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPERS_DIR.parent
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
CATALOG_PATH = PAPERS_DIR / "CATALOG.json"
README_PATH = PAPERS_DIR / "README.md"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
FORBIDDEN_LEAN_TOKENS_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")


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


def _load_receipt(
    rel_receipt_from_repo: str,
    receipt_cache: dict[str, dict[str, tuple[str, list[str]]]],
    errors: list[str],
    label: str,
) -> dict[str, tuple[str, list[str]]] | None:
    if rel_receipt_from_repo in receipt_cache:
        return receipt_cache[rel_receipt_from_repo]

    rpath = REPO_ROOT / rel_receipt_from_repo
    if not rpath.is_file():
        errors.append(f"[{label}] Missing receipt file: {rel_receipt_from_repo}")
        return None
    data = json.loads(rpath.read_text(encoding="utf-8"))
    if data.get("status") != "passed":
        errors.append(
            f"[{label}] Receipt {rel_receipt_from_repo} status={data.get('status')!r} != 'passed'"
        )
    tc = data.get("toolchain")
    if tc and tc != EXPECTED_TOOLCHAIN:
        errors.append(
            f"[{label}] Receipt {rel_receipt_from_repo} toolchain={tc!r} != {EXPECTED_TOOLCHAIN!r}"
        )

    sp = data.get("source_paths", {})
    sh = data.get("source_sha256", {})
    if not isinstance(sp, dict) or not sp or not isinstance(sh, dict) or not sh:
        errors.append(
            f"[{label}] Receipt {rel_receipt_from_repo} missing source_paths/source_sha256"
        )
    else:
        for k, rel_src in sp.items():
            src_path = LEAN_ROOT / rel_src
            if not src_path.is_file():
                errors.append(
                    f"[{label}] Receipt {rel_receipt_from_repo} missing source {rel_src}"
                )
            else:
                got_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
                if got_sha != sh.get(k):
                    errors.append(
                        f"[{label}] Receipt {rel_receipt_from_repo} SHA-256 mismatch on {rel_src}"
                    )

    dmap: dict[str, tuple[str, list[str]]] = {}
    sorry_hits = 0
    for mod in data.get("modules", []):
        if mod.get("kernel_checked") is False:
            errors.append(
                f"[{label}] Receipt {rel_receipt_from_repo} kernel_checked=False on {mod.get('module')}"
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
        errors.append(
            f"[{label}] Receipt {rel_receipt_from_repo} reports {sorry_hits} sorryAx"
        )

    receipt_cache[rel_receipt_from_repo] = dmap
    return dmap


def verify_citation_manifest_v1(
    manifest_rel: str,
    label: str,
    gate_mode: bool,
    receipt_cache: dict[str, dict[str, tuple[str, list[str]]]],
    file_cache: dict[str, list[str]],
    checked_clean_files: set[str],
    errors: list[str],
    notices: list[str],
) -> tuple[int, int]:
    mpath = REPO_ROOT / manifest_rel
    if not mpath.is_file():
        errors.append(f"[{label}] Missing manifest: {manifest_rel}")
        return 0, 0
    manifest = json.loads(mpath.read_text(encoding="utf-8"))

    for rec in manifest.get("main_receipts", []):
        rrel = rec.get("receipt")
        if rrel:
            _load_receipt(rrel, receipt_cache, errors, label)

    main_entries = [
        e for e in manifest.get("lean_theorems", []) if e.get("status") == "main"
    ]
    verified = 0
    line_shifts = 0
    for e in main_entries:
        decl_id = e["id"]
        rel_file = e["file"]
        line_no = int(e["line"])
        kind = e["kind"]
        exp_axioms = sorted(e.get("axiom_profile", []))
        rrel = e["receipt"]

        dmap = _load_receipt(rrel, receipt_cache, errors, label)
        if dmap is None:
            continue
        got = dmap.get(decl_id)
        if got is None:
            errors.append(f"[{label}] {decl_id} missing from receipt {rrel}")
            continue
        got_kind, got_axioms = got
        if got_kind != kind:
            errors.append(
                f"[{label}] {decl_id} kind mismatch: got={got_kind!r}, expected={kind!r}"
            )
            continue
        if gate_mode:
            extra_ax = set(got_axioms) - set(exp_axioms)
            if extra_ax:
                errors.append(
                    f"[{label}] {decl_id} axiom regression: got={got_axioms}, expected<={exp_axioms}"
                )
                continue
        elif got_axioms != exp_axioms:
            errors.append(
                f"[{label}] {decl_id} axiom mismatch: got={got_axioms}, expected={exp_axioms}"
            )
            continue

        fpath = REPO_ROOT / rel_file
        if not fpath.is_file():
            errors.append(f"[{label}] Missing Lean file {rel_file} (for {decl_id})")
            continue
        if rel_file not in file_cache:
            raw = fpath.read_text(encoding="utf-8")
            file_cache[rel_file] = raw.splitlines()
            if rel_file not in checked_clean_files:
                checked_clean_files.add(rel_file)
                stripped = strip_lean_comments_and_strings(raw)
                m_bad = FORBIDDEN_LEAN_TOKENS_RE.search(stripped)
                if m_bad:
                    bad_ln = stripped[: m_bad.start()].count("\n") + 1
                    errors.append(
                        f"[{label}] Forbidden token `{m_bad.group(1)}` in {rel_file}:{bad_ln}"
                    )

        lines = file_cache[rel_file]
        parts = decl_id.split(".")
        cand_names = [".".join(parts[i:]) for i in range(len(parts))]
        cand_alt = "|".join(re.escape(c) for c in cand_names)
        pat = re.compile(
            rf"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?{re.escape(kind)}\s+"
            rf"(?:_root_\.)?(?:{cand_alt})(?:[\s:({{\[]|$)"
        )
        if not (1 <= line_no <= len(lines) and pat.match(lines[line_no - 1].strip())):
            # Locate declaration in file
            found_lines = [
                idx for idx, ln in enumerate(lines, 1) if pat.match(ln.strip())
            ]
            if not found_lines:
                errors.append(
                    f"[{label}] Declaration {decl_id} ({kind}) not found in {rel_file}"
                )
                continue
            if not gate_mode:
                errors.append(
                    f"[{label}] Line shift for {decl_id} in {rel_file}: manifest={line_no}, disk={found_lines}"
                )
                continue
            line_shifts += 1
        verified += 1

    if line_shifts > 0:
        notices.append(
            f"[{label}] {line_shifts} declaration(s) in {manifest_rel} have harmless line-number shifts on disk (receipts/axioms/names intact)"
        )
    return verified, len(main_entries)


def verify_paper7(gate_mode: bool, errors: list[str], notices: list[str]) -> tuple[int, int]:
    vc_path = PAPERS_DIR / "evolutionary-blueprint-maya-liangzhi/verify_citations.py"
    if not vc_path.is_file():
        errors.append("[paper7] Missing verify_citations.py")
        return 0, 0
    spec = importlib.util.spec_from_file_location("paper7_vc", vc_path)
    vc = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(vc)

    citations = json.loads(vc.CITATIONS_PATH.read_text(encoding="utf-8"))
    p7_errors: list[str] = []
    p7_notices: list[str] = []
    rdecls, rfiles = vc.verify_receipts(citations, p7_errors)
    vc.verify_citations(citations, rdecls, rfiles, gate_mode, p7_errors, p7_notices)
    vc.verify_paper(citations, gate_mode, p7_errors, p7_notices)
    errors.extend(f"[paper7] {e}" for e in p7_errors)
    notices.extend(f"[paper7] {n}" for n in p7_notices)
    return len(citations) - len(p7_errors), len(citations)


def verify_citations_script(
    pid: str, verifier_rel: str, gate_mode: bool, errors: list[str]
) -> tuple[int, int]:
    vpath = REPO_ROOT / verifier_rel
    if not vpath.is_file():
        errors.append(f"[{pid}] Missing verifier script: {verifier_rel}")
        return 0, 0
    flag = "--gate" if gate_mode else "--strict-lines"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(vpath), flag],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or ["exit != 0"]
        errors.append(f"[{pid}] {verifier_rel} {flag} failed (exit {proc.returncode}): {detail[0]}")
        return 0, 1
    try:
        payload = json.loads(proc.stdout)
        cnt = int(payload.get("citations_verified", 0))
        return cnt, cnt
    except Exception:
        return 1, 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Mapping Wisdom Paper Collection.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--gate", action="store_true", help="Refactor-resilient gate mode (default).")
    mode.add_argument("--strict-lines", action="store_true", help="Enforce exact manifest line numbers.")
    args = parser.parse_args(argv)
    gate_mode = not args.strict_lines

    errors: list[str] = []
    notices: list[str] = []

    if not CATALOG_PATH.is_file():
        print(f"Missing {CATALOG_PATH}")
        return 1
    if not README_PATH.is_file():
        print(f"Missing {README_PATH}")
        return 1

    catalog = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
    readme_text = README_PATH.read_text(encoding="utf-8")
    papers = catalog.get("papers", [])
    if not papers:
        errors.append("CATALOG.json has empty 'papers' list")

    receipt_cache: dict[str, dict[str, tuple[str, list[str]]]] = {}
    file_cache: dict[str, list[str]] = {}
    checked_clean_files: set[str] = set()
    checked_manifests: dict[str, tuple[int, int]] = {}
    paper_summaries: list[str] = []

    for p in papers:
        pid = p["id"]
        num = p["series_number"]
        status = p["status"]
        pdir = REPO_ROOT / p["directory"]
        if f"Paper {num}" not in readme_text:
            errors.append(f"papers/README.md missing reference to Paper {num} ({pid})")

        if not pdir.is_dir():
            if status == "on_main":
                errors.append(f"[{pid}] Marked on_main but directory missing: {p['directory']}")
            else:
                if not p.get("branch") or not p.get("commit"):
                    errors.append(f"[{pid}] Queued entry missing branch/commit provenance")
                paper_summaries.append(f"  - {pid} (Paper {num}, {p['row']}): QUEUED ({p.get('branch')} @ {p.get('commit')})")
            continue

        # Directory exists on disk -> verify manuscripts & verifier & manifest
        for ms in p.get("manuscripts", []):
            mspath = REPO_ROOT / ms
            if not mspath.is_file() or mspath.stat().st_size == 0:
                errors.append(f"[{pid}] Missing or empty manuscript: {ms}")

        verifier_rel = p.get("verifier")
        if not verifier_rel or not (REPO_ROOT / verifier_rel).is_file():
            errors.append(f"[{pid}] Missing verifier script: {verifier_rel}")

        mkind = p.get("manifest_kind")
        mrel = p.get("manifest")
        if mkind == "paper7_citations_json":
            v_ok, v_tot = verify_paper7(gate_mode, errors, notices)
            paper_summaries.append(f"  - {pid} (Paper {num}, {p['row']}): PRESENT ({v_ok}/{v_tot} Lean decls verified)")
        elif mkind == "citations_json_script":
            v_ok, v_tot = verify_citations_script(pid, verifier_rel or "", gate_mode, errors)
            paper_summaries.append(f"  - {pid} (Paper {num}, {p['row']}): PRESENT ({v_ok}/{v_tot} Lean decls verified)")
        elif mkind == "citation_manifest_v1":
            if mrel not in checked_manifests:
                checked_manifests[mrel] = verify_citation_manifest_v1(
                    mrel, p["row"], gate_mode, receipt_cache, file_cache, checked_clean_files, errors, notices
                )
            v_ok, v_tot = checked_manifests[mrel]
            paper_summaries.append(f"  - {pid} (Paper {num}, {p['row']}): PRESENT ({v_ok}/{v_tot} shared main decls verified)")
        else:
            errors.append(f"[{pid}] Unknown manifest_kind: {mkind!r}")

    print("=== Mapping Wisdom Paper Collection Verification Report ===")
    print(f"Mode              : {'gate' if gate_mode else 'strict-lines'}")
    print(f"Catalog           : {CATALOG_PATH} ({len(papers)} papers registered)")
    print(f"Verified receipts : {len(receipt_cache)} (all checked on disk)")
    print("Papers:")
    for line in paper_summaries:
        print(line)
    print(f"Notices           : {len(notices)}")
    for n in notices:
        print(f"  [NOTICE] {n}")
    print(f"Errors            : {len(errors)}")
    for e in errors:
        print(f"  [FAIL] {e}")
    if errors:
        return 1
    print("Status            : PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
