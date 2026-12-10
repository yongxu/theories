#!/usr/bin/env python3
"""-B -O-safe citation, exact #L anchor, Lean receipt SHA-256, broken-link,
historical-source, and firewall verifier for Row FP1.

Zero bare `assert` statements and zero literal home paths.
Compatible with `papers/verify_collection.py --gate` and `--strict-lines`.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from papers.paperkit import lean as paperkit_lean  # noqa: E402
from papers.paperkit import receipts as paperkit_receipts  # noqa: E402

PAPER_ZH = HERE / "paper-zh.md"
PAPER_EN = HERE / "paper-en.md"
PAPER_README = HERE / "README.md"
CITATIONS_PATH = HERE / "citations.json"
PAPER_JSON = HERE / "paper.json"
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"

EXPECTED_TOOLCHAIN = paperkit_lean.EXPECTED_TOOLCHAIN
FORBIDDEN_LEAN_TOKENS_RE = paperkit_lean.FORBIDDEN_TOKENS_RE
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#?\s]+)(?:#([^)\s]+))?\)")
LINE_HASH_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "FP1 verification check failed")


def _decl_matches_line(line: str, full_name: str, kind: str) -> bool:
    parts = full_name.split(".")
    candidates = [".".join(parts[i:]) for i in range(len(parts))]
    kw = re.escape(kind)
    for cand in candidates:
        pat = re.compile(
            rf"(?:^|\s)(?:{kw}|lemma)\s+{re.escape(cand)}(?:\s|\(|\[|\{{|:|$)"
        )
        if pat.search(line):
            return True
    return False


def check_markdown_links(
    md_path: Path,
    file_lines: dict[Path, list[str]],
    gate_mode: bool,
    notices: list[str],
    errors: list[str],
) -> int:
    text = md_path.read_text(encoding="utf-8")
    checked = 0
    for m in MD_LINK_RE.finditer(text):
        raw_target = m.group(1)
        frag = m.group(2)
        if "://" in raw_target or raw_target.startswith("mailto:"):
            continue
        target = (md_path.parent / raw_target).resolve()
        if not target.exists():
            errors.append(
                f"Broken relative link in {md_path.relative_to(REPO_ROOT)}: {raw_target}"
            )
            continue
        checked += 1
        if frag and target.is_file() and target.suffix == ".lean":
            lm = LINE_HASH_RE.match(frag)
            if lm:
                lines = file_lines.setdefault(
                    target, target.read_text(encoding="utf-8").splitlines()
                )
                start_ln = int(lm.group(1))
                end_ln = int(lm.group(2) or start_ln)
                if start_ln < 1 or end_ln > len(lines) or start_ln > end_ln:
                    msg = (
                        f"Out-of-bounds line fragment #{frag} in "
                        f"{md_path.relative_to(REPO_ROOT)} -> {target.relative_to(REPO_ROOT)} "
                        f"(max {len(lines)})"
                    )
                    if gate_mode:
                        notices.append(msg)
                    else:
                        errors.append(msg)
    return checked


def verify(gate_mode: bool = True) -> dict[str, object]:
    errors: list[str] = []
    notices: list[str] = []

    for req_file in (PAPER_ZH, PAPER_EN, PAPER_README, CITATIONS_PATH, PAPER_JSON):
        require(req_file.is_file(), f"Missing required file: {req_file.relative_to(REPO_ROOT)}")

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(
        citations.get("toolchain") == EXPECTED_TOOLCHAIN,
        f"Unexpected toolchain in citations.json: {citations.get('toolchain')!r}",
    )
    require(
        citations.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "overall_certification must be NEVER_CERTIFIED_BY_FINITE_LOGS",
    )

    # 1. Verify paper.json
    pjson = json.loads(PAPER_JSON.read_text(encoding="utf-8"))
    for forbidden_key in ("id", "series_number"):
        if forbidden_key in pjson and pjson[forbidden_key] not in (None, ""):
            errors.append(f"paper.json must omit {forbidden_key!r} for auto-numbering")
    for field in ("title", "language", "row", "status", "manuscripts", "manifest_kind", "manifest", "verifier", "notes"):
        if not pjson.get(field):
            errors.append(f"paper.json missing required field {field!r}")
    for ms in pjson.get("manuscripts", []):
        if not (REPO_ROOT / ms).is_file():
            errors.append(f"paper.json manuscript missing on disk: {ms}")

    # 2. Verify Lean receipts and load declaration maps
    receipt_dmaps: dict[str, dict[str, tuple[str, list[str]]]] = {}
    for rkey, rmeta in citations.get("receipts", {}).items():
        rrel = rmeta.get("path", "")
        rpath = REPO_ROOT / rrel
        if not rpath.is_file():
            errors.append(f"Missing receipt {rkey}: {rrel}")
            continue
        actual_sha = paperkit_lean.sha256_file(rpath)
        expected_sha = rmeta.get("sha256", "")
        if actual_sha != expected_sha:
            errors.append(
                f"Receipt SHA-256 mismatch for {rkey} ({rrel}): {actual_sha} != {expected_sha}"
            )
        rec_errors: list[str] = []
        _data, dmap = paperkit_receipts.load_receipt(
            rrel,
            repo_root=REPO_ROOT,
            lean_root=LEAN_ROOT,
            expected_toolchain=EXPECTED_TOOLCHAIN,
            errors=rec_errors,
            label=rkey,
        )
        errors.extend(rec_errors)
        if dmap is not None:
            receipt_dmaps[rkey] = dmap

    # 3. Verify all anchors C01-C40
    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    en_text = PAPER_EN.read_text(encoding="utf-8")
    file_lines: dict[Path, list[str]] = {}
    checked_clean: set[Path] = set()
    citations_verified = 0

    anchors = citations.get("anchors", [])
    require(len(anchors) == 40, f"Expected 40 anchors, found {len(anchors)}")

    for a in anchors:
        aid = a["id"]
        rkey = a["receipt"]
        full_name = a["full_name"]
        short_name = full_name.split(".")[-1]
        kind = a["kind"]
        line_no = int(a["line"])
        expected_axioms = sorted(str(x) for x in a.get("axioms", []))
        fpath = REPO_ROOT / a["file"]

        if not fpath.is_file():
            errors.append(f"[{aid}] Missing source file: {a['file']}")
            continue

        if fpath not in checked_clean:
            raw_src = fpath.read_text(encoding="utf-8")
            masked = paperkit_lean.mask(raw_src, mask_strings=True)
            bad = FORBIDDEN_LEAN_TOKENS_RE.findall(masked)
            if bad:
                errors.append(f"[{aid}] Forbidden Lean tokens in {a['file']}: {sorted(set(bad))}")
            file_lines[fpath] = raw_src.splitlines()
            checked_clean.add(fpath)

        dmap = receipt_dmaps.get(rkey)
        if dmap is None or full_name not in dmap:
            errors.append(f"[{aid}] Declaration {full_name} missing in receipt {rkey}")
            continue

        rec_kind, rec_axioms = dmap[full_name]
        if rec_kind != kind:
            errors.append(f"[{aid}] Kind mismatch for {full_name}: {rec_kind!r} != {kind!r}")
        if sorted(rec_axioms) != expected_axioms:
            errors.append(
                f"[{aid}] Axiom mismatch for {full_name}: {sorted(rec_axioms)} != {expected_axioms}"
            )

        lines = file_lines[fpath]
        line_ok = 1 <= line_no <= len(lines) and _decl_matches_line(
            lines[line_no - 1], full_name, kind
        )
        if not line_ok:
            found_at = [
                idx + 1
                for idx, ln in enumerate(lines)
                if _decl_matches_line(ln, full_name, kind)
            ]
            if not found_at:
                errors.append(f"[{aid}] Declaration {full_name} not found in {a['file']}")
                continue
            msg = (
                f"[{aid}] Line drift for {full_name} in {a['file']}: "
                f"recorded L{line_no}, live L{found_at[0]}"
            )
            if gate_mode:
                notices.append(msg)
            else:
                errors.append(msg)

        for label, text in (("paper-zh.md", zh_text), ("paper-en.md", en_text)):
            if aid not in text:
                errors.append(f"[{aid}] Anchor ID missing from {label}")
            if short_name not in text:
                errors.append(f"[{aid}] Symbol {short_name} missing from {label}")

        citations_verified += 1

    # 4. Verify historical sources exist on disk
    hs_list = citations.get("historical_sources", [])
    hs_verified = 0
    for rel in hs_list:
        if not (REPO_ROOT / rel).is_file():
            errors.append(f"Missing historical source: {rel}")
        else:
            hs_verified += 1

    # 5. Verify markdown links
    links_checked = 0
    for md in (PAPER_ZH, PAPER_EN, PAPER_README):
        links_checked += check_markdown_links(md, file_lines, gate_mode, notices, errors)

    # 6. Verify mandatory epistemic firewall & honest defeat markers
    required_markers = [
        "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "验 ⊭",
        "独 ⊭",
        "UE31b",
        "LA2",
        "EX1",
    ]
    for label, text in (("paper-zh.md", zh_text), ("paper-en.md", en_text)):
        for marker in required_markers:
            if marker not in text:
                errors.append(f"Missing required epistemic/defeat marker {marker!r} in {label}")

    status = "PASS" if not errors else "FAIL"
    return {
        "row": "FP1",
        "mode": "gate" if gate_mode else "strict-lines",
        "status": status,
        "citations_verified": citations_verified,
        "total_anchors": len(anchors),
        "historical_sources_verified": hs_verified,
        "links_checked": links_checked,
        "notices": notices,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Row FP1 paper citations and receipts.")
    mode_group = parser.add_mutually_exclusive_group()
    mode_group.add_argument("--gate", action="store_true", help="Gate mode (tolerate pure line shifts as notices).")
    mode_group.add_argument("--strict-lines", action="store_true", help="Strict line-number mode.")
    args = parser.parse_args(argv)
    gate_mode = not args.strict_lines

    result = verify(gate_mode=gate_mode)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
