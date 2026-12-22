#!/usr/bin/env python3
"""Zero-dependency, -B -O-safe verifier for the Impermanence, Becoming & Living Intelligence paper.

Verifies:
1. All relative markdown links and `#L<line>` fragments (plus identifier-at-line match).
2. All Lean declaration anchors in citations.json.
3. Empirical anchors (CCD1, MAB1, HVW1, TESTS.md) and THEWAY.md zero-Lean firewall.
4. Zero host path leaks.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)#?\s]+)(?:#([^)\s]+))?\)")
LINE_HASH_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")
IDENT_RE = re.compile(r"^`([A-Za-z_][A-Za-z0-9_.]*)`$")
DECL_LINE_RE = re.compile(
    r"^(?:(?:noncomputable|protected)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s"
)
FORBIDDEN_PATHS = (
    "/" + "Users" + "/",
    "/" + "home" + "/",
    "C:" + "\\",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def decl_matches_line(line: str, full_name: str, kind: str) -> bool:
    parts = full_name.split(".")
    candidates = [".".join(parts[i:]) for i in range(len(parts))]
    kw = re.escape(kind)
    for cand in candidates:
        pat = re.compile(rf"(?:^|\s)(?:{kw}|lemma)\s+{re.escape(cand)}(?:\s|\(|\[|\{{|:|$)")
        if pat.search(line):
            return True
    return False


def check_markdown_links(md_path: Path, strict: bool, errors: list[str]) -> int:
    text = md_path.read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATHS:
        if bad in text:
            errors.append(f"Host path leak {bad!r} in {md_path.relative_to(REPO_ROOT)}")
    checked = 0
    for m in MD_LINK_RE.finditer(text):
        label, raw_target, frag = m.group(1), m.group(2), m.group(3)
        if "://" in raw_target or raw_target.startswith("mailto:"):
            continue
        target = (md_path.parent / raw_target).resolve()
        if not target.exists():
            errors.append(f"Broken relative link in {md_path.name}: {raw_target}")
            continue
        checked += 1
        if strict and frag and target.is_file() and target.suffix == ".lean":
            lm = LINE_HASH_RE.match(frag)
            if lm:
                ln = int(lm.group(1))
                lines = target.read_text(encoding="utf-8").splitlines()
                if ln < 1 or ln > len(lines):
                    errors.append(
                        f"Out-of-range Lean line anchor {raw_target}#{frag} in {md_path.name}"
                    )
                else:
                    im = IDENT_RE.match(label.strip())
                    if im:
                        ident = im.group(1).split(".")[-1]
                        if ident not in lines[ln - 1]:
                            errors.append(
                                f"Identifier {ident!r} not found at {raw_target}#L{ln} in {md_path.name}: {lines[ln - 1]!r}"
                            )
                    elif not DECL_LINE_RE.match(lines[ln - 1]):
                        errors.append(
                            f"Link {label!r} in {md_path.name} points at {raw_target}#L{ln}, "
                            f"which starts no declaration: {lines[ln - 1]!r}"
                        )
    return checked


def verify_citations(strict: bool) -> dict:
    errors: list[str] = []
    citations = json.loads((HERE / "citations.json").read_text(encoding="utf-8"))

    link_count = 0
    for fname in ("README.md", "paper-zh.md", "paper-en.md"):
        p = HERE / fname
        require(p.is_file(), f"Missing {fname}")
        link_count += check_markdown_links(p, strict=strict, errors=errors)

    lean_checked = 0
    for anchor in citations["lean_anchors"]:
        rel = anchor["file"]
        fpath = REPO_ROOT / rel
        if not fpath.is_file():
            errors.append(f"Missing Lean file for {anchor['id']}: {rel}")
            continue
        lines = fpath.read_text(encoding="utf-8").splitlines()
        ln = int(anchor["line"])
        if ln < 1 or ln > len(lines):
            errors.append(f"Line out of range for {anchor['id']}: {rel}:{ln}")
            continue
        if not decl_matches_line(lines[ln - 1], anchor["decl"], anchor["kind"]):
            errors.append(
                f"Decl mismatch at {anchor['id']} ({rel}:{ln}): expected {anchor['kind']} {anchor['decl']}, got {lines[ln - 1]!r}"
            )
        lean_checked += 1

    ea = citations["empirical_anchors"]
    ccd = json.loads((REPO_ROOT / ea["ccd1_results"]["file"]).read_text(encoding="utf-8"))
    require(ccd.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "CCD1 certification firewall mismatch")
    require(ccd["total_entries"] == ea["ccd1_results"]["total_entries"], "CCD1 total_entries mismatch")
    require(ccd["verdict_summary"]["pass_count"] == ea["ccd1_results"]["pass_count"], "CCD1 pass_count mismatch")
    require(ccd["verdict_summary"]["defeated_count"] == ea["ccd1_results"]["defeated_count"], "CCD1 defeated_count mismatch")

    for key in ("mab1_results", "hvw1_readme", "tests_ledger"):
        spec = ea[key]
        fpath = REPO_ROOT / spec["file"]
        require(fpath.is_file(), f"Missing {spec['file']}")
        txt = fpath.read_text(encoding="utf-8")
        for marker in spec.get("required_markers", []):
            require(marker in txt, f"{spec['file']} missing expected marker {marker!r}")

    theway = (REPO_ROOT / "THEWAY.md").read_text(encoding="utf-8")
    require(".lean" not in theway.lower(), "THEWAY.md must contain zero .lean links")
    require("Dao." not in theway and "Becoming." not in theway, "THEWAY.md must contain zero Dao./Becoming. identifiers")

    if errors:
        raise ValueError("\n".join(errors))

    return {
        "ok": True,
        "markdown_links_checked": link_count,
        "lean_anchors_checked": lean_checked,
        "empirical_and_firewall_checks": 5,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--strict", action="store_true", help="Verify exact Lean line anchors")
    args = parser.parse_args()
    summary = verify_citations(strict=args.strict)
    print(json.dumps(summary, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
