#!/usr/bin/env python3
"""Zero-dependency, -B -O-safe verifier for the Nature of Attention & Compression paper.

Verifies:
1. All relative markdown links and `#L<line>` fragments in README.md, paper-zh.md, paper-en.md.
2. All Lean declaration anchors in citations.json against exact file lines and purity rules.
3. All spec/empirical JSON counts & readonly_ui_lens_only / firewall invariants.
4. Zero host home-path leaks.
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
    return checked


def verify_citations(strict: bool) -> dict:
    errors: list[str] = []
    citations = json.loads((HERE / "citations.json").read_text(encoding="utf-8"))

    # 1. Check markdown files
    link_count = 0
    for fname in ("README.md", "paper-zh.md", "paper-en.md"):
        p = HERE / fname
        require(p.is_file(), f"Missing {fname}")
        link_count += check_markdown_links(p, strict=strict, errors=errors)

    # 2. Check Lean anchors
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

    # 3. Check spec and empirical anchors
    sa = citations["spec_and_empirical_anchors"]
    kx = json.loads((REPO_ROOT / sa["kangxi_214_operators"]["file"]).read_text(encoding="utf-8"))
    kmeta = kx["meta"]
    require(kmeta.get("readonly_ui_lens_only") is True, "kangxi must remain readonly_ui_lens_only")
    require(kmeta.get("never_enters_kernel_or_solver") is True, "kangxi must never enter kernel")
    require(kmeta["counts"]["total_radicals"] == sa["kangxi_214_operators"]["total_radicals"], "kangxi total_radicals mismatch")
    require(kmeta["counts"]["cognate_roots"] == sa["kangxi_214_operators"]["cognate_roots"], "kangxi cognate_roots mismatch")
    require(kmeta["counts"]["canon_05_and_seed_glyphs"] == sa["kangxi_214_operators"]["canon_05_and_seed_glyphs"], "kangxi 91-glyph mismatch")

    cd = json.loads((REPO_ROOT / sa["compound_dynamics_v1"]["file"]).read_text(encoding="utf-8"))
    require(cd.get("readonly_ui_lens_only") is True, "compound_dynamics_v1 must remain readonly_ui_lens_only")
    require(cd.get("never_enters_kernel_or_solver") is True, "compound_dynamics_v1 must never enter kernel")

    res = json.loads((REPO_ROOT / sa["ccd1_results"]["file"]).read_text(encoding="utf-8"))
    require(res.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "CCD1 certification firewall mismatch")
    require(res["total_entries"] == sa["ccd1_results"]["total_entries"], "CCD1 total_entries mismatch")
    require(res["verdict_summary"]["pass_count"] == sa["ccd1_results"]["pass_count"], "CCD1 pass_count mismatch")
    require(res["verdict_summary"]["defeated_count"] == sa["ccd1_results"]["defeated_count"], "CCD1 defeated_count mismatch")

    if errors:
        raise ValueError("\n".join(errors))

    return {
        "ok": True,
        "markdown_links_checked": link_count,
        "lean_anchors_checked": lean_checked,
        "spec_and_empirical_anchors_checked": 3,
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
