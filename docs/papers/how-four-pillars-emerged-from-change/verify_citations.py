#!/usr/bin/env python3
"""Self-contained, `-B -O`-safe citation verifier for Row FP1.

The paper cites Lean sources, receipts and drafts that left the working tree at the v1.0
cutover. They are read straight from the read-only tag named in `citations.json`
(`archive.ref`), which must still resolve to `archive.commit`. No checkout is needed, but
a clone without that tag cannot run this check, and then it fails instead of passing.

Verifies:
1. The archive tag, and the paper.json / citations.json fields.
2. Each receipt: SHA-256, status, toolchain, and the SHA-256 of every source it lists.
3. Each anchor: declaration at its recorded line, kind and axioms in the receipt, no
   forbidden token in the source, and the same pointer in both papers' tables.
4. Every `archive/v1-final:<path>#L...` pointer in the text.
5. Links into the current tree. `--strict` also checks that a `[`Name`](X.lean#L..)`
   link points at lines containing that declaration's name.
6. The epistemic markers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
MANUSCRIPTS = ("paper-zh.md", "paper-en.md")
LEAN_ROOT = "experiments/integrated-correction/general-framework/generative-basis/lean/"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
EXPECTED_ANCHORS = 40
FORBIDDEN_LEAN_TOKENS_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")
LEAN_NONCODE_RE = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)#?\s]+)(?:#([^)\s]+))?\)")
ARCHIVE_PTR_RE = re.compile(r"`archive/v1-final:([^`#]+)(?:#L(\d+)(?:-L(\d+))?)?`")
TABLE_ROW_RE = re.compile(r"^\|\s*`(C\d\d)`\s*\|.*$", re.M)
LINE_HASH_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")
IDENT_RE = re.compile(r"^`([A-Za-z_][A-Za-z0-9_.]*)`$")
REQUIRED_MARKERS = ("NEVER_CERTIFIED_BY_FINITE_LOGS", "验 ⊭", "独 ⊭", "UE31b", "LA2", "EX1")


def git(*args: str, stdin: bytes | None = None) -> bytes:
    proc = subprocess.run(["git", "-C", str(REPO_ROOT), *args], input=stdin, capture_output=True)
    if proc.returncode != 0:
        raise ValueError(f"git {' '.join(args)} failed: {proc.stderr.decode(errors='replace').strip()}")
    return proc.stdout


class Archive:
    """Blobs of one commit, fetched in batches through a single `git cat-file` call."""

    def __init__(self, commit: str) -> None:
        self.commit = commit
        self.blobs: dict[str, bytes | None] = {}

    def fetch(self, paths) -> None:
        todo = sorted(set(paths) - self.blobs.keys())
        if not todo:
            return
        out = git("cat-file", "--batch", stdin="".join(f"{self.commit}:{p}\n" for p in todo).encode())
        pos = 0
        for path in todo:
            eol = out.index(b"\n", pos)
            header = out[pos:eol]
            pos = eol + 1
            if header.endswith(b" missing"):
                self.blobs[path] = None
                continue
            _oid, kind, size = header.split()
            self.blobs[path] = out[pos : pos + int(size)] if kind == b"blob" else None
            pos += int(size) + 1

    def get(self, path: str) -> bytes | None:
        self.fetch([path])
        return self.blobs[path]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_noncode(src: str) -> str:
    """Drop strings, line comments and nested block comments."""
    out: list[str] = []
    pos = 0
    while m := LEAN_NONCODE_RE.search(src, pos):
        out.append(src[pos : m.start()] + " ")
        pos = m.end()
        if m.group() == "/-":
            depth = 1
            while depth:
                d = re.compile(r"/-|-/").search(src, pos)
                if d is None:
                    return "".join(out)
                depth += 1 if d.group() == "/-" else -1
                pos = d.end()
    return "".join(out) + src[pos:]


def decl_on_line(line: str, full_name: str, kind: str) -> bool:
    parts = full_name.split(".")
    names = "|".join(re.escape(".".join(parts[i:])) for i in range(len(parts)))
    return re.search(rf"(?:^|\s)(?:{re.escape(kind)}|lemma)\s+(?:{names})(?:[\s(\[{{:]|$)", line) is not None


def receipt_decls(data: dict) -> dict[str, tuple[str, list[str]]]:
    """`full name -> (kind, sorted axioms)` for both receipt layouts used by this paper."""
    decls: dict[str, tuple[str, list[str]]] = {}
    modules = data["modules"]
    if isinstance(modules, dict):
        for mod in modules.values():
            for name, info in mod["authored"].items():
                decls[name] = (info["kind"], sorted(info["axioms"]))
        return decls
    for mod in modules:
        by_name = mod.get("axiom_dependencies") or {}
        for d in mod["declarations"]:
            axioms = d.get("axioms")
            if axioms is None:
                axioms = by_name.get(d["name"], ["<not recorded in receipt>"])
            decls[d["name"]] = (d["kind"], sorted(axioms))
    return decls


def check_receipts(citations: dict, arc: Archive, errors: list[str]) -> tuple[dict, int]:
    maps: dict[str, dict] = {}
    sources = 0
    for key, meta in citations["receipts"].items():
        raw = arc.get(meta["path"])
        if raw is None:
            errors.append(f"[{key}] Receipt missing from archive: {meta['path']}")
            continue
        if sha256(raw) != meta["sha256"]:
            errors.append(f"[{key}] Receipt SHA-256 mismatch: {sha256(raw)} != {meta['sha256']}")
        data = json.loads(raw)
        if data.get("status") != "passed":
            errors.append(f"[{key}] Receipt status {data.get('status')!r} != 'passed'")
        if data.get("toolchain") != EXPECTED_TOOLCHAIN:
            errors.append(f"[{key}] Receipt toolchain {data.get('toolchain')!r} != {EXPECTED_TOOLCHAIN!r}")
        paths = {k: LEAN_ROOT + p for k, p in data["source_paths"].items()}
        arc.fetch(paths.values())
        for k, path in paths.items():
            blob = arc.get(path)
            if blob is None or sha256(blob) != data["source_sha256"].get(k):
                errors.append(f"[{key}] Source missing or changed since the receipt: {path}")
            sources += 1
        maps[key] = receipt_decls(data)
        if any("sorry" in ax.lower() for _kind, axs in maps[key].values() for ax in axs):
            errors.append(f"[{key}] Receipt reports sorryAx")
    return maps, sources


def check_anchors(citations: dict, maps: dict, arc: Archive, texts: dict[str, str], errors: list[str]) -> int:
    anchors = citations["anchors"]
    if len(anchors) != EXPECTED_ANCHORS:
        errors.append(f"Expected {EXPECTED_ANCHORS} anchors, found {len(anchors)}")
    arc.fetch(a["file"] for a in anchors)
    rows = {name: {m.group(1): m.group(0) for m in TABLE_ROW_RE.finditer(t)} for name, t in texts.items()}
    scanned: set[str] = set()
    for a in anchors:
        aid, full_name, line_no = a["id"], a["full_name"], int(a["line"])
        blob = arc.get(a["file"])
        if blob is None:
            errors.append(f"[{aid}] Source missing from archive: {a['file']}")
            continue
        src = blob.decode("utf-8")
        if a["file"] not in scanned:
            scanned.add(a["file"])
            if bad := sorted(set(FORBIDDEN_LEAN_TOKENS_RE.findall(strip_noncode(src)))):
                errors.append(f"[{aid}] Forbidden Lean tokens in {a['file']}: {bad}")
        lines = src.splitlines()
        if not (1 <= line_no <= len(lines) and decl_on_line(lines[line_no - 1], full_name, a["kind"])):
            found = [i for i, ln in enumerate(lines, 1) if decl_on_line(ln, full_name, a["kind"])]
            errors.append(f"[{aid}] {full_name} is not at L{line_no} of {a['file']}; found at {found}")
        recorded = maps.get(a["receipt"], {}).get(full_name)
        if recorded != (a["kind"], sorted(a["axioms"])):
            errors.append(f"[{aid}] Receipt {a['receipt']} records {recorded} for {full_name}")
        pointer = f"`archive/v1-final:{a['file']}#L{line_no}`"
        for name in texts:
            row = rows[name].get(aid, "")
            if f"`{full_name}`" not in row or pointer not in row:
                errors.append(f"[{aid}] Table row in {name} does not name {full_name} at L{line_no}")
    return len(anchors)


def check_archive_pointers(texts: dict[str, str], arc: Archive, errors: list[str]) -> int:
    found = [(name, m) for name, text in texts.items() for m in ARCHIVE_PTR_RE.finditer(text)]
    arc.fetch(m.group(1) for _name, m in found)
    for name, m in found:
        blob = arc.get(m.group(1))
        if blob is None:
            errors.append(f"Archive pointer in {name} names no file: {m.group(0)}")
        elif m.group(2):
            start, end = int(m.group(2)), int(m.group(3) or m.group(2))
            if not 1 <= start <= end <= len(blob.decode("utf-8").splitlines()):
                errors.append(f"Archive pointer in {name} is out of range: {m.group(0)}")
    return len(found)


def check_live_links(texts: dict[str, str], strict: bool, errors: list[str]) -> int:
    checked = 0
    for name, text in texts.items():
        for m in MD_LINK_RE.finditer(text):
            label, raw_target, frag = m.groups()
            if "://" in raw_target or raw_target.startswith("mailto:"):
                continue
            target = (HERE / raw_target).resolve()
            if not target.exists():
                errors.append(f"Broken relative link in {name}: {raw_target}")
                continue
            checked += 1
            lm = LINE_HASH_RE.match(frag or "")
            if not (lm and target.suffix == ".lean"):
                continue
            lines = target.read_text(encoding="utf-8").splitlines()
            start, end = int(lm.group(1)), int(lm.group(2) or lm.group(1))
            if not 1 <= start <= end <= len(lines):
                errors.append(f"Out-of-range link in {name}: {raw_target}#{frag}")
            elif strict and (im := IDENT_RE.match(label.strip())):
                ident = im.group(1).split(".")[-1]
                if not re.search(rf"\b{re.escape(ident)}\b", "\n".join(lines[start - 1 : end])):
                    errors.append(f"{ident!r} not found at {raw_target}#{frag} in {name}")
    return checked


def verify(strict: bool = False) -> dict[str, object]:
    errors: list[str] = []
    citations = json.loads((HERE / "citations.json").read_text(encoding="utf-8"))
    paper = json.loads((HERE / "paper.json").read_text(encoding="utf-8"))
    texts = {n: (HERE / n).read_text(encoding="utf-8") for n in (*MANUSCRIPTS, "README.md")}
    papers = {n: texts[n] for n in MANUSCRIPTS}

    ref, commit = citations["archive"]["ref"], citations["archive"]["commit"]
    actual = git("rev-parse", "--verify", f"{ref}^{{commit}}").decode().strip()
    if actual != commit:
        raise ValueError(f"{ref} resolves to {actual}, expected {commit}")
    arc = Archive(commit)

    if citations.get("toolchain") != EXPECTED_TOOLCHAIN:
        errors.append(f"Unexpected toolchain in citations.json: {citations.get('toolchain')!r}")
    if citations.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        errors.append("overall_certification must be NEVER_CERTIFIED_BY_FINITE_LOGS")
    for field in ("title", "language", "row", "status", "manifest_kind", "notes"):
        if not paper.get(field):
            errors.append(f"paper.json missing required field {field!r}")
    for rel in (*paper["manuscripts"], paper["manifest"], paper["verifier"]):
        if not (REPO_ROOT / rel).is_file():
            errors.append(f"paper.json names a missing file: {rel}")

    maps, sources = check_receipts(citations, arc, errors)
    anchors = check_anchors(citations, maps, arc, papers, errors)
    history = citations["historical_sources"]
    arc.fetch(history)
    errors.extend(f"Missing historical source: {p}" for p in history if arc.get(p) is None)
    pointers = check_archive_pointers(texts, arc, errors)
    links = check_live_links(texts, strict, errors)
    for name, text in papers.items():
        errors.extend(f"Missing marker {mk!r} in {name}" for mk in REQUIRED_MARKERS if mk not in text)

    return {
        "row": "FP1",
        "mode": "strict" if strict else "default",
        "status": "FAIL" if errors else "PASS",
        "archive": f"{ref} @ {commit[:12]}",
        "anchors_checked": anchors,
        "receipt_sources_checked": sources,
        "historical_sources_checked": len(history),
        "archive_pointers_checked": pointers,
        "links_checked": links,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify the citations of Row FP1.")
    parser.add_argument("--strict", action="store_true", help="Also check names at live Lean line links.")
    args = parser.parse_args(argv)
    result = verify(strict=args.strict)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
