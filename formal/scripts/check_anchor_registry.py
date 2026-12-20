#!/usr/bin/env python3
"""Lean anchor registry gate: every Lean name cited by wen/ and docs/papers must resolve.

Pure Python 3 standard library only, zero Lean compilation, safe under `python3 -B -O`
(zero bare `assert` statements; errors are accumulated explicitly).

Consumers (`wen/spec`, `wen/bridge`, `wen/crates`, `wen/web`, `wen/referee-py`,
`docs/papers/*/citations.json`) cite names such as `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`
or `Wen4TraceSoundness.runGlyphSeqAppend`. Each cited name is resolved against declarations
parsed from `formal/Dao/**/*.lean` and `wen/proofs/*.lean`:

1. `exact`         - the full name is declared (theorem, def, structure, constructor, field, ...);
2. `module`        - the name is a module (`Dao.Core.Kernel.Observation`) or a namespace prefix;
3. `module_elided` - the consumer convention `Dao.<Layer>.<Rest>` names `Dao.<Layer>.<Module>.<Rest>`
                     for exactly one module of that layer (e.g. `Dao.Core.OrderedScale.le` is the
                     field `Dao.Core.Dissipation.OrderedScale.OrderedScale.le`).

Anything else is unresolved and fails the gate (exit 1), unless it is in `ALLOWLIST` below: a short,
reviewed list of names that are deliberately not Lean declarations (abstract type-theory canon
markers) or that are recorded `unmapped_yet` placeholders still owed a Lean counterpart. Allowlisted
names are reported and written to the registry under `allowlisted`, never as resolved. An allowlist
entry that starts to resolve or is no longer cited is a warning (remove it).

Rust `#[cfg(test)]` items are not scanned: their strings are test inputs (deliberately malformed
names included), not production citations.

Resolved theorems/defs under `formal/Dao/**` are checked against the exhaustive
`Lean.collectAxioms` sweep in `formal/Dao/Test/Audit.lean` invoked by `Axioms.lean`:
- `kernel_audited`       - only when backed by a fresh `--audit-manifest` matching live SHA-256s;
- `sweep_covered_static` - covered statically by `Axioms.lean`'s `Lean.collectAxioms` sweep +
                           rank-barrel/quarantine import;
- `unregistered`         - not covered by `Axioms.lean` (warning; failure under `--strict-axioms`);
- `resolved`             - non-`formal/Dao/` Lean declarations (e.g. `wen/proofs/*.lean`).

`--write-registry` writes the canonical `wen/spec/lean_anchor_registry.json`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

if __package__:
    from .check_architecture import invokes_audit, scrub_lean_comments_and_strings
else:
    from check_architecture import invokes_audit, scrub_lean_comments_and_strings

CONSUMER_GLOBS: tuple[str, ...] = (
    "wen/spec/*.json",
    "wen/bridge/*.py",
    "wen/crates/*/src/**/*.rs",
    "wen/web/*.mjs",
    "wen/referee-py/*.py",
    "docs/papers/*/citations.json",
)
LEAN_GLOBS: tuple[str, ...] = ("formal/Dao/**/*.lean", "wen/proofs/*.lean")
REGISTRY_REL = "wen/spec/lean_anchor_registry.json"
SINGLE_QUOTE_SUFFIXES = frozenset({".mjs", ".js", ".py"})
AXIOMS_REL = "formal/Dao/Test/Axioms.lean"
ANCHOR_ROOTS: tuple[str, ...] = ("Dao", "Wen4TraceSoundness", "SeedMachineSoundness")

# Names cited on purpose without a Lean declaration of that name. Each entry: (category, rationale).
CANON_MARKER = "abstract_canon_marker"
UNMAPPED_YET = "unmapped_yet"
ALLOWLIST: dict[str, tuple[str, str]] = {
    "Dao.Core.Carrier": (CANON_MARKER, "域: a carrier type `X : Sort u`; Lean's universe of types, no Dao declaration"),
    "Dao.Core.Morphism": (CANON_MARKER, "映: a function type `X -> Y`; Lean's built-in arrow"),
    "Dao.Core.Product": (CANON_MARKER, "合/以: `X × Y` / `P ∧ Q`; Lean core `Prod` / `And`"),
    "Dao.Core.Product.intro": (CANON_MARKER, "合证: `And.intro : P -> Q -> P ∧ Q`; Lean core"),
    "Dao.Core.Identity": (CANON_MARKER, "同: `x = y`; Lean core `Eq`"),
    "Dao.Core.Negation": (CANON_MARKER, "非: `¬P := P -> False`; Lean core `Not`"),
    "Dao.Core.Dynamics": (CANON_MARKER, "动: an endomap `T : X -> X`; no single Dao declaration (not `Dao.Analysis.Dynamics`)"),
    "Dao.Core.FixedPoint": (CANON_MARKER, "极: least/greatest fixed points as a family; stated per use in the Lean, no one declaration"),
    "Dao.Core.Modal": (CANON_MARKER, "者: the quantifier/comprehension family `{x // P x}`; Lean core `Subtype`, no Dao module"),
    "Dao.Core.Modal.Forall": (CANON_MARKER, "凡: `∀ x : X, P x` (Π); Lean's dependent function type"),
    "Dao.Core.Modal.Exists": (CANON_MARKER, "有: `∃ x : X, P x` (Σ); Lean core `Exists`"),
    "Dao.Core.OpenSymbol": (CANON_MARKER, "fallback for a glyph with no canon entry: names the open boundary, no declaration by design"),
    "Dao.Core.OrderedScale.sub": (UNMAPPED_YET, "损: `Dao.Core.Dissipation.OrderedScale.OrderedScale` has no `sub` field yet (fields: zero, add, le, ...)"),
    "Dao.Core.OrderedScale.one": (UNMAPPED_YET, "一: `Dao.Core.Dissipation.OrderedScale.OrderedScale` has no `one` field yet"),
}
CFG_TEST_RE = re.compile(r"^(\s*)#\[cfg\(test\)\]\s*$")

ANCHOR_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(?:" + "|".join(ANCHOR_ROOTS) + r")(?:\.[A-Za-z_][A-Za-z0-9_']*)+"
)
IDENT = r"[A-Za-z_][A-Za-z0-9_'!?]*"
MODIFIERS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|public)\s+)*"
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*" + MODIFIERS
    + r"(theorem|lemma|def|abbrev|structure|class\s+inductive|class|inductive|axiom|opaque|instance)"
    + r"\s+(?:\(priority\s*:=[^)]*\)\s*)?([^\s:(\[{⦃.]+(?:\.(?!\{)[^\s:(\[{⦃.]+)*)(?:\.\{[^}]*\})?"
)
NAMESPACE_RE = re.compile(r"^namespace\s+(\S+)")
SECTION_RE = re.compile(r"^(?:noncomputable\s+)?section\b|^mutual\b")
END_RE = re.compile(r"^end\b")
CTOR_RE = re.compile(r"\|\s*(" + IDENT + r")")
STRUCT_CTOR_RE = re.compile(r"^\s+(" + IDENT + r")\s*::\s*$")
FIELD_RE = re.compile(r"^\s+(" + IDENT + r"(?:\s+" + IDENT + r")*)\s*(?::=|:|\(|\{|\[|⦃)")
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)", re.M)
AXIOM_CHECKED_KINDS = frozenset({"theorem", "lemma", "def", "abbrev"})
RANK_BARRELS = frozenset({"Dao.Core", "Dao.Analysis", "Dao.Learning", "Dao.Alignment"})


def strip_lean_comments(text: str) -> str:
    """Blank out `--` and nested `/- -/` comments (docstrings included), keeping newlines."""
    out: list[str] = []
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        ch, nxt = text[i], text[i + 1] if i + 1 < n else ""
        if depth:
            if ch == "/" and nxt == "-":
                depth, i = depth + 1, i + 2
                out.append("  ")
            elif ch == "-" and nxt == "/":
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            out.append(text[i : i + 2] if ch == "\\" else ch)
            i += 2 if ch == "\\" else 1
            in_str = ch != '"'
        elif ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth, i = 1, i + 2
            out.append("  ")
        elif ch == "-" and nxt == "-":
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def module_name(root: Path, path: Path) -> str:
    rel = path.relative_to(root).with_suffix("")
    parts = rel.parts[1:] if rel.parts[0] == "formal" else rel.parts[-1:]
    return ".".join(parts)


class LeanIndex:
    """Declarations (`full name -> (kind, file, line)`), module names and namespace prefixes."""

    def __init__(self) -> None:
        self.decls: dict[str, tuple[str, str, int]] = {}
        self.modules: dict[str, str] = {}  # module name -> file
        self.namespaces: set[str] = set()

    def add(self, name: str, kind: str, rel: str, line: int) -> None:
        self.decls.setdefault(name, (kind, rel, line))
        parts = name.split(".")
        for k in range(1, len(parts)):
            self.namespaces.add(".".join(parts[:k]))

    def parse_file(self, root: Path, path: Path) -> None:
        rel = path.relative_to(root).as_posix()
        self.modules[module_name(root, path)] = rel
        lines = strip_lean_comments(path.read_text(encoding="utf-8")).splitlines()
        stack: list[list[str]] = []  # namespace frames; sections/mutual push []
        body: tuple[str, str] | None = None  # ("fields"|"ctors", owner) while inside a decl body
        seen_where, field_indent = False, -1

        def ns() -> list[str]:
            return [p for frame in stack for p in frame]

        for lineno, line in enumerate(lines, 1):
            if not line.strip():
                continue
            top = not line[0].isspace() and not line.startswith("|")
            if top:
                body = None
            if top and (m := NAMESPACE_RE.match(line)):
                stack.append(m.group(1).split("."))
                self.namespaces.add(".".join(ns()))
                continue
            if top and SECTION_RE.match(line):
                stack.append([])
                continue
            if top and END_RE.match(line):
                if stack:
                    stack.pop()
                continue
            if m := DECL_RE.match(line):
                kind = re.sub(r"\s+", " ", m.group(1))
                raw = m.group(2)
                if kind == "instance" and not re.match(IDENT, raw):
                    continue
                full = raw[len("_root_."):] if raw.startswith("_root_.") else ".".join(ns() + [raw])
                self.add(full, kind, rel, lineno)
                header = line[m.end():]
                if kind in ("structure", "class"):
                    body, seen_where, field_indent = ("fields", full), " where" in f" {header} ", -1
                    self.add(f"{full}.mk", "constructor", rel, lineno)
                elif kind in ("inductive", "class inductive"):
                    body = ("ctors", full)
                    for c in CTOR_RE.finditer(header):
                        self.add(f"{full}.{c.group(1)}", "constructor", rel, lineno)
                continue
            if body is None:
                continue
            mode, owner = body
            if mode == "ctors":
                if line.lstrip().startswith("|"):
                    for c in CTOR_RE.finditer(line):
                        self.add(f"{owner}.{c.group(1)}", "constructor", rel, lineno)
                continue
            if not seen_where:
                seen_where = bool(re.search(r"(?:^|\s)where\s*$", line))
                continue
            indent = len(line) - len(line.lstrip())
            if field_indent < 0:
                field_indent = indent
            if indent != field_indent:
                continue
            if m := STRUCT_CTOR_RE.match(line):
                self.decls.pop(f"{owner}.mk", None)
                self.add(f"{owner}.{m.group(1)}", "constructor", rel, lineno)
            elif m := FIELD_RE.match(line):
                for fname in m.group(1).split():
                    self.add(f"{owner}.{fname}", "field", rel, lineno)

    def resolve(self, anchor: str) -> tuple[str, str] | None:
        """Return (resolution, full_name) or None."""
        if anchor in self.decls:
            return "exact", anchor
        if anchor in self.modules or anchor in self.namespaces:
            return "module", anchor
        decl_hits, ns_hits = set(), set()
        for mod in self.modules:
            parts = mod.split(".")
            for k in range(1, len(parts)):
                prefix = ".".join(parts[:k])
                if anchor.startswith(prefix + "."):
                    cand = f"{mod}.{anchor[len(prefix) + 1:]}"
                    if cand in self.decls:
                        decl_hits.add(cand)
                    elif cand in self.namespaces:
                        ns_hits.add(cand)
        # Prefer declarations to namespaces. Equally ranked candidates remain unresolved.
        hits = decl_hits or ns_hits
        if len(hits) == 1:
            return "module_elided", hits.pop()
        return None


def rust_test_lines(lines: list[str]) -> set[int]:
    """0-based indices of lines inside `#[cfg(test)]` items (rustfmt layout: a one-line item ending
    in `;`, or a block closed by `}` at the attribute's indentation)."""
    skip: set[int] = set()
    i = 0
    while i < len(lines):
        m = CFG_TEST_RE.match(lines[i])
        if not m:
            i += 1
            continue
        indent, j = m.group(1), i + 1
        while j < len(lines) and lines[j].strip().startswith("#["):
            j += 1
        code = lines[j].split("//", 1)[0].rstrip() if j < len(lines) else ""
        if code.endswith(";") or ("{" in code and code.count("{") == code.count("}")):
            end = j  # one-line item: `use ...;`, `const ...;`, `fn f() { ... }`
        else:
            end = j
            while end < len(lines) and lines[end].rstrip() != indent + "}":
                end += 1
        skip.update(range(i, min(end, len(lines) - 1) + 1))
        i = end + 1
    return skip


def scan_consumers(root: Path) -> dict[str, set[str]]:
    """Map each cited anchor to the set of `path:line` locations citing it."""
    found: dict[str, set[str]] = defaultdict(set)
    for pattern in CONSUMER_GLOBS:
        for path in sorted(root.glob(pattern)):
            if "target" in path.parts or not path.is_file() or path.name == Path(REGISTRY_REL).name:
                continue
            rel = path.relative_to(root).as_posix()
            single_quoted = path.suffix in SINGLE_QUOTE_SUFFIXES
            lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
            skip = rust_test_lines(lines) if path.suffix == ".rs" else set()
            for lineno, line in enumerate(lines, 1):
                if lineno - 1 in skip:
                    continue
                for m in ANCHOR_RE.finditer(line):
                    name = m.group(0)
                    # Inside a JS/Python '...' string the trailing quote closes it; it is no Lean prime.
                    if single_quoted and name.endswith("'") and line[: m.start()].count("'") % 2:
                        name = name[:-1]
                    if "." in name:
                        found[name].add(f"{rel}:{lineno}")
    return found


def build_index(root: Path) -> LeanIndex:
    index = LeanIndex()
    for pattern in LEAN_GLOBS:
        for path in sorted(root.glob(pattern)):
            if ".lake" not in path.parts:
                index.parse_file(root, path)
    return index


def load_sweep_coverage(root: Path) -> tuple[bool, set[str]]:
    """Recognize the production invocation and shared sweep. Execution is checked separately."""
    path = root / AXIOMS_REL
    audit = path.with_name("Audit.lean")
    if not path.is_file() or not audit.is_file():
        return False, set()
    text = scrub_lean_comments_and_strings(path.read_text(encoding="utf-8", errors="replace"))
    imports = set(IMPORT_RE.findall(text))
    body = scrub_lean_comments_and_strings(audit.read_text(encoding="utf-8", errors="replace"))
    has_sweep = (
        "Dao.Test.Audit" in imports
        and invokes_audit(text)
        and all(token in body for token in ("env.constants", "Lean.collectAxioms", "getModuleIdxFor?"))
    )
    return has_sweep, imports


def load_fresh_audit_manifest(root: Path, manifest_path: Path | None) -> tuple[set[str], bool]:
    """Return `(fresh_audited_rel_paths, stale_detected)` from an optional audit manifest."""
    if manifest_path is None or not manifest_path.is_file():
        return set(), False
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return set(), True
    sources = data.get("sources_sha256", {})
    if not isinstance(sources, dict) or not sources:
        return set(), True
    audited = set(data.get("audited_sources", sources.keys()))
    fresh: set[str] = set()
    stale = False
    for rel, expected_sha in sources.items():
        if rel not in audited:
            continue
        p = root / rel
        if not p.is_file():
            stale = True
            continue
        actual_sha = hashlib.sha256(p.read_bytes()).hexdigest()
        if actual_sha == expected_sha:
            fresh.add(rel)
        else:
            stale = True
    return fresh, stale


def _module_of_lean_file(lean_file: str) -> str:
    if lean_file.startswith("formal/") and lean_file.endswith(".lean"):
        return ".".join(Path(lean_file[len("formal/") : -len(".lean")]).parts)
    return ""


def _covered_by_sweep(lean_file: str, has_sweep: bool, sweep_imports: set[str]) -> bool:
    if not has_sweep:
        return False
    mod_name = _module_of_lean_file(lean_file)
    if not mod_name or mod_name.startswith(("Dao.Test.", "Dao.Tools.")):
        return False
    if mod_name in sweep_imports:
        return True
    parts = mod_name.split(".")
    if len(parts) >= 2:
        barrel = ".".join(parts[:2])
        if barrel in RANK_BARRELS and barrel in sweep_imports:
            return True
    return False


def location_key(loc: str) -> tuple[str, int]:
    path, _, line = loc.rpartition(":")
    return path, int(line)


def check(root: Path, *, audit_manifest: Path | None = None) -> dict:
    index = build_index(root)
    has_sweep, sweep_imports = load_sweep_coverage(root)
    fresh_audited, manifest_stale = load_fresh_audit_manifest(root, audit_manifest)
    resolved, unresolved, unregistered, allowlisted, stale = [], [], [], [], []
    cited = scan_consumers(root)
    for anchor, locs in sorted(cited.items()):
        consumers = sorted(locs, key=location_key)
        hit = index.resolve(anchor)
        if hit is None:
            if anchor in ALLOWLIST:
                category, rationale = ALLOWLIST[anchor]
                allowlisted.append({"anchor": anchor, "category": category, "rationale": rationale,
                                    "consumers": consumers})
            else:
                unresolved.append({"anchor": anchor, "consumers": consumers})
            continue
        if anchor in ALLOWLIST:
            stale.append(f"{anchor} now resolves to {hit[1]}")
        resolution, full = hit
        if full in index.decls:
            kind, lean_file, lean_line = index.decls[full]
        elif full in index.modules:
            kind, lean_file, lean_line = "module", index.modules[full], 1
        else:
            kind, lean_file, lean_line = "namespace", "", 0
        if lean_file.startswith("formal/Dao/"):
            if lean_file in fresh_audited:
                axiom_status = "kernel_audited"
                is_reg = True
            elif _covered_by_sweep(lean_file, has_sweep, sweep_imports):
                axiom_status = "sweep_covered_static"
                is_reg = True
            else:
                axiom_status = "unregistered"
                is_reg = False
        else:
            axiom_status = "resolved"
            is_reg = False
        entry = {
            "anchor": anchor,
            "lean_name": full,
            "kind": kind,
            "resolution": resolution,
            "lean_file": lean_file,
            "lean_line": lean_line,
            "axioms_registered": is_reg,
            "axiom_status": axiom_status,
            "consumers": consumers,
        }
        resolved.append(entry)
        if kind in AXIOM_CHECKED_KINDS and lean_file.startswith("formal/Dao/") and not is_reg:
            unregistered.append(entry)
    return {
        "lean_declarations": len(index.decls),
        "resolved": resolved,
        "unresolved": unresolved,
        "unregistered": unregistered,
        "allowlisted": allowlisted,
        "stale_allowlist": stale + [f"{a} is no longer cited" for a in sorted(ALLOWLIST) if a not in cited],
        "audit_manifest_stale": manifest_stale,
    }


def write_registry(root: Path, report: dict) -> Path:
    registry = {
        "schema": "lean_anchor_registry/v1",
        "generator": "formal/scripts/check_anchor_registry.py --write-registry",
        "consumer_globs": list(CONSUMER_GLOBS),
        "lean_globs": list(LEAN_GLOBS),
        "anchors": report["resolved"],
        "allowlisted": report["allowlisted"],
        "unresolved": report["unresolved"],
    }
    path = root / REGISTRY_REL
    path.write_text(json.dumps(registry, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--write-registry", action="store_true", help=f"write {REGISTRY_REL}")
    parser.add_argument("--strict-axioms", action="store_true",
                        help="fail when a cited formal/Dao theorem/def is not covered by Axioms.lean sweep")
    parser.add_argument("--audit-manifest", type=Path, default=None,
                        help="optional JSON manifest with sources_sha256 for genuine kernel_audited status")
    parser.add_argument("--require-fresh-audit", action="store_true",
                        help="fail if --audit-manifest is missing or stale")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    manifest_path = args.audit_manifest.resolve() if args.audit_manifest else None

    report = check(root, audit_manifest=manifest_path)
    resolved, unresolved, unregistered = report["resolved"], report["unresolved"], report["unregistered"]
    by_resolution: dict[str, int] = defaultdict(int)
    by_axiom_status: dict[str, int] = defaultdict(int)
    for entry in resolved:
        by_resolution[entry["resolution"]] += 1
        by_axiom_status[entry["axiom_status"]] += 1
    print(f"anchor-registry: {len(resolved) + len(report['allowlisted']) + len(unresolved)} cited anchors, "
          f"{report['lean_declarations']} Lean declarations indexed")
    print("  resolved: " + ", ".join(f"{k}={v}" for k, v in sorted(by_resolution.items())))
    print("  axiom_status: " + ", ".join(f"{k}={v}" for k, v in sorted(by_axiom_status.items())))
    for entry in report["allowlisted"]:
        print(f"ALLOWLISTED [{entry['category']}] {entry['anchor']}: {entry['rationale']}")
    for note in report["stale_allowlist"]:
        print(f"WARNING stale allowlist entry: {note}")
    if args.audit_manifest and report["audit_manifest_stale"]:
        tag = "ERROR" if args.require_fresh_audit else "WARNING"
        print(f"{tag} audit manifest is stale or unreadable: {args.audit_manifest}")
    for entry in unregistered:
        tag = "ERROR" if args.strict_axioms else "WARNING"
        print(f"{tag} not covered by {AXIOMS_REL} sweep: {entry['lean_name']} ({entry['kind']}, "
              f"{entry['lean_file']}:{entry['lean_line']})")
    if args.write_registry:
        print(f"wrote {write_registry(root, report).relative_to(root).as_posix()}")
    # Unresolved anchors print last so a tail-truncated gate log still shows them.
    for entry in unresolved:
        print(f"UNRESOLVED {entry['anchor']}  <- {', '.join(entry['consumers'])}")

    stale_fail = args.require_fresh_audit and (manifest_path is None or not manifest_path.is_file() or report["audit_manifest_stale"])
    failed = bool(unresolved) or (args.strict_axioms and bool(unregistered)) or stale_fail
    print(f"anchor-registry: {'FAIL' if failed else 'PASS'} "
          f"(unresolved={len(unresolved)}, allowlisted={len(report['allowlisted'])}, "
          f"axioms_unregistered={len(unregistered)})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
