#!/usr/bin/env python3
"""Check that each Lean module in the four ranks says in plain words what it asks and which theorem answers it.

A module header has a `# title` in words and at least one line

    **Main theorem.** `name`: what it says

where `name` is proved in the same file (`**Main definition.**` for a file that only defines). A
header names no tiers, tickets, commits or axiom status: those live in `layers.toml`, `INDEX.md` and
git, where they are kept up to date. The namespace is the module path, with topic folders left out
if wished.

Files written before this rule keep their faults in `header_baseline.json`. The list may only
shrink: a fault that is not listed fails, and so does a listed fault that is gone. On a branch, an
entry that the list did not have where the branch left `main` fails too; on `main`, and in a CI
checkout that has no `main`, the previous commit is used instead. Without git this is skipped.

  python3 -B formal/scripts/check_headers.py            # check
  python3 -B formal/scripts/check_headers.py --shrink   # drop repaired faults from the list
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from check_anchor_registry import (  # noqa: E402
    CTOR_RE as _CAR_CTOR_RE,
    DECL_RE as _CAR_DECL_RE,
    END_RE as _CAR_END_RE,
    FIELD_RE as _CAR_FIELD_RE,
    IDENT as _CAR_IDENT,
    LeanIndex,
    NAMESPACE_RE as _CAR_NAMESPACE_RE,
    SECTION_RE as _CAR_SECTION_RE,
    STRUCT_CTOR_RE as _CAR_STRUCT_CTOR_RE,
    module_name as _car_module_name,
)
from lean_source import MODULE_RANKS, import_lines, reexports, scrub_lean_comments_and_strings  # noqa: E402

BASELINE_REL = "formal/scripts/header_baseline.json"
SHRINK = "run `python3 -B formal/scripts/check_headers.py --shrink`"

FAULTS = {
    "title": "the file needs a `/-! # title` before its first namespace, in words rather than a module name",
    "main": "the header needs a line `**Main theorem.** `name`: what it says` (or `**Main definition.**`)",
    "main-unknown": "a main theorem named in the header is not a theorem of this file (or a main definition is not a definition in it)",
    "tier": "a module comment mentions a tier; tiers belong in formal/layers.toml",
    "ticket": "a module comment mentions a ticket; say the reason itself",
    "commit": "a module comment mentions a commit; git keeps that",
    "axioms": "a module comment mentions axiom status; formal/INDEX.md shows it and Dao.Test.Axioms checks it",
    "dead-name": "the header cites a name not declared here; correct it, or drop the backticks if it lives in Mathlib or elsewhere",
    "namespace": "the file needs a namespace, and the first one must be the module path, optionally without topic folders",
}

BLOCK_RE = re.compile(r"/-|-/")
TITLE_RE = re.compile(r"^#[ \t]+(.+?)[ \t]*$", re.MULTILINE)
PART = r"[^\W\d][\w'!?]*"
NAME = rf"{PART}(?:\.{PART})*"
MAIN_RE = re.compile(
    rf"\*\*Main (theorem|definition)s?\.?\*\*:?\s*(`{NAME}`(?:\s*(?:,\s*and|,|and|/)\s*`{NAME}`)*)\s*[:：][ \t]*(?:\n[ \t]*)?(?!\*\*[^*\n]+\.\*\*)\S"
)
TICK_NAME_RE = re.compile(rf"`({NAME})`")
TIER_RE = re.compile(r"\bTier[ -]?\d\b", re.IGNORECASE)
TICKET_RE = re.compile(r"\bDE-\d+\b")
COMMIT_RE = re.compile(r"\b(?=[0-9a-f]*\d)(?=[0-9a-f]*[a-f])[0-9a-f]{8,40}\b")
AXIOMS_RE = re.compile(
    r"#\[\]|\b(?:zero|0)[ -](?:hidden |custom |extra )?(?:ax\b|axioms?\b|`?sorry)|\baxiom-free\b"
    r"|\bdepends? on no axioms\b|零\s*公理|零\s*sorry"
    r"|\bpropext\b|\bClassical\.choice\b|\bQuot\.sound\b",
    re.IGNORECASE,
)
DAO_ROOTS = ("Dao.", "Becoming.")
# Names from Lean itself. Mathlib is not read here, so files that import it are held to `Dao.` names.
LEAN_ROOTS = frozenset(
    "Acc And Applicative Array BEq BitVec Bool ByteArray Char Classical Decidable DecidableEq Empty Eq "
    "Equivalence Except Exists False Fin Float Function Functor HEq Hashable IO Id Iff Inhabited Init Int "
    "InvImage LE LT LawfulBEq Lean List MProd Membership Monad Nat Ne Nonempty Not Option Or Ord Ordering PEmpty "
    "PLift PProd PSigma PUnit Prod Quot Quotient Relation Repr Setoid Sigma Squash Std String Subrelation "
    "Subsingleton Subtype Sum Task Thunk Trans True UInt16 UInt32 UInt64 UInt8 ULift USize Vector WellFounded".split()
)
TYPE_KINDS = ("structure", "class", "inductive", "class inductive")
NAMESPACE_RE = re.compile(r"^namespace\s+(\S+)", re.MULTILINE)
_SCRUB_TOKEN_RE = re.compile(
    r'«[^»]*»|--[^\n]*|/-'
    r'|(?<![\w\'])r(#+)".*?"\1'
    r'|"(?:[^"\\]|\\.)*(?:"|\Z)'
    r"|(?<![\w'])'(?:[^'\\\n]|\\.)'",
    re.DOTALL,
)
_NS_CAND_RE = re.compile(r"^namespace(?=\s|/-|--|$)", re.MULTILINE)
_NS_FAST_RE = re.compile(r"namespace[ \t]+([^\s]+)(?=[ \t\r\n]|$)")
_WS_RUN_RE = re.compile(r"\s+")
_CAR_IDENT_RE = re.compile(_CAR_IDENT)
_CAR_WHERE_RE = re.compile(r"(?:^|\s)where\s*$")
_DECL_LEAD_WORDS = frozenset({
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "nonrec",
    "scoped",
    "local",
    "public",
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "class",
    "inductive",
    "axiom",
    "opaque",
    "instance",
})


def _index_scrubbed_file(index: LeanIndex, rel: str, mod: str, cleaned: str) -> None:
    """Populate `LeanIndex` from already-scrubbed Lean source (exact match to `LeanIndex.parse_file`)."""
    index.modules[mod] = rel
    if reexports(cleaned):
        index.barrels.add(mod)
        return
    lines = cleaned.splitlines()
    stack: list[list[str]] = []
    body: tuple[str, str] | None = None
    seen_where, field_indent = False, -1

    def ns() -> list[str]:
        return [p for frame in stack for p in frame]

    for lineno, line in enumerate(lines, 1):
        stripped = line.lstrip()
        if not stripped:
            continue
        top = len(stripped) == len(line) and stripped[0] != "|"
        if top:
            body = None
        first_word = stripped.split(None, 1)[0]
        if top:
            if first_word == "namespace" and (m := _CAR_NAMESPACE_RE.match(line)):
                stack.append(m.group(1).split("."))
                index.namespaces.add(".".join(ns()))
                continue
            if (first_word.startswith(("section", "mutual")) or first_word == "noncomputable") and _CAR_SECTION_RE.match(line):
                stack.append([])
                continue
            if (first_word == "end" or first_word.startswith("end")) and _CAR_END_RE.match(line):
                if stack:
                    stack.pop()
                continue
        if first_word in _DECL_LEAD_WORDS or stripped.startswith("@["):
            if m := _CAR_DECL_RE.match(line):
                kind = _WS_RUN_RE.sub(" ", m.group(1))
                raw = m.group(2)
                if kind == "instance" and not _CAR_IDENT_RE.match(raw):
                    continue
                full = raw[len("_root_."):] if raw.startswith("_root_.") else ".".join(ns() + [raw])
                index.add(full, kind, rel, lineno)
                header_tail = line[m.end():]
                if kind in ("structure", "class"):
                    body, seen_where, field_indent = ("fields", full), " where" in f" {header_tail} ", -1
                    index.add(f"{full}.mk", "constructor", rel, lineno)
                elif kind in ("inductive", "class inductive"):
                    body = ("ctors", full)
                    for c in _CAR_CTOR_RE.finditer(header_tail):
                        index.add(f"{full}.{c.group(1)}", "constructor", rel, lineno)
                continue
        if body is None:
            continue
        mode, owner = body
        if mode == "ctors":
            if stripped[0] == "|":
                for c in _CAR_CTOR_RE.finditer(line):
                    index.add(f"{owner}.{c.group(1)}", "constructor", rel, lineno)
            continue
        if not seen_where:
            seen_where = bool(_CAR_WHERE_RE.search(line))
            continue
        indent = len(line) - len(stripped)
        if field_indent < 0:
            field_indent = indent
        if indent != field_indent:
            continue
        if m := _CAR_STRUCT_CTOR_RE.match(line):
            index.decls.pop(f"{owner}.mk", None)
            index.add(f"{owner}.{m.group(1)}", "constructor", rel, lineno)
        elif m := _CAR_FIELD_RE.match(line):
            for fname in m.group(1).split():
                index.add(f"{owner}.{fname}", "field", rel, lineno)


def module_comments(raw: str) -> list[tuple[int, str]]:
    """Every `/-! ... -/` with its offset. Comments nest."""
    found: list[tuple[int, str]] = []
    pos = 0
    while (start := raw.find("/-!", pos)) >= 0:
        depth, pos = 1, len(raw)
        for mark in BLOCK_RE.finditer(raw, start + 3):
            depth += 1 if mark[0] == "/-" else -1
            if not depth:
                pos = mark.end()
                break
        found.append((start, raw[start + 3 : pos].removesuffix("-/")))
    return found


@lru_cache(maxsize=None)
def first_namespace(raw: str) -> re.Match[str] | None:
    if "namespace" not in raw:
        return None
    n = len(raw)
    pos = 0
    plain_start = 0
    while True:
        tok = _SCRUB_TOKEN_RE.search(raw, pos)
        tok_start = tok.start() if tok else n
        if plain_start < tok_start:
            cand = _NS_CAND_RE.search(raw, plain_start, tok_start)
            if cand is not None:
                ns_pos = cand.start()
                fast = _NS_FAST_RE.match(raw, ns_pos, tok_start)
                if fast is not None and (fast.end() < tok_start or tok_start == n):
                    return NAMESPACE_RE.match(raw, ns_pos, fast.end())
                return NAMESPACE_RE.search(scrub_lean_comments_and_strings(raw))
        if tok is None:
            return None
        pos = tok.end()
        if tok[0].startswith("«"):
            continue
        if tok[0] == "/-":
            depth = 1
            for marker in BLOCK_RE.finditer(raw, pos):
                depth += 1 if marker[0] == "/-" else -1
                if not depth:
                    pos = marker.end()
                    break
            else:
                pos = n
        plain_start = pos


@lru_cache(maxsize=None)
def header(raw: str) -> str:
    """The first module comment, if it stands before the first namespace."""
    comments = module_comments(raw)
    space = first_namespace(raw)
    return comments[0][1] if comments and (space is None or comments[0][0] < space.start()) else ""


def title(raw: str) -> str | None:
    match = TITLE_RE.search(header(raw))
    return match.group(1) if match else None


def mains(raw: str) -> list[tuple[str, str]]:
    """`(theorem or definition, name)` for each main line that also says something, in order."""
    return [(m.group(1), name) for m in MAIN_RE.finditer(header(raw)) for name in TICK_NAME_RE.findall(m.group(2))]


def main_names(raw: str) -> list[str]:
    return [name for _, name in mains(raw)]


def namespace_fits(module: str, namespace: str) -> bool:
    """The namespace keeps the rank and the last part of the path, in the order of the path."""
    path, parts = module.split("."), namespace.split(".")
    rest = iter(path)
    return parts[:2] == path[:2] and parts[-1] == path[-1] and all(p in rest for p in parts)


class Names:
    """What the Dao files declare, looked up by file and by last part."""

    def __init__(self, index: LeanIndex) -> None:
        self.index = index
        self.by_file: dict[str, list[str]] = defaultdict(list)
        self.by_last: dict[str, list[str]] = defaultdict(list)
        for full, (_, rel, _) in index.decls.items():
            self.by_file[rel].append(full)
        for full in [*index.decls, *index.modules, *index.namespaces]:
            self.by_last[full.rsplit(".", 1)[-1]].append(full)

    def declared_in(self, rel: str, name: str, theorem: bool) -> bool:
        return any(
            (full == name or full.endswith("." + name))
            and (self.index.decls[full][0] in ("theorem", "lemma")) == theorem
            for full in self.by_file[rel]
        )

    def exists(self, cited: str) -> bool:
        if cited.startswith(DAO_ROOTS):
            return self.index.resolve(cited) is not None
        if any(full.endswith("." + cited) for full in self.by_last[cited.rsplit(".", 1)[-1]]):
            return True
        # A type may own names no one wrote: inherited fields, `casesOn`, `rec`.
        owner = cited.rsplit(".", 1)[0]
        return any(
            (full == owner or full.endswith("." + owner)) and self.index.decls[full][0] in TYPE_KINDS
            for full in self.by_last[owner.rsplit(".", 1)[-1]]
            if full in self.index.decls
        )


def is_checkable(cited: str, dao_only: bool) -> bool:
    """Whether a quoted name claims to be a declaration that these files can confirm."""
    if cited.startswith(DAO_ROOTS):
        return True
    root = cited.split(".", 1)[0]
    is_file = cited.endswith((".lean", ".py", ".md", ".toml", ".json"))
    # A single letter, with or without a subscript or prime, is a variable: `P₁.step` claims nothing.
    is_variable = len(root.rstrip("'₀₁₂₃₄₅₆₇₈₉0123456789")) == 1
    return dao_only and "." in cited and root[0].isupper() and not (is_variable or is_file or root in LEAN_ROOTS)


def module_faults(
    module: str,
    rel: str,
    raw: str,
    names: Names,
    dao_only: bool = True,
    *,
    space: re.Match[str] | None = None,
    space_known: bool = False,
) -> dict[str, str]:
    """The kinds of fault in one module, each with the words at fault. `names` must hold every Dao file."""
    faults: dict[str, str] = {}
    comments = module_comments(raw)
    if not space_known:
        space = first_namespace(raw)
    text = comments[0][1] if comments and (space is None or comments[0][0] < space.start()) else ""
    title_match = TITLE_RE.search(text)
    name = title_match.group(1) if title_match else None
    named = [(m.group(1), n) for m in MAIN_RE.finditer(text) for n in TICK_NAME_RE.findall(m.group(2))]
    if name is None or "Dao." in name or name.strip("` ") == module.rsplit(".", 1)[-1]:
        faults["title"] = name or ""
    if not named:
        faults["main"] = ""
    for kind, main in named:
        if not names.declared_in(rel, main, theorem=kind == "theorem"):
            faults.setdefault("main-unknown", main)
    for kind, pattern in (("tier", TIER_RE), ("ticket", TICKET_RE), ("commit", COMMIT_RE), ("axioms", AXIOMS_RE)):
        # Section comments may not take in what the header must leave out.
        for _, comment in comments:
            if hit := pattern.search(comment):
                faults.setdefault(kind, hit[0])
    for cited in TICK_NAME_RE.findall(text):
        if is_checkable(cited, dao_only) and not names.exists(cited):
            faults.setdefault("dead-name", cited)
    if space is None or not namespace_fits(module, space.group(1)):
        faults["namespace"] = space.group(1) if space else ""
    return faults


def folder_cycles(imports: dict[str, list[str]]) -> dict[str, str]:
    """Imports between topic folders that lie on a cycle of folders: `A -> B` to one example."""
    edges: dict[str, dict[str, str]] = defaultdict(dict)
    folders = {".".join(module.split(".")[:3]) for module in imports if module.count(".") > 2}

    def folder(module: str) -> str | None:
        top = ".".join(module.split(".")[:3])
        return top if top in folders else None

    for module in sorted(imports):
        for target in sorted(imports[module]):
            a, b = folder(module), folder(target)
            if a and b and a != b:
                edges[a].setdefault(b, f"{module} imports {target}")

    def reaches(start: str, goal: str) -> bool:
        seen, todo = set(), [start]
        while todo:
            node = todo.pop()
            if node == goal:
                return True
            if node not in seen:
                seen.add(node)
                todo.extend(edges.get(node, ()))
        return False

    return {f"{a} -> {b}": why for a in sorted(edges) for b, why in sorted(edges[a].items()) if reaches(b, a)}


def survey(
    repo_root: Path,
    *,
    preloaded: dict[Path, tuple[str, str]] | None = None,
    preloaded_imports: dict[str, dict[int, list[str]]] | None = None,
) -> tuple[dict[str, dict[str, str]], dict[str, str]]:
    """All faults by module, and all folder edges on a cycle."""
    formal = repo_root / "formal"
    index = LeanIndex()
    raws: dict[str, str] = {}
    scrubbed_by_mod: dict[str, str] = {}
    imports: dict[str, list[str]] = {}
    cache = preloaded or {}
    imp_cache = preloaded_imports or {}
    for rank in MODULE_RANKS:
        for path in sorted([formal / "Dao" / f"{rank}.lean", *(formal / "Dao" / rank).rglob("*.lean")]):
            if not path.is_file():
                continue
            cached = cache.get(path)
            if cached is not None:
                raw, cleaned = cached
            else:
                raw = path.read_text(encoding="utf-8")
                cleaned = scrub_lean_comments_and_strings(raw)
            rel = path.relative_to(repo_root).as_posix()
            module = ".".join(path.relative_to(formal).with_suffix("").parts)
            _index_scrubbed_file(index, rel, module, cleaned)
            raws[module] = raw
            scrubbed_by_mod[module] = cleaned
            # Lean allows no import after the first module comment.
            moddoc_idx = raw.find("/-!")
            pre_imp = imp_cache.get(module)
            if pre_imp is not None:
                if moddoc_idx == -1:
                    imports[module] = [m for line in pre_imp.values() for m in line]
                else:
                    moddoc_line = raw.count("\n", 0, moddoc_idx) + 1
                    if all(ln < moddoc_line for ln in pre_imp):
                        imports[module] = [m for line in pre_imp.values() for m in line]
                    else:
                        top_cleaned = scrub_lean_comments_and_strings(raw[:moddoc_idx])
                        imports[module] = [m for line in import_lines(top_cleaned).values() for m in line]
            elif moddoc_idx != -1:
                top_cleaned = scrub_lean_comments_and_strings(raw[:moddoc_idx])
                imports[module] = [m for line in import_lines(top_cleaned).values() for m in line]
            else:
                imports[module] = [m for line in import_lines(cleaned).values() for m in line]
    # Tests, tools and the Wen proofs may be cited; their own headers are not checked.
    for folder in ("formal/Dao/Test", "formal/Dao/Tools", "wen/proofs"):
        for path in sorted((repo_root / folder).rglob("*.lean")):
            cached = cache.get(path)
            if cached is not None:
                _, cleaned = cached
            else:
                cleaned = scrub_lean_comments_and_strings(path.read_text(encoding="utf-8"))
            _index_scrubbed_file(index, path.relative_to(repo_root).as_posix(), _car_module_name(repo_root, path), cleaned)
    names = Names(index)
    needs_mathlib: dict[str, bool] = {}

    def mathlib(module: str) -> bool:
        if module not in needs_mathlib:
            needs_mathlib[module] = False
            needs_mathlib[module] = any(
                target.startswith("Mathlib") or mathlib(target) for target in imports.get(module, ())
            )
        return needs_mathlib[module]

    found: dict[str, dict[str, str]] = {}
    for module, raw in raws.items():
        if module in index.barrels:
            continue
        space = NAMESPACE_RE.search(scrubbed_by_mod[module])
        if faults := module_faults(
            module,
            index.modules[module],
            raw,
            names,
            dao_only=not mathlib(module),
            space=space,
            space_known=True,
        ):
            found[module] = faults
    leaves = {m: [t for t in ts if t.startswith("Dao.")] for m, ts in imports.items() if m not in index.barrels}
    return found, folder_cycles(leaves)


def compare(found: dict[str, dict[str, str]], cycles: dict[str, str], baseline: dict, live: set[str]) -> list[str]:
    """New faults, and listed faults that no longer occur. `live` holds the modules that have a file."""
    errors: list[str] = []
    old: dict[str, list[str]] = baseline.get("modules", {})
    for module in sorted(found.keys() | old.keys()):
        rel = "formal/" + module.replace(".", "/") + ".lean"
        now, listed = found.get(module, {}), set(old.get(module, ()))
        for kind in sorted(now.keys() - listed):
            errors.append(f"{rel}:1: {FAULTS[kind]}" + (f" (found: {now[kind]})" if now[kind] else ""))
        if module not in live:
            errors.append(
                f"{BASELINE_REL}:1: {module} is listed but has no file; {SHRINK}. "
                "If it was renamed, give the new file a proper header: old faults do not move with it"
            )
        elif gone := sorted(listed - now.keys()):
            errors.append(f"{BASELINE_REL}:1: {module} no longer has {', '.join(gone)}; {SHRINK}")
    listed_cycles = set(baseline.get("folder_cycles", ()))
    for edge in sorted(cycles.keys() - listed_cycles):
        errors.append(f"formal/Dao:1: topic folders import each other in a circle: {edge} ({cycles[edge]})")
    for edge in sorted(listed_cycles - cycles.keys()):
        errors.append(f"{BASELINE_REL}:1: {edge} is no longer on a cycle; {SHRINK}")
    return errors


def load_baseline(repo_root: Path) -> dict:
    return json.loads((repo_root / BASELINE_REL).read_text(encoding="utf-8"))


def earlier_lists(repo_root: Path) -> list[dict]:
    """The list where this branch left `main`; on `main` itself or without it, the last two commits."""

    def git(*args: str) -> str | None:
        try:
            done = subprocess.run(
                ["git", "-C", str(repo_root), *args], capture_output=True, text=True, timeout=20, check=False
            )
        except (OSError, subprocess.SubprocessError):
            return None
        return done.stdout.strip() if done.returncode == 0 else None

    head = git("rev-parse", "HEAD")
    if head is None:
        return []
    base = git("merge-base", "HEAD", "refs/heads/main")
    commits = [base] if base and base != head else [head, f"{head}^1"]
    lists = []
    for commit in commits:
        try:
            lists.append(json.loads(git("show", f"{commit}:{BASELINE_REL}") or ""))
        except ValueError:
            continue
    return lists


def additions(old: dict, new: dict) -> list[str]:
    was = old.get("modules", {})
    errors = [
        f"{BASELINE_REL}:1: {module} was added to the list ({kind}); the list may only shrink, so repair the header"
        for module, listed in sorted(new.get("modules", {}).items())
        for kind in sorted(set(listed) - set(was.get(module, ())))
    ]
    errors.extend(
        f"{BASELINE_REL}:1: {edge} was added to the list; the list may only shrink, so break the circle"
        for edge in sorted(set(new.get("folder_cycles", ())) - set(old.get("folder_cycles", ())))
    )
    return errors


def check(
    repo_root: Path,
    *,
    preloaded: dict[Path, tuple[str, str]] | None = None,
    preloaded_imports: dict[str, dict[int, list[str]]] | None = None,
) -> list[str]:
    try:
        baseline = load_baseline(repo_root)
    except (OSError, ValueError) as exc:
        return [f"{BASELINE_REL}:1: cannot read the list of old faults: {exc}"]
    found, cycles = survey(repo_root, preloaded=preloaded, preloaded_imports=preloaded_imports)
    listed = baseline.get("modules", {}).keys() | found.keys()
    live = {m for m in listed if (repo_root / "formal" / (m.replace(".", "/") + ".lean")).is_file()}
    grown = {error for old in earlier_lists(repo_root) for error in additions(old, baseline)}
    return compare(found, cycles, baseline, live) + sorted(grown)


def shrunk(found: dict[str, dict[str, str]], cycles: dict[str, str], baseline: dict) -> dict:
    """The baseline without what has been repaired. It never gains an entry."""
    modules = {
        module: kept
        for module, listed in sorted(baseline.get("modules", {}).items())
        if (kept := sorted(set(listed) & found.get(module, {}).keys()))
    }
    return {"modules": modules, "folder_cycles": sorted(set(baseline.get("folder_cycles", ())) & cycles.keys())}


def render(baseline: dict) -> str:
    rows = [f"    {json.dumps(m)}: {json.dumps(f)}" for m, f in baseline["modules"].items()]
    edges = [f"    {json.dumps(e)}" for e in baseline["folder_cycles"]]
    return (
        '{\n  "modules": {\n' + ",\n".join(rows) + '\n  },\n  "folder_cycles": [\n' + ",\n".join(edges) + "\n  ]\n}\n"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "Check Lean module headers.").splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--shrink", action="store_true", help="drop repaired faults from the list")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if args.shrink:
        small = shrunk(*survey(root), load_baseline(root))
        (root / BASELINE_REL).write_text(render(small), encoding="utf-8")
        print(f"{sum(map(len, small['modules'].values()))} old faults left in {len(small['modules'])} modules")
    errors = check(root)
    for error in errors:
        print(error, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
