"""Small shared reader for static Lean audits. No compiler or project imports."""
from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path
import re

MODULE_RANKS = ("Core", "Analysis", "Learning", "Alignment")
DAO_TARGET_PREFIXES = tuple(f"Dao.{rank}" for rank in MODULE_RANKS)
DAO_MODULE_RE = re.compile(r"^Dao\.(" + "|".join(MODULE_RANKS) + r")(?:\.[A-Za-z0-9_]+)+$")

# Quoted identifiers can contain comment markers. A prime on an identifier
# is not the start of a character literal. Inside a block only nesting matters.
_TOKEN = re.compile(
    r'«[^»]*»|--[^\n]*|/-'
    r'|(?<![\w\'])r(#+)".*?"\1'
    r'|"(?:[^"\\]|\\.)*(?:"|\Z)'
    r"|(?<![\w'])'(?:[^'\\\n]|\\.)'",
    re.DOTALL,
)
_BLOCK = re.compile(r"/-|-/")


def scrub_lean_comments_and_strings(text: str) -> str:
    """Blank comments and literals with spaces, preserving offsets and line numbers."""
    out = list(text)
    pos = 0
    while token := _TOKEN.search(text, pos):
        pos = token.end()
        if token[0].startswith("«"):
            continue
        if token[0] == "/-":
            depth = 1
            for marker in _BLOCK.finditer(text, pos):
                depth += 1 if marker[0] == "/-" else -1
                if not depth:
                    pos = marker.end()
                    break
            else:
                pos = len(text)
        out[token.start():pos] = re.sub(r"[^\n]", " ", text[token.start():pos])
    return "".join(out)


# Lean takes one name per import. A command need not occupy a whole line.
# Skip quoted identifiers outside imports, e.g. def «an import Foo» := ...
_PART = r"(?:«[^»]*»|[^.\s«»]+)"
IMPORT_RE = re.compile(
    r"(?<![^\s»])(?:public\s+)?(?:meta\s+)?import(?:\s+|(?=«))"
    rf"(?:all(?:\s+|(?=«)))?({_PART}(?:\.{_PART})*)\s*|«[^»]*»"
)
_HEADER = re.compile(r"\s*(?:module\s+)?(?:prelude\s+)?")


def _module_name(name: str) -> str:
    return re.sub(r"«([\w']+)»", r"\1", name)


def import_lines(scrubbed: str) -> dict[int, list[str]]:
    """Group imports by the 1-based line of each module name, retaining duplicates."""
    lines: dict[int, list[str]] = {}
    line, pos = 1, 0
    for match in IMPORT_RE.finditer(scrubbed):
        if match[1] is None:
            continue
        line += scrubbed.count("\n", pos, match.start(1))
        pos = match.start(1)
        lines.setdefault(line, []).append(_module_name(match[1]))
    return lines


def dao_imports(source: str) -> list[str]:
    """All Dao imports in source order. A repeated import remains visible."""
    lines = import_lines(scrub_lean_comments_and_strings(source))
    return [name for names in lines.values() for name in names if name.startswith("Dao.")]


def dao_closure(formal: Path, roots: Iterable[str]) -> list[str]:
    """Read a Dao import closure from source, independently of the chosen build."""
    seen: set[str] = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        src = formal / Path(*name.split(".")).with_suffix(".lean")
        if not src.is_file():
            raise ValueError(f"Dao module {name} not found under {formal}")
        todo.extend(dao_imports(src.read_text(encoding="utf-8")))
    return sorted(seen)


def reexports(scrubbed: str) -> set[str]:
    """Return targets only if the entire file is a header of Dao rank imports."""
    pos = _HEADER.match(scrubbed).end()
    targets: set[str] = set()
    while pos < len(scrubbed):
        match = IMPORT_RE.match(scrubbed, pos)
        if not match or not match[1]:
            return set()
        name = _module_name(match[1])
        if not DAO_MODULE_RE.fullmatch(name):
            return set()
        targets.add(name)
        pos = match.end()
    return targets
