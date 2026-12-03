#!/usr/bin/env python3
"""Shared, -O-safe Lean source scanner, hashing, and toolchain primitives.

Extracted from `universal-ethics/generative-capacity/check.py` so active Lean
checkers, `module_checker.py`, `becoming/check_becoming.py`, and research tools
do not depend on a legacy study package. Pure Python stdlib; zero bare `assert`.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import re

LEAN_ROOT = Path(__file__).resolve().parent
_TC_FILE = LEAN_ROOT / "lean-toolchain"
TOOLCHAIN = (
    _TC_FILE.read_text(encoding="utf-8").strip()
    if _TC_FILE.is_file()
    else "leanprover/lean4:v4.30.0-rc2"
)
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


class VerificationError(RuntimeError):
    """Explicit -O-safe verification failure (never stripped under python3 -O)."""


def _require(condition, detail):
    if not condition:
        raise VerificationError(str(detail))


def digest(data):
    return hashlib.sha256(data).hexdigest()


CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|[^\n])|[^'\\\n])'"
)


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?»."


def code_only(source):
    output, i, depth, quoted = [], 0, 0, False
    n = len(source)
    while i < n:
        pair, char = source[i:i + 2], source[i]
        if depth:
            if pair == "/-":
                depth += 1
                output.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                output.append("  ")
                i += 2
            else:
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif quoted:
            if char == "\\" and i + 1 < n:
                output.append("  ")
                i += 2
            else:
                quoted = char != '"'
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            output.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            end = n if end == -1 else end
            output.append(" " * (end - i))
            i = end
        elif (
            char == "'" and (i == 0 or not _is_lean_ident_char(source[i - 1]))
            and (literal := CHAR_LIT_RE.match(source, i))
        ):
            output.append(" " * (literal.end() - i))
            i = literal.end()
        elif char == '"':
            quoted = True
            output.append(" ")
            i += 1
        else:
            output.append(char)
            i += 1
    _require(not depth and not quoted, "Unclosed source comment/string")
    return "".join(output)


# A scope opens with `namespace`/`section` (also `noncomputable section`) or `mutual`, at
# any indentation, and closes with `end`.
SCOPE_OPEN = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN = re.compile(r"^\s*mutual\s*$")
SCOPE_END = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
# A declaration at any indentation, after `open … in`, attributes (`@[simp]`) and modifiers.
IN_PREFIX = r"(?:open|variable|universes?|include|omit|set_option)\b.*?\bin"
MODIFIER = r"(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)"
MODIFIER_LINE_RE = re.compile(rf"^\s*(?:(?:{IN_PREFIX})\s*)*((?:{MODIFIER}\s*)*)$")


def has_private_modifier(lines: list[str], idx: int, modifiers: str) -> bool:
    while True:
        if re.search(r"\bprivate\b", re.sub(r"@\[[^\]]*\]", "", modifiers)):
            return True
        idx -= 1
        if idx < 0:
            return False
        previous = MODIFIER_LINE_RE.fullmatch(lines[idx])
        if previous is None:
            return False
        modifiers = previous[1]


DECLARATION = re.compile(
    rf"^\s*(?:{IN_PREFIX}\s+)*((?:{MODIFIER}\s*)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\b(.*)$"
)
# A declared name runs to the first space, colon or bracket (primes and `!`/`?` included).
DECLARED_NAME = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")


def scan(source):
    """The declarations of a source, read from its code with comments, docstrings and
    strings blanked (`code_only`), at any indentation and with any attributes or modifiers.

    `declarations`: those an importing file can audit by name (`#print axioms`), in order.
    `private`: private declarations, whose names an importing file cannot resolve.
    `unnamed_instances`: line numbers of `instance` declarations without a name (Lean names
    them itself). Neither of the last two can be audited by name; an environment-wide audit
    of the module's constants covers them. Constants Lean generates (constructors,
    projections, `injEq`, deriving) are not source declarations and are not listed."""
    code = code_only(source)
    _require(
        not re.search(
            r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|debug\.skipKernelTC",
            code,
        ),
        "Proof escape in source",
    )
    imports = re.findall(r"^import\s+(.+)$", code, re.M)
    _require(all(item.strip() in {"Std", "GenerativeCore"} for item in imports), imports)
    scopes, named, private, unnamed = [], [], [], []
    lines = code.splitlines()
    for number, line in enumerate(lines, 1):
        scope = SCOPE_OPEN.match(line)
        if scope:
            scopes.append((scope[1], scope[2]))
            continue
        if MUTUAL_OPEN.match(line):
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END.match(line):
            _require(scopes, (number, line))
            scopes.pop()
            continue
        declaration = DECLARATION.match(line)
        if not declaration:
            continue
        modifiers, kind, rest = declaration[1], declaration[2], declaration[3].strip()
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        name = DECLARED_NAME.match(rest)
        if not name or (kind == "instance" and name[0].startswith((".", ":="))):
            _require(kind == "instance", (number, line))
            unnamed.append(number)
            continue
        name = name[0].split(".{")[0].rstrip(".")
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            prefix = ".".join(n for k, n in scopes if k == "namespace" and n)
            full = prefix + "." + name if prefix else name
        (private if has_private_modifier(lines, number - 1, modifiers) else named).append({"kind": kind, "name": full})
    # A section may stay open to the end of the file; a namespace may not.
    _require(not [s for s in scopes if s[0] != "section"], scopes)
    _require(named, "No declarations found in source")
    _require(len({item["name"] for item in named}) == len(named), "Duplicate declaration names in source")
    return {"declarations": named, "private": private, "unnamed_instances": unnamed}


def declarations(source):
    """The declarations of a source that can be audited by name (see `scan`)."""
    return scan(source)["declarations"]
