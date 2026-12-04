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
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[\\\"'rnt])|[^'\\\n])'"
)
INTERP_HEADS = frozenset({
    "s!", "f!", "m!", "println!", "dbg_trace", "throwError", "logError", "logWarning", "logInfo",
})


def _is_letter_like(ch: str) -> bool:
    code = ord(ch)
    return (
        (0x3B1 <= code <= 0x3C9 and code != 0x3BB)
        or (0x391 <= code <= 0x3A9 and code != 0x3A0 and code != 0x3A3)
        or (0x3CA <= code <= 0x3FB)
        or (0x1F00 <= code <= 0x1FFE)
        or (0x2100 <= code <= 0x214F)
        or (0x1D49C <= code <= 0x1D59F)
        or (0x00C0 <= code <= 0x00FF and code != 0x00D7 and code != 0x00F7)
        or (0x0100 <= code <= 0x017F)
    )


def _is_subscript_alnum(ch: str) -> bool:
    code = ord(ch)
    return (
        (0x2080 <= code <= 0x2089)
        or (0x2090 <= code <= 0x209C)
        or (0x1D62 <= code <= 0x1D6A)
        or code == 0x2C7C
    )


def _is_id_first(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_" or _is_letter_like(ch)


def _is_id_rest(ch: str) -> bool:
    return (
        ("a" <= ch <= "z")
        or ("A" <= ch <= "Z")
        or ("0" <= ch <= "9")
        or ch in "_'!?"
        or _is_letter_like(ch)
        or _is_subscript_alnum(ch)
    )


def _consume_ident(source: str, i: int, n: int) -> int:
    while True:
        if source[i] == "«":
            close = source.find("»", i + 1)
            _require(close != -1, "Unclosed guillemet identifier")
            i = close + 1
        else:
            i += 1
            while i < n and _is_id_rest(source[i]):
                i += 1
        if i + 1 < n and source[i] == "." and (source[i + 1] == "«" or _is_id_first(source[i + 1])):
            i += 1
            continue
        return i


def _raw_str_open(source: str, i: int, n: int) -> tuple[int, int] | None:
    if source[i] != "r":
        return None
    j = i + 1
    while j < n and source[j] == "#":
        j += 1
    if j < n and source[j] == '"':
        return j - (i + 1), j + 1
    return None


def code_only(source):
    """Strip comments and string/char literals using Lean v4.30.0-rc2 token rules (-O-safe)."""
    output, stack = [], []
    i, n = 0, len(source)
    prev_ident = None
    while i < n:
        mode, arg = stack[-1] if stack else ("code", 0)
        char, pair = source[i], source[i:i + 2]
        if mode == "comment":
            if pair == "/-":
                stack[-1] = ("comment", arg + 1)
                output.append("  ")
                i += 2
            elif pair == "-/":
                if arg == 1:
                    stack.pop()
                else:
                    stack[-1] = ("comment", arg - 1)
                output.append("  ")
                i += 2
            else:
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif mode in ("str", "interp_str"):
            if char == "\\":
                _require(i + 1 < n, "Unclosed string escape")
                output.append(" \n" if source[i + 1] == "\n" else "  ")
                i += 2
            elif mode == "interp_str" and char == "{":
                stack.append(("interp_expr", 1))
                prev_ident = None
                output.append(" ")
                i += 1
            elif char == '"':
                stack.pop()
                output.append(" ")
                i += 1
            else:
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif mode == "raw_str":
            if char == '"' and source[i + 1:i + 1 + arg] == "#" * arg:
                stack.pop()
                output.append(" " * (1 + arg))
                i += 1 + arg
            else:
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif pair == "/-":
            stack.append(("comment", 1))
            output.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            end = n if end == -1 else end
            output.append(" " * (end - i))
            i = end
        elif char.isspace():
            output.append(char)
            i += 1
        elif mode == "interp_expr" and char == "{":
            stack[-1] = ("interp_expr", arg + 1)
            prev_ident = None
            output.append(char)
            i += 1
        elif mode == "interp_expr" and char == "}":
            if arg == 1:
                stack.pop()
                output.append(" ")
            else:
                stack[-1] = ("interp_expr", arg - 1)
                output.append(char)
            prev_ident = None
            i += 1
        elif char == '"':
            stack.append(("interp_str" if prev_ident in INTERP_HEADS else "str", 0))
            prev_ident = None
            output.append(" ")
            i += 1
        elif source.startswith(("''", "∑'", "∏'", "⨆'", "⨅'", "∫'", "Σ'", "Π'"), i):
            output.append(source[i:i + 2])
            i += 2
            prev_ident = None
        elif source.startswith("⁻¹'", i):
            output.append("⁻¹'")
            i += 3
            prev_ident = None
        elif char == "'":
            literal = CHAR_LIT_RE.match(source, i)
            _require(literal is not None, "Unclosed or invalid character literal")
            output.append(" " * (literal.end() - i))
            i = literal.end()
            prev_ident = None
        elif char == "`" and i + 1 < n and (source[i + 1] == "«" or _is_id_first(source[i + 1])):
            end = _consume_ident(source, i + 1, n)
            output.append(source[i:end])
            i = end
            prev_ident = None
        elif (raw := _raw_str_open(source, i, n)) is not None:
            hashes, next_i = raw
            stack.append(("raw_str", hashes))
            output.append(" " * (next_i - i))
            i = next_i
            prev_ident = None
        elif char == "«" or _is_id_first(char):
            end = _consume_ident(source, i, n)
            ident = source[i:end]
            output.append(ident)
            i = end
            prev_ident = ident
        else:
            output.append(char)
            i += 1
            prev_ident = None
    _require(not stack, "Unclosed source comment/string")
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
