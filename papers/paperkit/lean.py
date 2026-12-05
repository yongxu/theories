"""Lean 4 comment/string masking, declaration scanning, and header-signature extraction (`-B -O`-safe)."""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_TOKENS_RE = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")

_LEAN_DECL_RE = re.compile(
    r"^(?:(?:noncomputable|private|protected|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|def|structure|inductive|abbrev|class|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_LEAN_NS_RE = re.compile(r"^(namespace|end)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
_NEXT_DECL_RE = re.compile(
    r"^(?:(?:noncomputable|private|protected|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|def|structure|inductive|abbrev|class|instance|end|namespace)\b"
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def split_source_lines(src: str) -> list[str]:
    """Split source strictly on CRLF/LF newlines without counting a trailing EOF newline."""
    if not src:
        return []
    norm = src.replace("\r\n", "\n")
    if norm.endswith("\n"):
        norm = norm[:-1]
    return norm.split("\n")


def mask(
    source: str,
    *,
    mask_strings: bool = True,
    strict: bool = False,
    error_cls: type[Exception] = RuntimeError,
) -> str:
    """Blank nested `/- ... -/` comments, `-- ...` comments, and optionally string literals,
    preserving character offsets and newlines."""
    out = list(source)
    i, n = 0, len(source)
    depth = 0
    in_str = False

    def blank(pos: int) -> None:
        if source[pos] != "\n":
            out[pos] = " "

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                blank(i)
                blank(i + 1)
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                blank(i)
                blank(i + 1)
                i += 2
            else:
                blank(i)
                i += 1
            continue
        if in_str:
            if mask_strings:
                blank(i)
            if ch == "\\" and i + 1 < n:
                if mask_strings:
                    blank(i + 1)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            blank(i)
            blank(i + 1)
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                blank(i)
                i += 1
        elif ch == '"':
            in_str = True
            if mask_strings:
                blank(i)
            i += 1
        else:
            i += 1

    if strict and depth != 0:
        raise error_cls("Unclosed block comment in Lean source")
    if strict and in_str:
        raise error_cls("Unclosed string in Lean source")
    return "".join(out)


def decl_pattern(kind: str, qualified_id: str) -> re.Pattern[str]:
    """Regex matching a top-level declaration line for `kind` and any suffix of `qualified_id`."""
    parts = qualified_id.split(".")
    cand_names = [".".join(parts[i:]) for i in range(len(parts))]
    cand_alt = "|".join(re.escape(c) for c in cand_names)
    return re.compile(
        rf"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?{re.escape(kind)}\s+"
        rf"(?:_root_\.)?(?:{cand_alt})(?:[\s:({{\[]|$)"
    )


def find_decl(
    lines: list[str],
    kind: str,
    qualified_id: str,
    expected_line: int | None = None,
) -> tuple[bool, list[int]]:
    """Return `(matched_at_expected_line, all_matching_1based_lines)`."""
    pat = decl_pattern(kind, qualified_id)
    if expected_line is not None and 1 <= expected_line <= len(lines):
        if pat.match(lines[expected_line - 1].strip()):
            return True, [expected_line]
    found = [idx for idx, ln in enumerate(lines, 1) if pat.match(ln.strip())]
    return False, found


def find_top_level_assign(
    text: str,
    *,
    allow_where: bool = False,
    allow_equation: bool = False,
    strict_delims: bool = False,
    error_cls: type[Exception] = RuntimeError,
) -> int:
    """Locate the outer `:=` (or `where` / equation `|`) delimiter at delimiter depth 0,
    skipping string literals and nested `let ... :=` bindings."""
    n = len(text)
    stack: list[str] = []
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    pending_lets = 0
    in_str = False
    i = 0
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{⟨":
            stack.append(ch)
            i += 1
            continue
        if ch in ")]}⟩":
            if strict_delims:
                if not stack or stack.pop() != pairs[ch]:
                    raise error_cls("Unbalanced header delimiter")
            else:
                if stack and stack[-1] == pairs[ch]:
                    stack.pop()
                elif stack:
                    stack.pop()
            i += 1
            continue
        if not stack:
            prev_ok = i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")
            if (
                text[i : i + 3] == "let"
                and prev_ok
                and (i + 3 == n or not (text[i + 3].isalnum() or text[i + 3] == "_"))
            ):
                pending_lets += 1
                i += 3
                continue
            if text[i : i + 2] == ":=":
                if pending_lets > 0:
                    pending_lets -= 1
                    i += 2
                    continue
                return i
            if (
                allow_where
                and text[i : i + 5] == "where"
                and prev_ok
                and (i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] == "_"))
            ):
                return i
            if allow_equation and ch == "|":
                line_start = text.rfind("\n", 0, i) + 1
                if not text[line_start:i].strip():
                    if strict_delims and pending_lets > 0:
                        raise error_cls("Unfinished let before equation proof")
                    return i
        i += 1
    return -1


def normalize_header_preserving_strings(text: str) -> str:
    """Collapse whitespace outside string literals while preserving string literal contents verbatim."""
    out: list[str] = []
    in_str = False
    in_ws = False
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
                continue
            out.append(ch)
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            if in_ws and out:
                out.append(" ")
            in_ws = False
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch.isspace():
            in_ws = True
            i += 1
            continue
        if in_ws and out:
            out.append(" ")
        in_ws = False
        out.append(ch)
        i += 1
    return "".join(out).strip()


def header_signature(
    raw_src: str,
    start_line_1based: int,
    *,
    allow_where: bool = False,
    allow_equation: bool = True,
    strict_delims: bool = False,
    error_cls: type[Exception] = RuntimeError,
) -> str:
    """Extract the complete normalized declaration header up to its outer `:=` (or equation `|`/`where`)."""
    cleaned_lines = split_source_lines(mask(raw_src, mask_strings=False, strict=strict_delims, error_cls=error_cls))
    if not (1 <= start_line_1based <= len(cleaned_lines)):
        raise error_cls(f"Invalid header line: {start_line_1based}")
    buf: list[str] = []
    in_str = False
    for idx in range(start_line_1based - 1, len(cleaned_lines)):
        line = cleaned_lines[idx]
        if idx > start_line_1based - 1 and not in_str and _NEXT_DECL_RE.match(line.lstrip()):
            break
        buf.append(line)
        i, n = 0, len(line)
        while i < n:
            ch = line[i]
            if in_str:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
            elif ch == '"':
                in_str = True
            i += 1
        if not in_str:
            joined = "\n".join(buf)
            pos = find_top_level_assign(
                joined,
                allow_where=allow_where,
                allow_equation=allow_equation,
                strict_delims=strict_delims,
                error_cls=error_cls,
            )
            if pos != -1:
                header = normalize_header_preserving_strings(joined[:pos])
                if not header or header.endswith(":"):
                    raise error_cls(f"Truncated header at L{start_line_1based}: {header!r}")
                return header
    raise error_cls(f"Could not locate outer proof delimiter for declaration at line {start_line_1based}")


def parse_lean_file_decls(raw_src: str) -> dict[int, tuple[str, str]]:
    """Map 1-based declaration line numbers in `raw_src` to `(short_name, qualified_full_name)`."""
    lines = split_source_lines(mask(raw_src, mask_strings=True))
    ns: list[str] = []
    out: dict[int, tuple[str, str]] = {}
    for idx, line in enumerate(lines, start=1):
        nm = _LEAN_NS_RE.match(line)
        if nm:
            parts = nm.group(2).split(".")
            if nm.group(1) == "namespace":
                ns.extend(parts)
            elif len(parts) <= len(ns) and ns[-len(parts) :] == parts:
                del ns[-len(parts) :]
            continue
        m = _LEAN_DECL_RE.match(line)
        if m:
            raw_name = m.group(1)
            short_name = raw_name.split(".")[-1]
            full_name = ".".join(ns + [raw_name]) if ns else raw_name
            out[idx] = (short_name, full_name)
    return out
