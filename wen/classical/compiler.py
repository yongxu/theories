#!/usr/bin/env python3
"""Thin, zero-drop, swappable Classical Chinese surface compiler for Wen-Core AST.

Separates the immutable ``Wen-Core AST`` (bone) from three swappable Classical
Chinese surface styles (skin):
  - ``mojing``   (风格甲 · 《墨经》律令体) — terse, formulaic
  - ``sanwen``   (风格乙 · 浅近说理体) — smooth Classical prose connectors
  - ``jingshuo`` (风格丙 · 经说双层体) — concise ``【标】`` canon + lossless ``【说】``/``【证】``

Enforces Three Zeros:
  - ``dropped_tokens == 0``: fail-closed ``CompileError`` on unknown/extra tokens
  - ``silent_guesses == 0``: delegates prose/identifier resolution to
    ``wen/atlas/scripts/resolve_wen.py`` and raises ``HazardError`` on
    ``AMBIGUOUS_OPEN_LOCUS``
  - ``wall_leaks == 0``: raises ``WallLeakError`` when normative ``愿``/``S3``
    content attempts to declare or lower as ``〔理〕`` (S1)

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements). Zero runtime ``history/`` reads.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import importlib.util
import json
from pathlib import Path
import re
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
WEN_ROOT = HERE.parent
ATLAS_ROOT = WEN_ROOT / "atlas"
RESOLVE_WEN_PATH = ATLAS_ROOT / "scripts" / "resolve_wen.py"
KEYWORDS_PATH = HERE / "keyword_bindings.json"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import wenz_codec as wc  # noqa: E402

VALID_STYLES = ("mojing", "sanwen", "jingshuo")
WALL_TAGS = ("理", "验", "愿", "未", "述")
VIS_TAGS = ("透", "藏", "立")
L3_CLAUSE_KEYS = ("设", "行", "则", "故")
L3_META_KEYS = ("截", "护", "底", "耗", "补", "期", "限")

# Bijective surface <-> .wenz expression head maps (zero collision with 00_c0 / 01_c1)
WENZ_TO_SURFACE_HEAD: dict[str, str] = {
    "析": "辨",
    "函": "映",
    "箭": "往",
    "型": "形",
    "界": "界",
    "大": "大",
    "升": "升",
    "全": "凡",
    "有": "有",
    "合": "合",
    "合立": "成",
    "分命": "分命",
    "或": "或",
    "非": "非",
    "然真": "然",
}
SURFACE_TO_WENZ_HEAD: dict[str, str] = {v: k for k, v in WENZ_TO_SURFACE_HEAD.items()}

# Normative markers that cannot be lowered as 〔理〕 (S1) theorems without explicit separation
NORMATIVE_MARKERS = ("应当", "必须", "理当", "应予", "须当")

_CH_DIGITS = "零一二三四五六七八九十"


def _int_to_zh(n: int) -> str:
    if 0 <= n <= 10:
        return _CH_DIGITS[n]
    if 10 < n < 20:
        return "十" + _CH_DIGITS[n - 10]
    if 20 <= n < 100:
        tens, rem = divmod(n, 10)
        return _CH_DIGITS[tens] + "十" + (_CH_DIGITS[rem] if rem else "")
    return str(n)


class CompileError(ValueError):
    """Fail-closed syntax/token/structural error with optional source location."""

    def __init__(self, message: str, line: int | None = None, col: int | None = None) -> None:
        self.line = line
        self.col = col
        loc = f" (line {line}, col {col})" if line is not None and col is not None else ""
        super().__init__(f"{message}{loc}")


class HazardError(CompileError):
    """Raised when resolve_wen flags an unframed AMBIGUOUS_OPEN_LOCUS glyph."""

    def __init__(
        self,
        char: str,
        candidates: list[str],
        reasons: list[str],
        hazard_notes: list[str],
        line: int | None = None,
        col: int | None = None,
    ) -> None:
        self.code = "AMBIGUOUS_OPEN_LOCUS"
        self.char = char
        self.candidates = candidates
        self.reasons = reasons
        self.hazard_notes = hazard_notes
        note_str = f"; hazards={hazard_notes}" if hazard_notes else ""
        msg = (
            f"AMBIGUOUS_OPEN_LOCUS on bare glyph '{char}': "
            f"candidates={candidates}; reasons={reasons}{note_str}"
        )
        super().__init__(msg, line=line, col=col)


class WallLeakError(CompileError):
    """Raised when normative 愿/S3 content tries to declare or lower as 〔理〕 (S1)."""

    def __init__(self, message: str, wall: str = "愿", target_wall: str = "理", line: int | None = None) -> None:
        self.wall = wall
        self.target_wall = target_wall
        super().__init__(f"WALL_LEAK ({wall} -> {target_wall}): {message}", line=line, col=1 if line else None)


_RESOLVER_CACHE: tuple[Any, dict[str, Any]] | None = None


def _load_resolver() -> tuple[Any, dict[str, Any]]:
    """Dynamically import wen/atlas/scripts/resolve_wen.py (zero duplicate lexicon)."""
    global _RESOLVER_CACHE
    if _RESOLVER_CACHE is not None:
        return _RESOLVER_CACHE
    if not RESOLVE_WEN_PATH.exists():
        raise CompileError(f"Atlas resolver not found at {RESOLVE_WEN_PATH}")
    spec = importlib.util.spec_from_file_location("wen_atlas_resolve_wen", RESOLVE_WEN_PATH)
    if spec is None or spec.loader is None:
        raise CompileError(f"Unable to load module spec from {RESOLVE_WEN_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    data = mod.load_resolver_data(ATLAS_ROOT)
    _RESOLVER_CACHE = (mod, data)
    return _RESOLVER_CACHE


def load_keyword_bindings() -> dict[str, Any]:
    return json.loads(KEYWORDS_PATH.read_text(encoding="utf-8"))


def validate_keyword_bindings() -> dict[str, Any]:
    """Validate keyword_bindings.json live against wen/atlas/glyphs/*.json."""
    _, data = _load_resolver()
    senses_by_id: dict[str, dict[str, Any]] = data["senses_by_id"]
    sense_to_char: dict[str, str] = data["sense_to_char"]
    kb = load_keyword_bindings()
    bindings = kb.get("bindings", [])

    errors: list[str] = []
    seen_kw: set[str] = set()
    seen_role: set[str] = set()
    seen_sid: set[str] = set()
    wall_leaks = 0

    for entry in bindings:
        kw = entry.get("keyword", "")
        role = entry.get("role", "")
        sid = entry.get("sense_id", "")
        allowed_s1 = bool(entry.get("allowed_in_s1_proof", False))
        if not kw or not role or not sid:
            errors.append(f"Incomplete binding entry: {entry!r}")
            continue
        if kw in seen_kw:
            errors.append(f"Duplicate keyword: {kw}")
        if role in seen_role:
            errors.append(f"Duplicate role: {role}")
        if sid in seen_sid:
            errors.append(f"Duplicate sense_id: {sid}")
        seen_kw.add(kw)
        seen_role.add(role)
        seen_sid.add(sid)

        if sid not in senses_by_id:
            errors.append(f"Missing Sense.id in atlas: {kw} -> {sid}")
            continue
        ch = sense_to_char.get(sid, "")
        if ch != kw:
            errors.append(f"Glyph mismatch: keyword {kw!r} bound to {sid!r} (char {ch!r})")
        sense = senses_by_id[sid]
        stratum = sense.get("stratum", "")
        status = sense.get("status", "")
        if status == "historical_only":
            errors.append(f"historical_only sense bound: {kw} -> {sid}")
        if status == "collision_flagged":
            errors.append(f"collision_flagged sense bound: {kw} -> {sid}")
        if allowed_s1 and stratum in {"S3", "U"}:
            wall_leaks += 1
            errors.append(f"Wall leak: {stratum} sense {sid} bound to S1 proof syntax ({kw})")

    return {
        "ok": len(errors) == 0 and wall_leaks == 0,
        "count": len(bindings),
        "wall_leaks": wall_leaks,
        "errors": errors,
    }


def _short_name(name: str) -> str:
    return name.split("|", 1)[0]


# ============================================================================
# Surface Lifting: Wen-Core AST -> mojing | sanwen | jingshuo
# ============================================================================

def _format_surface_expr(expr: dict[str, Any]) -> str:
    k = expr["kind"]
    if k == "sym":
        return expr["name"]
    if k == "str":
        return f'"{wc.escape_str(expr["value"])}"'
    if k == "univ_app":
        tail = " ".join(expr["levels"])
        return f"(@ {expr['head']} {tail})" if tail else f"(@ {expr['head']})"
    if k == "lam":
        return f"(映 {_format_surface_params(expr['params'])} {_format_surface_expr(expr['body'])})"
    if k == "forall":
        return f"(凡 {_format_surface_params(expr['params'])} {_format_surface_expr(expr['body'])})"
    if k == "arrow":
        args = " ".join(_format_surface_expr(a) for a in expr["args"])
        return f"(往 {args})"
    if k == "match":
        arms = " ".join(
            f"[{arm['ctor']} ({' '.join(arm['binders'])}) => {_format_surface_expr(arm['body'])}]"
            for arm in expr["arms"]
        )
        return f"(辨 {_format_surface_expr(expr['scrut'])} : {_format_surface_expr(expr['motive'])} {arms})"
    if k == "sort":
        head = WENZ_TO_SURFACE_HEAD.get(expr["sort"], expr["sort"])
        args = " ".join(_format_surface_expr(a) for a in expr["args"])
        return f"({head} {args})"
    if k == "logic":
        head = WENZ_TO_SURFACE_HEAD.get(expr["op"], expr["op"])
        args = " ".join(_format_surface_expr(a) for a in expr["args"])
        return f"({head} {args})"
    if k == "app":
        fn = _format_surface_expr(expr["fn"])
        if not expr["args"]:
            return f"({fn})"
        args = " ".join(_format_surface_expr(a) for a in expr["args"])
        return f"({fn} {args})"
    if k == "raw_expr":
        return wc.format_sexpr(expr["sexpr"])
    raise CompileError(f"Unknown Expr kind in lift: {k!r}")


def _format_surface_params(params: list[dict[str, Any]]) -> str:
    if not params:
        return "()"
    inner = " ".join(f"[{p['name']} : {_format_surface_expr(p['type'])}]" for p in params)
    return f"({inner})"


def _vis_prose(vis: str) -> str:
    if vis == "透":
        return "显透"
    if vis == "藏":
        return "隐藏"
    if vis == "立":
        return "立"
    raise CompileError(f"Unknown visibility tag: {vis!r}")


def _format_univ(univ_params: list[str]) -> str:
    return f" [{' '.join(univ_params)}]" if univ_params else ""


def _canon_summary_for_decl(decl: dict[str, Any]) -> str:
    k = decl["kind"]
    if k == "inductive":
        n_ctors = _int_to_zh(len(decl["ctors"]))
        return f"体「{decl['name']}」〔{decl['wall']}〕，器{n_ctors}。"
    if k == "fn":
        n_params = _int_to_zh(len(decl["params"]))
        if decl.get("body") is None:
            return f"用「{decl['name']}」〔{decl['wall']}〕，立参{n_params}。"
        return f"用「{decl['name']}」〔{decl['wall']}〕，参{n_params}，得 {_format_surface_expr(decl['result_type'])}。"
    if k == "law":
        n_params = _int_to_zh(len(decl["params"]))
        return f"律「{decl['name']}」〔{decl['wall']}〕，参{n_params}，得 {_format_surface_expr(decl['result_type'])}。"
    if k == "axiom":
        return f"立「{decl['name']}」〔{decl['wall']}〕。"
    return "录。"


def _lift_decl(decl: dict[str, Any], style: str) -> str:
    k = decl["kind"]
    if k == "raw_decl":
        raw = f"录 {wc.format_sexpr(decl['sexpr'])}"
        return f"【标】录。\n【说】{raw}" if style == "jingshuo" else raw

    if style == "mojing":
        if k == "inductive":
            head = (
                f"体 {decl['vis']} {decl['name']} 归 {decl['rec_name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 {_format_surface_params(decl['params'])} : {_format_surface_expr(decl['result_type'])}"
            )
            ctors = [
                f"  器 {c['name']} {_format_surface_params(c['params'])} : {_format_surface_expr(c['result_type'])}"
                for c in decl["ctors"]
            ]
            return "\n".join([head, *ctors])
        if k == "fn":
            sig = (
                f"用 {decl['vis']} {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 {_format_surface_params(decl['params'])} : {_format_surface_expr(decl['result_type'])}"
            )
            if decl.get("body") is None:
                return sig
            return f"{sig} :=\n  {_format_surface_expr(decl['body'])}"
        if k == "law":
            sig = (
                f"律 {decl['vis']} {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 {_format_surface_params(decl['params'])} : {_format_surface_expr(decl['result_type'])}"
            )
            return f"{sig} :=\n  {_format_surface_expr(decl['body'])}"
        if k == "axiom":
            return (
                f"立 {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 {_format_surface_params(decl['params'])} : {_format_surface_expr(decl['result_type'])}"
            )

    if style == "sanwen":
        if k == "inductive":
            vp = _vis_prose(decl["vis"])
            head = (
                f"{vp} 体 {decl['name']} 归 {decl['rec_name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 设 {_format_surface_params(decl['params'])} 则 {_format_surface_expr(decl['result_type'])}"
            )
            ctors = [
                f"  器 {c['name']} 设 {_format_surface_params(c['params'])} 则 {_format_surface_expr(c['result_type'])}"
                for c in decl["ctors"]
            ]
            return "\n".join([head, *ctors])
        if k == "fn":
            vp = _vis_prose(decl["vis"])
            sig = (
                f"{vp} 用 {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 设 {_format_surface_params(decl['params'])} 则 {_format_surface_expr(decl['result_type'])}"
            )
            if decl.get("body") is None:
                return sig
            return f"{sig} 为\n  {_format_surface_expr(decl['body'])}"
        if k == "law":
            vp = _vis_prose(decl["vis"])
            sig = (
                f"{vp} 律 {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 设 {_format_surface_params(decl['params'])} 则 {_format_surface_expr(decl['result_type'])}"
            )
            return f"{sig} 证以\n  {_format_surface_expr(decl['body'])}"
        if k == "axiom":
            return (
                f"立 {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 设 {_format_surface_params(decl['params'])} 则 {_format_surface_expr(decl['result_type'])}"
            )

    if style == "jingshuo":
        canon = f"【标】{_canon_summary_for_decl(decl)}"
        if k == "inductive":
            shuo = _lift_decl(decl, "mojing")
            return f"{canon}\n【说】{shuo}"
        if k == "fn":
            shuo = _lift_decl(decl, "mojing")
            return f"{canon}\n【说】{shuo}"
        if k == "law":
            sig = (
                f"律 {decl['vis']} {decl['name']}{_format_univ(decl['univ_params'])} "
                f"〔{decl['wall']}〕 {_format_surface_params(decl['params'])} : {_format_surface_expr(decl['result_type'])}"
            )
            return f"{canon}\n【说】{sig}\n【证】{_format_surface_expr(decl['body'])}"
        if k == "axiom":
            shuo = _lift_decl(decl, "mojing")
            return f"{canon}\n【说】{shuo}"

    raise CompileError(f"Unsupported style {style!r} or decl kind {k!r}")


def lift_ast(ast: dict[str, Any], style: str = "mojing") -> str:
    """Render a Wen-Core AST Program into the requested Classical Chinese style."""
    if style not in VALID_STYLES:
        raise CompileError(f"Unknown style {style!r}; expected one of {VALID_STYLES}")
    if ast.get("kind") != "program":
        raise CompileError(f"lift_ast expects a Program AST, got kind={ast.get('kind')!r}")

    lines: list[str] = []
    for c in ast.get("comments", []):
        lines.append(c)
    if ast.get("comments"):
        lines.append("")

    for mod in ast["modules"]:
        zh = wc.escape_str(mod["zh_label"])
        en = wc.escape_str(mod["en_label"])
        uid = mod["unit_id"]
        if style == "mojing":
            lines.append(f'卷 {uid}|"{zh}"|"{en}"')
        elif style == "sanwen":
            lines.append(f'卷「{uid}」· "{zh}"|"{en}"')
        else:
            lines.append(f'【标】卷 {uid}|"{zh}"|"{en}"')
        for decl in mod["decls"]:
            lines.append(_lift_decl(decl, style))
        if style == "sanwen":
            lines.append(f"终「{uid}」")
        else:
            lines.append(f"终 {uid}")
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def lift_from_wenz(wenz_text: str, style: str = "mojing") -> str:
    """Lift raw .wenz source text directly into mojing | sanwen | jingshuo."""
    ast = wc.wenz_to_ast(wenz_text)
    return lift_ast(ast, style=style)


# ============================================================================
# Surface Lexer & Parser: mojing | sanwen | jingshuo -> Wen-Core AST
# ============================================================================

@dataclass(frozen=True)
class STok:
    kind: str  # PUNCT, STR, SYM, TAG
    value: str
    line: int
    col: int


_TWO_CHAR_TOKS = (":=", "=>", "【标】", "【说】", "【证】")
_SINGLE_PUNCT = frozenset("()[]{}:|·「」〔〕")


def _tokenize_surface(text: str) -> tuple[list[STok], list[str]]:
    tokens: list[STok] = []
    comments: list[str] = []
    i = 0
    n = len(text)
    line = 1
    col = 1

    while i < n:
        ch = text[i]
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == ";":
            start = i
            while i < n and text[i] != "\n":
                i += 1
            comments.append(text[start:i])
            continue
        matched_tag = None
        for tag in ("【标】", "【说】", "【证】"):
            if text.startswith(tag, i):
                matched_tag = tag
                break
        if matched_tag is not None:
            tokens.append(STok("TAG", matched_tag, line, col))
            i += len(matched_tag)
            col += len(matched_tag)
            continue
        if ch == ":" and i + 1 < n and text[i + 1] == "=":
            tokens.append(STok("PUNCT", ":=", line, col))
            i += 2
            col += 2
            continue
        if ch == "=" and i + 1 < n and text[i + 1] == ">":
            tokens.append(STok("PUNCT", "=>", line, col))
            i += 2
            col += 2
            continue
        if ch in _SINGLE_PUNCT:
            tokens.append(STok("PUNCT", ch, line, col))
            i += 1
            col += 1
            continue
        if ch == '"':
            s_line, s_col = line, col
            i += 1
            col += 1
            buf: list[str] = []
            closed = False
            while i < n:
                c = text[i]
                if c == "\\":
                    if i + 1 >= n:
                        raise CompileError("Unterminated string escape", line, col)
                    nxt = text[i + 1]
                    if nxt == "n":
                        buf.append("\n")
                    elif nxt == "t":
                        buf.append("\t")
                    elif nxt == "r":
                        buf.append("\r")
                    else:
                        buf.append(nxt)
                    i += 2
                    col += 2
                    continue
                if c == '"':
                    i += 1
                    col += 1
                    closed = True
                    break
                if c == "\n":
                    line += 1
                    col = 1
                else:
                    col += 1
                buf.append(c)
                i += 1
            if not closed:
                raise CompileError("Unterminated string literal", s_line, s_col)
            tokens.append(STok("STR", "".join(buf), s_line, s_col))
            continue

        s_line, s_col = line, col
        start = i
        while i < n:
            c = text[i]
            if c in " \t\r\n;()[]{}\"·「」〔〕":
                break
            if c == "【" and (text.startswith("【标】", i) or text.startswith("【说】", i) or text.startswith("【证】", i)):
                break
            if c == ":" and i + 1 < n and text[i + 1] == "=":
                break
            if c == "=" and i + 1 < n and text[i + 1] == ">":
                break
            if c == ":" and (i == start or (i > start and text[i - 1] in " \t")):
                break
            if c == "|" and i + 1 < n and text[i + 1] == '"':
                if i > start:
                    tokens.append(STok("SYM", text[start:i], s_line, s_col))
                tokens.append(STok("PUNCT", "|", line, col))
                i += 1
                col += 1
                start = i
                s_line, s_col = line, col
                break
            i += 1
            col += 1
        if i > start:
            tokens.append(STok("SYM", text[start:i], s_line, s_col))

    return tokens, comments


class _SurfaceParser:
    def __init__(self, tokens: list[STok], comments: list[str], text: str) -> None:
        self.tokens = tokens
        self.comments = comments
        self.text = text
        self.pos = 0
        self.n = len(tokens)

    def _peek(self, offset: int = 0) -> STok | None:
        idx = self.pos + offset
        return self.tokens[idx] if 0 <= idx < self.n else None

    def _next(self) -> STok:
        tok = self._peek()
        if tok is None:
            raise CompileError("Unexpected end of Classical Chinese source")
        self.pos += 1
        return tok

    def _expect(self, value: str, kind: str | None = None) -> STok:
        tok = self._peek()
        if tok is None:
            raise CompileError(f"Expected '{value}' but reached end of input")
        if tok.value != value or (kind is not None and tok.kind != kind):
            raise CompileError(f"Expected '{value}' but found '{tok.value}'", tok.line, tok.col)
        self.pos += 1
        return tok

    def _at(self, value: str) -> bool:
        tok = self._peek()
        return tok is not None and tok.value == value

    def _at_kind(self, kind: str) -> bool:
        tok = self._peek()
        return tok is not None and tok.kind == kind

    def _parse_wall(self) -> str:
        self._expect("〔", "PUNCT")
        wt = self._next()
        if wt.kind != "SYM" or wt.value not in WALL_TAGS:
            raise CompileError(f"Invalid wall tag '{wt.value}'; expected one of {WALL_TAGS}", wt.line, wt.col)
        self._expect("〕", "PUNCT")
        return wt.value

    def _parse_vis(self, style: str) -> str:
        tok = self._next()
        if style == "sanwen":
            if tok.value == "显透":
                return "透"
            if tok.value == "隐藏":
                return "藏"
            if tok.value == "立":
                return "立"
            raise CompileError(f"Invalid sanwen visibility '{tok.value}'", tok.line, tok.col)
        if tok.value not in VIS_TAGS:
            raise CompileError(f"Invalid visibility tag '{tok.value}'; expected one of {VIS_TAGS}", tok.line, tok.col)
        return tok.value

    def _parse_univ_params(self) -> list[str]:
        if not self._at("["):
            return []
        self._next()
        levels: list[str] = []
        while not self._at("]"):
            tok = self._next()
            if tok.kind != "SYM":
                raise CompileError(f"Universe parameter must be a symbol, got '{tok.value}'", tok.line, tok.col)
            levels.append(tok.value)
        self._expect("]", "PUNCT")
        return levels

    def _parse_raw_sexpr(self) -> dict[str, Any]:
        tok = self._next()
        if tok.kind == "SYM":
            return {"t": "sym", "v": tok.value}
        if tok.kind == "STR":
            return {"t": "str", "v": tok.value}
        if tok.kind == "PUNCT" and tok.value in {":", ":=", "=>", "|"}:
            return {"t": "sym", "v": tok.value}
        if tok.value == "(":
            items: list[dict[str, Any]] = []
            while not self._at(")"):
                items.append(self._parse_raw_sexpr())
            self._expect(")", "PUNCT")
            return {"t": "list", "items": items}
        if tok.value == "[":
            items = []
            while not self._at("]"):
                items.append(self._parse_raw_sexpr())
            self._expect("]", "PUNCT")
            return {"t": "bracket", "items": items}
        raise CompileError(f"Unexpected token '{tok.value}' in raw S-expression", tok.line, tok.col)

    def _parse_params(self) -> list[dict[str, Any]]:
        self._expect("(", "PUNCT")
        params: list[dict[str, Any]] = []
        while not self._at(")"):
            self._expect("[", "PUNCT")
            name_tok = self._next()
            if name_tok.kind != "SYM":
                raise CompileError(f"Parameter name must be a symbol, got '{name_tok.value}'", name_tok.line, name_tok.col)
            self._expect(":", "PUNCT")
            ptype = self._parse_expr()
            self._expect("]", "PUNCT")
            params.append({"name": name_tok.value, "type": ptype})
        self._expect(")", "PUNCT")
        return params

    def _parse_match_arm(self) -> dict[str, Any]:
        self._expect("[", "PUNCT")
        ctor_tok = self._next()
        if ctor_tok.kind != "SYM":
            raise CompileError(f"Match arm constructor must be a symbol, got '{ctor_tok.value}'", ctor_tok.line, ctor_tok.col)
        self._expect("(", "PUNCT")
        binders: list[str] = []
        while not self._at(")"):
            bt = self._next()
            if bt.kind != "SYM":
                raise CompileError(f"Match binder must be a symbol, got '{bt.value}'", bt.line, bt.col)
            binders.append(bt.value)
        self._expect(")", "PUNCT")
        self._expect("=>", "PUNCT")
        body = self._parse_expr()
        self._expect("]", "PUNCT")
        return {"ctor": ctor_tok.value, "binders": binders, "body": body}

    def _parse_expr(self) -> dict[str, Any]:
        tok = self._peek()
        if tok is None:
            raise CompileError("Unexpected end of input while parsing expression")
        if tok.kind == "SYM":
            self.pos += 1
            return {"kind": "sym", "name": tok.value}
        if tok.kind == "STR":
            self.pos += 1
            return {"kind": "str", "value": tok.value}
        if tok.kind == "PUNCT" and tok.value == "(":
            self.pos += 1
            if self._at(")"):
                self.pos += 1
                return {"kind": "raw_expr", "sexpr": {"t": "list", "items": []}}
            head_tok = self._peek()
            if head_tok is None:
                raise CompileError("Unclosed '(' in expression", tok.line, tok.col)
            if head_tok.kind == "SYM":
                hv = head_tok.value
                if hv == "@":
                    self.pos += 1
                    fn_tok = self._next()
                    if fn_tok.kind != "SYM":
                        raise CompileError(f"Expected symbol after '@', got '{fn_tok.value}'", fn_tok.line, fn_tok.col)
                    level_exprs: list[dict[str, Any]] = []
                    while not self._at(")"):
                        level_exprs.append(self._parse_expr())
                    self._expect(")", "PUNCT")
                    if all(le["kind"] == "sym" for le in level_exprs):
                        return {"kind": "univ_app", "head": fn_tok.value, "levels": [le["name"] for le in level_exprs]}
                    return {"kind": "app", "fn": {"kind": "sym", "name": "@"}, "args": [{"kind": "sym", "name": fn_tok.value}, *level_exprs]}
                if hv in {"映", "函"}:
                    self.pos += 1
                    params = self._parse_params()
                    body = self._parse_expr()
                    self._expect(")", "PUNCT")
                    return {"kind": "lam", "params": params, "body": body}
                if hv in {"凡", "全"}:
                    self.pos += 1
                    params = self._parse_params()
                    body = self._parse_expr()
                    self._expect(")", "PUNCT")
                    return {"kind": "forall", "params": params, "body": body}
                if hv in {"往", "箭"}:
                    self.pos += 1
                    args: list[dict[str, Any]] = []
                    while not self._at(")"):
                        args.append(self._parse_expr())
                    self._expect(")", "PUNCT")
                    return {"kind": "arrow", "args": args}
                if hv in {"辨", "析"}:
                    self.pos += 1
                    scrut = self._parse_expr()
                    self._expect(":", "PUNCT")
                    motive = self._parse_expr()
                    arms: list[dict[str, Any]] = []
                    while not self._at(")"):
                        arms.append(self._parse_match_arm())
                    self._expect(")", "PUNCT")
                    return {"kind": "match", "scrut": scrut, "motive": motive, "arms": arms}
                if hv in {"形", "型", "界", "升", "大"}:
                    self.pos += 1
                    w_sort = SURFACE_TO_WENZ_HEAD.get(hv, hv)
                    args = []
                    while not self._at(")"):
                        args.append(self._parse_expr())
                    self._expect(")", "PUNCT")
                    return {"kind": "sort", "sort": w_sort, "args": args}
                if hv in {"合", "成", "合立", "分命", "或", "非", "有", "然", "然真"}:
                    self.pos += 1
                    w_op = SURFACE_TO_WENZ_HEAD.get(hv, hv)
                    args = []
                    while not self._at(")"):
                        args.append(self._parse_expr())
                    self._expect(")", "PUNCT")
                    return {"kind": "logic", "op": w_op, "args": args}

            fn = self._parse_expr()
            args = []
            while not self._at(")"):
                args.append(self._parse_expr())
            self._expect(")", "PUNCT")
            return {"kind": "app", "fn": fn, "args": args}
        if tok.kind == "PUNCT" and tok.value == "[":
            return {"kind": "raw_expr", "sexpr": self._parse_raw_sexpr()}
        raise CompileError(f"Unexpected token '{tok.value}' in expression", tok.line, tok.col)

    def _read_jingshuo_canon_tokens(self) -> tuple[list[STok], int]:
        tok = self._expect("【标】", "TAG")
        canon_line = tok.line
        canon_tokens: list[STok] = []
        while True:
            nxt = self._peek()
            if nxt is None or nxt.line != canon_line:
                break
            if nxt.kind == "TAG":
                break
            canon_tokens.append(self._next())
        return canon_tokens, canon_line

    def _verify_jingshuo_canon(self, canon_tokens: list[STok], decl: dict[str, Any], canon_line: int) -> None:
        if not canon_tokens:
            raise CompileError("Empty '【标】' canon summary line in jingshuo declaration", canon_line, 1)
        canon_wall: str | None = None
        for idx in range(len(canon_tokens) - 2):
            if (
                canon_tokens[idx].kind == "PUNCT"
                and canon_tokens[idx].value == "〔"
                and canon_tokens[idx + 1].kind == "SYM"
                and canon_tokens[idx + 2].kind == "PUNCT"
                and canon_tokens[idx + 2].value == "〕"
            ):
                canon_wall = canon_tokens[idx + 1].value
                break
        decl_wall = decl.get("wall")
        if canon_wall is not None and decl_wall is not None and canon_wall != decl_wall:
            raise WallLeakError(
                f"jingshuo '【标】' wall 〔{canon_wall}〕 contradicts '【说】' wall 〔{decl_wall}〕",
                wall=decl_wall,
                target_wall=canon_wall,
                line=canon_line,
            )
        expected_canon = _canon_summary_for_decl(decl)
        expected_tokens, _ = _tokenize_surface(expected_canon)
        actual_sig = [(t.kind, t.value) for t in canon_tokens]
        expected_sig = [(t.kind, t.value) for t in expected_tokens]
        if actual_sig != expected_sig:
            raise CompileError(
                f"jingshuo '【标】' line does not match '【说】' declaration (expected {expected_canon!r})",
                canon_line,
                1,
            )

    def _parse_decl(self, style: str) -> dict[str, Any]:
        if style == "jingshuo":
            tok = self._peek()
            if tok is None or tok.value != "【标】":
                raise CompileError(
                    f"Expected '【标】' in jingshuo declaration, got {tok.value if tok else 'EOF'}",
                    tok.line if tok else None,
                    tok.col if tok else None,
                )
            canon_tokens, canon_line = self._read_jingshuo_canon_tokens()
            self._expect("【说】", "TAG")
            decl = self._parse_mojing_decl(require_law_body=False)
            if decl["kind"] == "law":
                if decl.get("body") is not None:
                    raise CompileError(
                        "jingshuo '律' declaration cannot specify both ':=' and '【证】'",
                        canon_line,
                        1,
                    )
                self._expect("【证】", "TAG")
                decl["body"] = self._parse_expr()
            self._verify_jingshuo_canon(canon_tokens, decl, canon_line)
            return decl
        if style == "sanwen":
            return self._parse_sanwen_decl()
        return self._parse_mojing_decl()

    def _parse_mojing_decl(self, require_law_body: bool = True) -> dict[str, Any]:
        head = self._next()
        if head.value == "录":
            return {"kind": "raw_decl", "sexpr": self._parse_raw_sexpr()}
        if head.value == "体":
            vis = self._parse_vis("mojing")
            name = self._next().value
            self._expect("归", "SYM")
            rec_name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            params = self._parse_params()
            self._expect(":", "PUNCT")
            result_type = self._parse_expr()
            ctors: list[dict[str, Any]] = []
            while self._at("器"):
                self._next()
                cname = self._next().value
                cparams = self._parse_params()
                self._expect(":", "PUNCT")
                ctype = self._parse_expr()
                ctors.append({"name": cname, "params": cparams, "result_type": ctype})
            return {
                "kind": "inductive",
                "vis": vis,
                "name": name,
                "rec_name": rec_name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "ctors": ctors,
            }
        if head.value == "用":
            vis = self._parse_vis("mojing")
            name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            params = self._parse_params()
            self._expect(":", "PUNCT")
            result_type = self._parse_expr()
            body: dict[str, Any] | None = None
            if self._at(":="):
                self._next()
                body = self._parse_expr()
            return {
                "kind": "fn",
                "vis": vis,
                "name": name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "body": body,
            }
        if head.value == "律":
            vis = self._parse_vis("mojing")
            name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            params = self._parse_params()
            self._expect(":", "PUNCT")
            result_type = self._parse_expr()
            body_expr: dict[str, Any] | None = None
            if require_law_body:
                self._expect(":=", "PUNCT")
                body_expr = self._parse_expr()
            elif self._at(":="):
                eq_tok = self._peek()
                raise CompileError(
                    "jingshuo '律' declaration must place its proof body under '【证】', not ':='",
                    eq_tok.line if eq_tok else None,
                    eq_tok.col if eq_tok else None,
                )
            return {
                "kind": "law",
                "vis": vis,
                "name": name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "body": body_expr,
            }
        if head.value == "立":
            name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            params = self._parse_params()
            self._expect(":", "PUNCT")
            result_type = self._parse_expr()
            return {
                "kind": "axiom",
                "vis": "立",
                "name": name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
            }
        raise CompileError(f"Unknown declaration keyword '{head.value}'", head.line, head.col)

    def _parse_sanwen_decl(self) -> dict[str, Any]:
        tok = self._peek()
        if tok is None:
            raise CompileError("Unexpected end of input in sanwen declaration")
        if tok.value == "录":
            self._next()
            return {"kind": "raw_decl", "sexpr": self._parse_raw_sexpr()}
        if tok.value == "立":
            # Could be `立 用 ...` (postulate fn) or `立 name ...` (standalone axiom)
            nxt = self._peek(1)
            if nxt is not None and nxt.value in {"用", "体", "律"}:
                vis = self._parse_vis("sanwen")
                dkind = self._next().value
            else:
                self._next()
                name = self._next().value
                univ_params = self._parse_univ_params()
                wall = self._parse_wall()
                self._expect("设", "SYM")
                params = self._parse_params()
                self._expect("则", "SYM")
                result_type = self._parse_expr()
                return {
                    "kind": "axiom",
                    "vis": "立",
                    "name": name,
                    "univ_params": univ_params,
                    "wall": wall,
                    "params": params,
                    "result_type": result_type,
                }
        else:
            vis = self._parse_vis("sanwen")
            dkind = self._next().value

        if dkind == "体":
            name = self._next().value
            self._expect("归", "SYM")
            rec_name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            self._expect("设", "SYM")
            params = self._parse_params()
            self._expect("则", "SYM")
            result_type = self._parse_expr()
            ctors: list[dict[str, Any]] = []
            while self._at("器"):
                self._next()
                cname = self._next().value
                self._expect("设", "SYM")
                cparams = self._parse_params()
                self._expect("则", "SYM")
                ctype = self._parse_expr()
                ctors.append({"name": cname, "params": cparams, "result_type": ctype})
            return {
                "kind": "inductive",
                "vis": vis,
                "name": name,
                "rec_name": rec_name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "ctors": ctors,
            }
        if dkind == "用":
            name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            self._expect("设", "SYM")
            params = self._parse_params()
            self._expect("则", "SYM")
            result_type = self._parse_expr()
            body: dict[str, Any] | None = None
            if self._at("为"):
                self._next()
                body = self._parse_expr()
            return {
                "kind": "fn",
                "vis": vis,
                "name": name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "body": body,
            }
        if dkind == "律":
            name = self._next().value
            univ_params = self._parse_univ_params()
            wall = self._parse_wall()
            self._expect("设", "SYM")
            params = self._parse_params()
            self._expect("则", "SYM")
            result_type = self._parse_expr()
            self._expect("证以", "SYM")
            body_expr = self._parse_expr()
            return {
                "kind": "law",
                "vis": vis,
                "name": name,
                "univ_params": univ_params,
                "wall": wall,
                "params": params,
                "result_type": result_type,
                "body": body_expr,
            }
        raise CompileError(f"Unknown sanwen declaration kind '{dkind}'", tok.line, tok.col)

    def parse_program(self) -> dict[str, Any]:
        modules: list[dict[str, Any]] = []
        while self.pos < self.n:
            first = self._peek()
            if first is None:
                break
            if first.value == "【标】":
                style = "jingshuo"
                self._next()
                self._expect("卷", "SYM")
                uid = self._next().value
                self._expect("|", "PUNCT")
                zh = self._next()
                self._expect("|", "PUNCT")
                en = self._next()
                if zh.kind != "STR" or en.kind != "STR":
                    raise CompileError("Module labels must be quoted strings", zh.line, zh.col)
            elif first.value == "卷":
                self._next()
                if self._at("「"):
                    style = "sanwen"
                    self._next()
                    uid = self._next().value
                    self._expect("」", "PUNCT")
                    self._expect("·", "PUNCT")
                    zh = self._next()
                    self._expect("|", "PUNCT")
                    en = self._next()
                else:
                    style = "mojing"
                    uid = self._next().value
                    self._expect("|", "PUNCT")
                    zh = self._next()
                    self._expect("|", "PUNCT")
                    en = self._next()
                if zh.kind != "STR" or en.kind != "STR":
                    raise CompileError("Module labels must be quoted strings", zh.line, zh.col)
            else:
                raise CompileError(f"Unexpected top-level token '{first.value}'", first.line, first.col)

            decls: list[dict[str, Any]] = []
            while not self._at("终"):
                if self.pos >= self.n:
                    raise CompileError(f"Unclosed module '{uid}' (missing '终')")
                decls.append(self._parse_decl(style))
            self._expect("终", "SYM")
            if style == "sanwen":
                self._expect("「", "PUNCT")
                end_id = self._next().value
                self._expect("」", "PUNCT")
            else:
                end_id = self._next().value
            if end_id != uid:
                raise CompileError(f"Module close mismatch: opened '{uid}', closed '{end_id}'")

            modules.append({
                "kind": "module",
                "unit_id": uid,
                "zh_label": zh.value,
                "en_label": en.value,
                "decls": decls,
            })

        return {
            "kind": "program",
            "schema_version": wc.AST_SCHEMA_VERSION,
            "modules": modules,
            "comments": self.comments,
        }


# ============================================================================
# Channel B: L3 Claim / Law IR Parser (Zero-Drop, Hazard-Gated, Wall-Checked)
# ============================================================================

_L3_HEADER_RE = re.compile(r"^境「([^」]+)」〔([理验愿未述])〕[：:]\s*$")
_L3_LINE_RE = re.compile(r"^([设行则故截护底耗补期限])[：:]\s*(.+?)\s*$")


def _check_text_hazards(text: str, resolver_mod: Any, data: dict[str, Any], line_no: int | None = None) -> dict[str, Any]:
    res = resolver_mod.resolve_text(text, data)
    for tok in res["tokens"]:
        if tok["kind"] == "AMBIGUOUS_OPEN_LOCUS":
            raise HazardError(
                char=tok["surface"],
                candidates=tok["candidates"],
                reasons=tok["reasons"],
                hazard_notes=tok.get("hazard_notes", []),
                line=line_no,
                col=tok["start"] + 1,
            )
    return res


def parse_l3_claim(text: str, check_hazards: bool = True, check_walls: bool = True) -> dict[str, Any]:
    """Parse a Channel B L3 Classical Chinese claim into a validated Wen-Core AST."""
    resolver_mod, data = _load_resolver()
    raw_lines = [ln.strip() for ln in text.splitlines() if ln.strip() and not ln.strip().startswith(";")]
    if not raw_lines:
        raise CompileError("Empty L3 claim input")

    hm = _L3_HEADER_RE.match(raw_lines[0])
    if hm is None:
        raise CompileError(f"Malformed L3 header: {raw_lines[0]!r}", line=1, col=1)
    claim_id, wall = hm.group(1), hm.group(2)

    clauses: dict[str, list[str]] = {k: [] for k in L3_CLAUSE_KEYS}
    meta: dict[str, list[str]] = {k: [] for k in L3_META_KEYS}
    resolutions: dict[str, list[dict[str, Any]]] = {}
    triggered_dynamics: set[str] = set()
    triggered_anchors: set[str] = set()

    for idx, line in enumerate(raw_lines[1:], start=2):
        lm = _L3_LINE_RE.match(line)
        if lm is None:
            raise CompileError(f"Unknown or malformed L3 clause line: {line!r}", line=idx, col=1)
        key, content = lm.group(1), lm.group(2)

        if check_walls and wall == "理":
            for marker in NORMATIVE_MARKERS:
                if marker in content:
                    raise WallLeakError(
                        f"Normative marker '{marker}' found inside 〔理〕 claim '{claim_id}': {content}",
                        wall="愿",
                        target_wall="理",
                        line=idx,
                    )

        if check_hazards:
            res = _check_text_hazards(content, resolver_mod, data, line_no=idx)
            # Also detect normative S3 sense leaking into 〔理〕 clause
            if check_walls and wall == "理":
                for tok in res["tokens"]:
                    if tok["kind"] == "SENSE" and tok.get("stratum") == "S3":
                        raise WallLeakError(
                            f"S3 normative sense '{tok['sense_id']}' cannot lower as 〔理〕 (S1) in claim '{claim_id}'",
                            wall="愿",
                            target_wall="理",
                            line=idx,
                        )
            resolutions.setdefault(key, []).append({
                "text": content,
                "ambiguous_count": res["ambiguous_count"],
                "unmapped_chars": [t["surface"] for t in res["tokens"] if t["kind"] == "UNMAPPED_CHAR"],
                "triggered_dynamics": res["triggered_dynamics"],
            })
            triggered_dynamics.update(res["triggered_dynamics"])
            triggered_anchors.update(res["triggered_lean_anchors"])

        if key in clauses:
            clauses[key].append(content)
        else:
            meta[key].append(content)

    # Reject pure normative wall claims masquerading as S1 proof lowering
    if check_walls and wall == "愿":
        resolutions.setdefault("_wall_notice", []).append({
            "text": "Normative W2 (〔愿〕) claim preserved under its own wall; forbidden from lowering as 〔理〕 (S1)."
        })

    return {
        "kind": "l3_claim",
        "schema_version": wc.AST_SCHEMA_VERSION,
        "claim_id": claim_id,
        "wall": wall,
        "clauses": clauses,
        "meta": meta,
        "resolutions": resolutions,
        "triggered_dynamics": sorted(triggered_dynamics),
        "triggered_lean_anchors": sorted(triggered_anchors),
    }


def parse_classical(text: str) -> dict[str, Any]:
    """Parse Classical Chinese source (Channel A 3-style program OR Channel B L3 claim)."""
    stripped = "\n".join(ln for ln in text.splitlines() if ln.strip() and not ln.strip().startswith(";")).lstrip()
    if stripped.startswith("境「"):
        return parse_l3_claim(text)
    tokens, comments = _tokenize_surface(text)
    if not tokens:
        raise CompileError("Empty Classical Chinese input")
    return _SurfaceParser(tokens, comments, text).parse_program()


def lower_to_wenz(
    ast: dict[str, Any],
    include_comments: bool = True,
    allow_normative_wall: bool = False,
) -> str:
    """Lower a Wen-Core AST Program into canonical .wenz S-expression IR.

    Enforces wall separation by default: raises ``WallLeakError`` if a
    normative ``〔愿〕`` ``law`` attempts to lower as a theorem or if an
    ``l3_claim`` tagged ``〔愿〕`` attempts to lower directly to S1 proof IR.
    Pass ``allow_normative_wall=True`` only when losslessly round-tripping
    existing ``.wenz`` files whose ``(愿)`` wall tag is preserved verbatim.
    """
    if ast.get("kind") == "l3_claim":
        if ast.get("wall") == "愿":
            raise WallLeakError(
                f"Cannot lower normative 〔愿〕 L3 claim '{ast['claim_id']}' into S1 〔理〕 .wenz proof IR",
                wall="愿",
                target_wall="理",
            )
        raise CompileError("Channel B L3Claim lowers to VerifiedVerdictWasm JSON, not .wenz module IR")
    if ast.get("kind") != "program":
        raise CompileError(f"Expected Program AST, got kind={ast.get('kind')!r}")
    if not allow_normative_wall:
        for mod in ast["modules"]:
            for decl in mod["decls"]:
                if decl.get("kind") == "law" and decl.get("wall") == "愿":
                    raise WallLeakError(
                        f"Normative 〔愿〕 law '{decl['name']}' cannot be emitted as a proof theorem",
                        wall="愿",
                        target_wall="理",
                    )
    return wc.ast_to_wenz(ast, include_comments=include_comments)


def check_atlas_laws_and_specimens() -> dict[str, Any]:
    """Audit all 36 wen/atlas/laws.json entries and 20 SPEC-01..20 specimens."""
    resolver_mod, data = _load_resolver()
    sp = resolver_mod.check_specimens(data)
    lw = resolver_mod.check_laws(data)
    dropped_tokens = sum(len(r["unmapped_chars"]) for r in sp["specimens"]) + sum(
        len(r["unmapped_chars"]) for r in lw["laws"]
    )
    silent_guesses = sum(r["ambiguous_count"] for r in sp["specimens"]) + sum(
        r["ambiguous_count"] for r in lw["laws"]
    )
    return {
        "ok": sp["ok"] and lw["ok"] and dropped_tokens == 0 and silent_guesses == 0,
        "specimens": {"passed": sp["passed"], "total": sp["total"], "ok": sp["ok"]},
        "laws": {"passed": lw["passed"], "total": lw["total"], "ok": lw["ok"]},
        "dropped_tokens": dropped_tokens,
        "silent_guesses": silent_guesses,
    }


def _cmd_lift(args: argparse.Namespace) -> int:
    text = args.input.read_text(encoding="utf-8")
    out = lift_from_wenz(text, style=args.style)
    if args.output:
        args.output.write_text(out, encoding="utf-8")
    else:
        sys.stdout.write(out)
    return 0


def _cmd_lower(args: argparse.Namespace) -> int:
    text = args.input.read_text(encoding="utf-8")
    ast = parse_classical(text)
    out = lower_to_wenz(ast)
    if args.output:
        args.output.write_text(out, encoding="utf-8")
    else:
        sys.stdout.write(out)
    return 0


def _cmd_roundtrip(args: argparse.Namespace) -> int:
    orig = args.input.read_text(encoding="utf-8")
    styles = VALID_STYLES if args.style == "all" else (args.style,)
    all_ok = True
    for st in styles:
        lifted = lift_from_wenz(orig, style=st)
        ast = parse_classical(lifted)
        rt = lower_to_wenz(ast)
        eq = wc.sexpr_equal(orig, rt)
        status = "PASS" if eq else "FAIL"
        print(f"[{status}] {args.input.name} ({st}) sexpr_equal={eq}")
        if not eq:
            all_ok = False
    return 0 if all_ok else 1


def _cmd_check(args: argparse.Namespace) -> int:
    kb = validate_keyword_bindings()
    atlas = check_atlas_laws_and_specimens()
    if args.json:
        print(json.dumps({"keyword_bindings": kb, "atlas": atlas}, ensure_ascii=False, indent=2))
    else:
        print(f"keywords: {'PASS' if kb['ok'] else 'FAIL'} ({kb['count']} bound, wall_leaks={kb['wall_leaks']})")
        print(
            f"atlas: {'PASS' if atlas['ok'] else 'FAIL'} "
            f"specimens={atlas['specimens']['passed']}/{atlas['specimens']['total']} "
            f"laws={atlas['laws']['passed']}/{atlas['laws']['total']} "
            f"dropped_tokens={atlas['dropped_tokens']} silent_guesses={atlas['silent_guesses']}"
        )
    return 0 if (kb["ok"] and atlas["ok"]) else 1


def _cmd_compare_styles(args: argparse.Namespace) -> int:
    orig = args.input.read_text(encoding="utf-8")
    for st in VALID_STYLES:
        print(f"=== STYLE: {st} ===")
        print(lift_from_wenz(orig, style=st))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="wen-classical",
        description="Zero-drop swappable Classical Chinese surface compiler for Wen-Core AST",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_lift = sub.add_parser("lift", help="Lift .wenz IR into Classical Chinese style")
    p_lift.add_argument("input", type=Path)
    p_lift.add_argument("--style", choices=VALID_STYLES, default="mojing")
    p_lift.add_argument("-o", "--output", type=Path)
    p_lift.set_defaults(func=_cmd_lift)

    p_lower = sub.add_parser("lower", help="Lower Classical Chinese surface into .wenz IR")
    p_lower.add_argument("input", type=Path)
    p_lower.add_argument("-o", "--output", type=Path)
    p_lower.set_defaults(func=_cmd_lower)

    p_rt = sub.add_parser("roundtrip", help="Verify lossless .wenz -> style -> parse -> .wenz round-trip")
    p_rt.add_argument("input", type=Path)
    p_rt.add_argument("--style", choices=(*VALID_STYLES, "all"), default="all")
    p_rt.set_defaults(func=_cmd_roundtrip)

    p_chk = sub.add_parser("check", help="Validate keyword_bindings.json and all 36 laws + 20 SPEC-*")
    p_chk.add_argument("--json", action="store_true")
    p_chk.set_defaults(func=_cmd_check)

    p_cmp = sub.add_parser("compare-styles", help="Print side-by-side mojing / sanwen / jingshuo liftings")
    p_cmp.add_argument("input", type=Path)
    p_cmp.set_defaults(func=_cmd_compare_styles)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
