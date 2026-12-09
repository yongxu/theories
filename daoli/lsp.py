"""`daoli lsp`: a JSON-RPC 2.0 language server for Chinese 道理 / 文 text.

Pure Python 3.11+ standard library; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals).

What it serves, per open document:

* ``textDocument/publishDiagnostics`` — the text is split on Chinese sentence
  boundaries (``。！？；`` and newlines); each sentence is compiled with
  ``compile_chinese_sentence`` against a document-local ``VerbRegistry`` that
  grows top-to-bottom as ``X者，Y也`` definitions are met
  (``define_verb_from_chinese``). Firewall 2 / compilation errors
  (``E-FW2-DUAL-BARE``, ``E-FW2-SMUGGLE``, ``E-READ-IMPORT``, ...) are Errors;
  Rule 2 ``UNMAPPED_YET`` glyphs are Information, worded as *still unknown*
  (``依然未知``), never as deadwood.
* ``textDocument/hover`` — register and stratum, Firewall 2 taint and
  ``lean_anchors``, ``OperatorKind`` with its ``ConstId 1..=23`` combinator,
  the role projection (SemExpr / zh-23 slot -> cgg-11 -> kernel-8), the
  matching ``VerbSchema`` (document-local definitions included), Rule 2 status
  and a gloss.
* ``textDocument/documentSymbol`` — one symbol per sentence; verb definitions
  are ``Function`` (12), other claims ``Variable`` (13).

Positions follow LSP's default UTF-16 code-unit columns.
"""

from __future__ import annotations

import json
import os
import re
import sys
from bisect import bisect_right
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, BinaryIO

from .canonical_lexicon import (
    CANONICAL_LEXICON_BY_GLYPH,
    CHANG_THREE_WAY_SPLIT,
    DANG_THREE_WAY_SPLIT,
    MULTI_FIBER_OPERATORS,
    UNFOLDING_MODE_SPECS,
    UnfoldingMode,
    detect_bare_homograph_leaks,
    normalize_school_name,
)
from .semantic_compiler.algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    meta_dict,
)
from .semantic_compiler.bridge_cgg import (
    STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U,
    STATUS_UNMAPPED_YET,
    _CGG11_TO_KERNEL8,
    _ROLE_TO_CGG11,
    _build_verb_schema_spec,
    expr_to_cgg_wire,
    operator_to_combinator,
    oracle_verify_verb_transition_op14,
    unfolding_trajectory_to_cgg_spec,
    verify_expr_via_cgg_wasm,
    verify_verb_schema_via_cgg_wasm,
    verify_verb_transition_via_cgg_wasm,
)
from .semantic_compiler.evaluator import define_verb_from_chinese
from .semantic_compiler.interactive import (
    OverlayEntry,
    materialize_overlay_to_wen,
    overlay_to_wire_dict,
    parse_wen_prelude_line,
)
from .semantic_compiler.lexicon import LEXICON
from .semantic_compiler.parser import ParseResult, compile_chinese_sentence, render_natural_zh
from .semantic_compiler.situation import Coupling, Locus, UnfoldingState
from .semantic_compiler.verb_schemas import (
    VerbRegistry,
    VerbSchema,
    default_verb_registry,
    get_verb_schema,
)

SERVER_NAME = "daoli-lsp"
SERVER_VERSION = "0.2.0"

_OP14_THEOREM_TARGETS: tuple[str, ...] = (
    "thm_unfolding_step",
    "thm_uncoupled_invariance",
    "thm_conditional_non_disturbance",
    "thm_open_future_or_capture",
)

# LSP constants
SEVERITY_ERROR = 1
SEVERITY_WARNING = 2
SEVERITY_INFORMATION = 3
SEVERITY_HINT = 4
SYMBOL_KIND_MODULE = 2
SYMBOL_KIND_FUNCTION = 12
SYMBOL_KIND_VARIABLE = 13
TEXT_DOCUMENT_SYNC_FULL = 1

# JSON-RPC 2.0 error codes
PARSE_ERROR = -32700
INVALID_REQUEST = -32600
METHOD_NOT_FOUND = -32601
INVALID_PARAMS = -32602
INTERNAL_ERROR = -32603
SERVER_NOT_INITIALIZED = -32002

SENTENCE_DELIMITERS: frozenset[str] = frozenset("。！？；!?;\n")

_FORMAL_WEN_SUFFIXES: tuple[str, ...] = (".wen", ".daoli", ".dl")
_FORMAL_WEN_KEYWORDS: tuple[str, ...] = (
    "引入序",
    "序",
    "prelude",
    "归纳",
    "inductive",
    "型类",
    "类型类",
    "结构",
    "struct",
    "structure",
    "class",
    "instance",
    "实例",
    "定义",
    "theorem",
    "定理",
    "导入",
    "import",
    "引入",
    "归图",
    "解读",
    "reading",
    "愿景",
    "offer",
    "形式锚",
    "lean_anchor",
    "monitor",
    "module",
    "型",
    "构",
    "类",
    "定",
    "术",
    "函",
    "律",
    "引",
    "界",
    "系",
    "观",
    "验",
    "def",
    "fn",
    "law",
    "sys",
)
_FORMAL_WEN_DECL_RE = re.compile(
    r"^(?:\[[^\]]+\]\s*)*(?:"
    + "|".join(re.escape(k) for k in _FORMAL_WEN_KEYWORDS)
    + r")(?:\s*(?:[:;；{([]|:=|->|=>)|(?:\s+[A-Za-z_\u4e00-\u9fff\u3400-\u4dbf]))"
)
_FORMAL_ELAB_HEADS: frozenset[str] = frozenset({
    "序",
    "引入序",
    "prelude",
    "型",
    "归纳",
    "inductive",
    "构",
    "结构",
    "struct",
    "structure",
    "类",
    "型类",
    "类型类",
    "class",
    "例",
    "实例",
    "instance",
    "定",
    "定义",
    "术",
    "def",
    "fn",
    "定理",
    "theorem",
    "律",
    "引",
    "引入",
    "导入",
    "import",
    "解读",
    "reading",
    "愿",
    "愿景",
    "offer",
})
_NON_ELAB_DIALECT_RE = re.compile(r"(?:^|\s)(?:归图|函|系|monitor|law|sys)\b")
_FORMAL_ELAB_HEAD_RE = re.compile(
    r"^(?:\[[^\]]+\]\s*)*(?:"
    + "|".join(re.escape(h) for h in sorted(_FORMAL_ELAB_HEADS, key=len, reverse=True))
    + r")(?:\s*(?:[:;；{([]|:=)|(?:\s+|$))"
)
_VERIFIED_STATUSES: frozenset[str] = frozenset({
    "KERNEL_VERIFIED",
    "SHAPE_AND_TAINT_CHECKED",
    "FINITE_MODEL_PROPERTY_PROVED",
})

RULE2_MESSAGE_TEMPLATE = (
    "Rule 2 依然未知 ({glyph}): finite checks remain UNDECIDED until mapped "
    "or defined via X者，Y也"
)

_STRATUM_REGISTER: dict[Stratum, str] = {
    Stratum.S1: "`S1` 动力学 (dynamics) — Formal Theory register `理 ⊢`",
    Stratum.S2: "`S2` 有限实证 (finite evidence) — Empirical Contact register `用 ▷`, bounded by `验 ⊭`",
    Stratum.S3: "`S3` 向〔生〕规范 (normative orientation) — `向〔生〕 ∅_dyn`, held beside dynamics by `独 ⊭`",
    Stratum.U: "`U` 跨读引用 (cross-reading quote) — Common Ground `公 ⇄`, not an empirical claim",
}


class LspProtocolError(Exception):
    """Raised when a framed message cannot be read or decoded."""


# ---------------------------------------------------------------------------
# Positions & ranges
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Position:
    """0-indexed LSP position (``character`` in UTF-16 code units)."""

    line: int
    character: int

    def to_lsp(self) -> dict[str, int]:
        return {"line": self.line, "character": self.character}


@dataclass(frozen=True, slots=True)
class Range:
    """Half-open LSP range ``[start, end)``."""

    start: Position
    end: Position

    def to_lsp(self) -> dict[str, Any]:
        return {"start": self.start.to_lsp(), "end": self.end.to_lsp()}


def _utf16_units(ch: str) -> int:
    return 2 if ord(ch) > 0xFFFF else 1


class TextDocument:
    """An open text document with offset <-> (line, UTF-16 character) mapping."""

    def __init__(self, uri: str, text: str, version: int | None = None) -> None:
        self.uri = uri
        self.version = version
        self.text = text
        self._line_starts = self._compute_line_starts(text)

    @staticmethod
    def _compute_line_starts(text: str) -> list[int]:
        starts = [0]
        i = 0
        n = len(text)
        while i < n:
            ch = text[i]
            if ch == "\r":
                if i + 1 < n and text[i + 1] == "\n":
                    i += 1
                starts.append(i + 1)
            elif ch == "\n":
                starts.append(i + 1)
            i += 1
        return starts

    def set_text(self, text: str, version: int | None = None) -> None:
        self.text = text
        self.version = version
        self._line_starts = self._compute_line_starts(text)

    def _line_end(self, line: int) -> int:
        """Offset just past the last content character of ``line`` (before its break)."""
        if line + 1 < len(self._line_starts):
            end = self._line_starts[line + 1]
            while end > self._line_starts[line] and self.text[end - 1] in "\r\n":
                end -= 1
            return end
        return len(self.text)

    def offset_to_position(self, offset: int) -> Position:
        offset = max(0, min(offset, len(self.text)))
        line = bisect_right(self._line_starts, offset) - 1
        line_start = self._line_starts[line]
        col = sum(_utf16_units(ch) for ch in self.text[line_start:offset])
        return Position(line, col)

    def position_to_offset(self, pos: Position) -> int:
        if pos.line < 0:
            return 0
        if pos.line >= len(self._line_starts):
            return len(self.text)
        offset = self._line_starts[pos.line]
        end = self._line_end(pos.line)
        units = 0
        while offset < end and units < pos.character:
            units += _utf16_units(self.text[offset])
            offset += 1
        return offset

    def range_of(self, start: int, end: int) -> Range:
        return Range(self.offset_to_position(start), self.offset_to_position(end))


# ---------------------------------------------------------------------------
# Sentence splitting & document analysis
# ---------------------------------------------------------------------------

def _strip_wen_comments(text: str) -> str:
    """Replace ``--`` / ``//`` line comments and ``/- ... -/`` block comments with spaces."""
    out: list[str] = []
    i = 0
    n = len(text)
    in_str = False
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
        elif (ch == "-" and nxt == "-") or (ch == "/" and nxt == "/"):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _is_formal_wen_unit(unit: str) -> bool:
    """Return True when ``unit`` is formal ``文`` code rather than natural Chinese ``语`` prose."""
    cleaned = _strip_wen_comments(unit).strip()
    if not cleaned:
        return False
    first_line = cleaned.splitlines()[0].strip()
    if _FORMAL_WEN_DECL_RE.match(first_line) or _FORMAL_WEN_DECL_RE.match(cleaned):
        return True
    if ":=" in cleaned or "::=" in cleaned or "->" in cleaned or "=>" in cleaned:
        return True
    if "[理×" in cleaned or (cleaned.startswith("序") and cleaned.rstrip().endswith((";", "；"))):
        return True
    return False


def _looks_like_formal_wen(text: str, uri: str = "") -> bool:
    """Detect whether ``text`` contains formal ``文`` declarations or comment/brace syntax."""
    stripped = _strip_wen_comments(text)
    if stripped != text and ("--" in text or "//" in text or "/-" in text):
        for raw_line in stripped.splitlines():
            line = raw_line.strip()
            if line and _is_formal_wen_unit(line):
                return True
    for raw_line in stripped.splitlines():
        line = raw_line.strip()
        if line and _is_formal_wen_unit(line):
            return True
    if uri.lower().endswith(_FORMAL_WEN_SUFFIXES) and any(
        tok in stripped for tok in (";", "{", "}", ":=", ":", "->")
    ):
        return True
    return False


def _split_formal_wen_spans(text: str) -> list[tuple[int, int]]:
    """Split formal ``文`` documents on top-level ``;``/``；`` or newline boundaries outside comments/braces."""
    spans: list[tuple[int, int]] = []
    n = len(text)
    in_str = False
    block_depth = 0
    brace_depth = 0
    paren_depth = 0
    bracket_depth = 0

    def _push(s: int, e: int) -> None:
        while s < e and text[s].isspace():
            s += 1
        while e > s and text[e - 1].isspace():
            e -= 1
        if s < e:
            cleaned = _strip_wen_comments(text[s:e]).strip()
            if cleaned and any(ch.isalnum() for ch in cleaned):
                spans.append((s, e))

    start = 0
    i = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue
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
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if (ch == "-" and nxt == "-") or (ch == "/" and nxt == "/"):
            nl = text.find("\n", i)
            if nl < 0:
                break
            i = nl + 1
            continue
        if ch == "{":
            brace_depth += 1
        elif ch == "}" and brace_depth > 0:
            brace_depth -= 1
        elif ch == "(":
            paren_depth += 1
        elif ch == ")" and paren_depth > 0:
            paren_depth -= 1
        elif ch == "[":
            bracket_depth += 1
        elif ch == "]" and bracket_depth > 0:
            bracket_depth -= 1
        elif brace_depth == 0 and paren_depth == 0 and bracket_depth == 0:
            if ch in (";", "；", "。", "！", "？"):
                _push(start, i + 1)
                start = i + 1
            elif ch == "\n":
                cur_clean = _strip_wen_comments(text[start:i]).strip()
                if cur_clean and not _is_formal_wen_unit(cur_clean):
                    _push(start, i)
                    start = i + 1
                elif cur_clean and not cur_clean.endswith((":=", ":", ",", "->", "=>")):
                    rest = _strip_wen_comments(text[i + 1:]).lstrip()
                    if rest:
                        next_line = rest.splitlines()[0].strip()
                        if _FORMAL_WEN_DECL_RE.match(next_line):
                            _push(start, i)
                            start = i + 1
        i += 1
    _push(start, n)
    return spans


def split_sentences(text: str) -> list[tuple[int, int]]:
    """Split ``text`` into ``(start, end)`` char spans on Chinese sentence or formal ``文`` boundaries.

    The terminating ``。！？；`` is kept inside its sentence; newlines are not.
    Leading/trailing whitespace is trimmed and punctuation-only pieces dropped.
    Formal ``文`` comments, brace blocks, and declarations are preserved intact.
    """
    if _looks_like_formal_wen(text):
        return _split_formal_wen_spans(text)

    spans: list[tuple[int, int]] = []

    def _push(s: int, e: int) -> None:
        while s < e and text[s].isspace():
            s += 1
        while e > s and text[e - 1].isspace():
            e -= 1
        if s < e and any(ch.isalnum() for ch in text[s:e]):
            spans.append((s, e))

    start = 0
    for i, ch in enumerate(text):
        if ch in SENTENCE_DELIMITERS:
            _push(start, i if ch == "\n" else i + 1)
            start = i + 1
    _push(start, len(text))
    return spans


@dataclass(slots=True)
class LocalDiagnostic:
    """A diagnostic with document char offsets (converted to LSP ranges on publish)."""

    start: int
    end: int
    severity: int
    code: str
    message: str


@dataclass(slots=True)
class SentenceAnalysis:
    """Compilation outcome for one sentence of a document."""

    start: int
    end: int
    text: str
    result: ParseResult | None
    registry: VerbRegistry
    wire: dict[str, Any] | None = None
    defined_schema: VerbSchema | None = None
    definition_name: str | None = None
    is_definition: bool = False
    diagnostics: list[LocalDiagnostic] = field(default_factory=list)
    school: str = "neutral"
    raw_school: str = ""
    op14_summary: dict[str, Any] | None = None
    is_formal_wen: bool = False
    elab_result: dict[str, Any] | None = None


@dataclass(slots=True)
class DocumentAnalysis:
    """All sentence analyses of a document plus its final document-local registry."""

    sentences: list[SentenceAnalysis]
    registry: VerbRegistry
    definition_sites: dict[str, int]
    school: str = "neutral"
    raw_school: str = ""

    def diagnostics(self) -> list[LocalDiagnostic]:
        out: list[LocalDiagnostic] = []
        for sent in self.sentences:
            out.extend(sent.diagnostics)
        return out

    def sentence_at(self, offset: int) -> SentenceAnalysis | None:
        for sent in self.sentences:
            if sent.start <= offset < sent.end:
                return sent
        for sent in self.sentences:
            if offset == sent.end:
                return sent
        return None


def _def_eq_lhs_name(expr: SemExpr | None) -> str | None:
    if expr is None or expr.kind is not OperatorKind.DEF_EQ or len(expr.args) < 2:
        return None
    name = expr.args[0].label.strip()
    if len(name) > 1 and name.endswith("者"):
        name = name[:-1]
    return name or None


def _find_all(haystack: str, needle: str) -> list[int]:
    found: list[int] = []
    if not needle:
        return found
    idx = haystack.find(needle)
    while idx >= 0:
        found.append(idx)
        idx = haystack.find(needle, idx + len(needle))
    return found


def _effective_compiler_school(raw_school: str, normalized_school: str) -> str | None:
    if normalized_school == "neutral":
        return None
    raw_clean = raw_school.strip()
    return raw_clean if raw_clean else normalized_school


def _route_formal_wen_to_elab(source: str) -> dict[str, Any] | None:
    """Route formal ``文`` declarations to ``daoli-elab`` via ``daoli.wasm_dispatch`` when applicable."""
    cleaned = _strip_wen_comments(source).strip()
    if not cleaned:
        return None
    if _NON_ELAB_DIALECT_RE.search(cleaned):
        return None
    has_elab_head = any(
        _FORMAL_ELAB_HEAD_RE.match(line.strip())
        for line in cleaned.splitlines()
        if line.strip()
    )
    if not has_elab_head:
        return None
    try:
        from . import wasm_dispatch

        repo_root = Path(__file__).resolve().parents[1]
        wb = wasm_dispatch._load_bridge_module(repo_root, "wasm_backend")
        res = wb.run_elab(source, op=1, export_lean4=False)
        return res if isinstance(res, dict) else None
    except (FileNotFoundError, ImportError, OSError, RuntimeError, TypeError, ValueError):
        return None


def analyze_document(
    text: str,
    registry: VerbRegistry | None = None,
    *,
    context_school: str | None = None,
    uri: str = "",
) -> DocumentAnalysis:
    """Compile every sentence of ``text`` top-to-bottom; route formal ``文`` code to ``daoli-elab``."""
    reg = registry if registry is not None else default_verb_registry()
    raw_school = (context_school or "").strip()
    norm_school = normalize_school_name(raw_school)
    eff_school = _effective_compiler_school(raw_school, norm_school)
    sentences: list[SentenceAnalysis] = []
    definition_sites: dict[str, int] = {}
    prelude_entries: list[OverlayEntry] = []

    formal_doc = _looks_like_formal_wen(text, uri=uri)
    spans = _split_formal_wen_spans(text) if formal_doc else split_sentences(text)
    formal_chunks: list[tuple[int, int, str]] = []

    for start, end in spans:
        sent_text = text[start:end]
        is_formal_unit = _is_formal_wen_unit(sent_text) or (
            uri.lower().endswith(_FORMAL_WEN_SUFFIXES) and formal_doc and ";" in sent_text
        )
        sent = SentenceAnalysis(
            start=start,
            end=end,
            text=sent_text,
            result=None,
            registry=reg,
            school=norm_school,
            raw_school=raw_school,
            is_formal_wen=is_formal_unit,
        )
        if is_formal_unit:
            formal_chunks.append((start, end, sent_text))
            sentences.append(sent)
            continue
        prelude_entry = parse_wen_prelude_line(sent_text)
        active_overlay = overlay_to_wire_dict(prelude_entries) if prelude_entries else None
        try:
            result = compile_chinese_sentence(
                sent_text,
                context_school=eff_school,
                registry=reg,
                lexicon_overlay=active_overlay,
            )
        except FirewallError as exc:
            sent.diagnostics.append(
                LocalDiagnostic(start, end, SEVERITY_ERROR, str(exc.code), str(exc.detail))
            )
            sentences.append(sent)
            continue
        except Exception as exc:  # noqa: BLE001 - a server must survive any input
            sent.diagnostics.append(
                LocalDiagnostic(
                    start,
                    end,
                    SEVERITY_ERROR,
                    "E-COMPILE-INTERNAL",
                    f"Compiler raised {type(exc).__name__}: {exc}",
                )
            )
            sentences.append(sent)
            continue
        sent.result = result

        # Compilation / Firewall 2 errors -> Error (1); OPEN-LOCUS-MULTI-FIBER / AMBIGUOUS_MULTI_PARSE -> Warning/Info
        emitted_multi_fiber_tokens: set[str] = set()
        for diag in result.diagnostics:
            d_start, d_end = start, end
            span = getattr(diag, "span", (0, 0)) or (0, 0)
            if span != (0, 0) and 0 <= span[0] < span[1] <= len(sent_text):
                d_start, d_end = start + span[0], start + span[1]
            d_code = str(diag.code)
            d_msg = str(diag.message)
            if d_code == "OPEN-LOCUS-MULTI-FIBER":
                for tok, hints in (("当", "当@即 | 当@今 | 当@应"), ("常", "常@恒 | 常@频 | 常@纲")):
                    if tok in sent_text and (tok in d_msg or not any(o in d_msg for o in ("当", "常"))):
                        emitted_multi_fiber_tokens.add(tok)
                        if span == (0, 0):
                            pos = sent_text.find(tok)
                            if pos >= 0:
                                d_start, d_end = start + pos, start + pos + len(tok)
                        if hints not in d_msg:
                            d_msg = f"{d_msg} (disambiguate: {hints})"
                sev = SEVERITY_WARNING
            elif d_code in ("RULE2-UNMAPPED-YET", "OPEN_LOCUS", "AMBIGUOUS_MULTI_PARSE"):
                sev = SEVERITY_INFORMATION
            else:
                sev = SEVERITY_ERROR
            sent.diagnostics.append(
                LocalDiagnostic(d_start, d_end, sev, d_code, d_msg)
            )

        bare_mf_leaks = detect_bare_homograph_leaks(sent_text)
        for lk in bare_mf_leaks:
            tok = str(lk.get("token") or "")
            if not tok or tok in emitted_multi_fiber_tokens:
                continue
            emitted_multi_fiber_tokens.add(tok)
            splits = " | ".join(str(s) for s in lk.get("allowed_splits", ()))
            hits = _find_all(sent_text, tok) or [0]
            for hit in hits:
                t_len = len(tok) if sent_text[hit:hit + len(tok)] == tok else len(sent_text)
                sent.diagnostics.append(
                    LocalDiagnostic(
                        start + hit,
                        start + hit + t_len,
                        SEVERITY_WARNING,
                        "OPEN-LOCUS-MULTI-FIBER",
                        f"OPEN-LOCUS-MULTI-FIBER ({tok}): multi-fiber ambiguity (缺) — disambiguate via {splits}",
                    )
                )

        if result.ok and result.expr is not None:
            try:
                sent.wire = expr_to_cgg_wire(result.expr)
            except (FirewallError, TypeError, KeyError, ValueError) as exc:
                sent.diagnostics.append(
                    LocalDiagnostic(start, end, SEVERITY_ERROR, "E-CGG-WIRE", str(exc))
                )
            if sent.wire is not None and not sent.wire.get("ok", True):
                for err in sent.wire.get("errors", ()):
                    sent.diagnostics.append(
                        LocalDiagnostic(
                            start,
                            end,
                            SEVERITY_ERROR,
                            str(err.get("python_code") or err.get("code") or "E-FW2-VIOLATION"),
                            f"{err.get('code', '')}: {err.get('message', '')}".strip(": "),
                        )
                    )

            if prelude_entry is not None:
                sent.is_definition = True
                sent.definition_name = prelude_entry.glyph
                definition_sites[prelude_entry.glyph] = start
                prelude_entries.append(prelude_entry)
            else:
                # `X者，Y也` definition: extend the document-local registry
                lhs_name = _def_eq_lhs_name(result.expr)
                if lhs_name is not None:
                    sent.is_definition = True
                    sent.definition_name = lhs_name
                    try:
                        schema, new_reg = define_verb_from_chinese(sent_text, registry=reg)
                    except FirewallError as exc:
                        sent.diagnostics.append(
                            LocalDiagnostic(start, end, SEVERITY_ERROR, str(exc.code), str(exc.detail))
                        )
                    except (ValueError, TypeError, KeyError) as exc:
                        sent.diagnostics.append(
                            LocalDiagnostic(start, end, SEVERITY_HINT, "I-DEF-NOT-VERB", str(exc))
                        )
                    else:
                        if schema.effects or schema.preconditions:
                            sent.defined_schema = schema
                            sent.definition_name = schema.name
                            reg = new_reg
                            sent.registry = reg
                            definition_sites[schema.name] = start
        elif prelude_entry is not None:
            sent.is_definition = True
            sent.definition_name = prelude_entry.glyph
            definition_sites[prelude_entry.glyph] = start
            prelude_entries.append(prelude_entry)

        # Rule 2: still unknown, never deadwood
        for glyph in result.unmapped_glyphs:
            if sent.defined_schema is not None and glyph == sent.defined_schema.name:
                continue
            if glyph in emitted_multi_fiber_tokens:
                continue
            hits = _find_all(sent_text, glyph) or [0]
            for hit in hits:
                g_len = len(glyph) if sent_text[hit:hit + len(glyph)] == glyph else len(sent_text)
                sent.diagnostics.append(
                    LocalDiagnostic(
                        start + hit,
                        start + hit + g_len,
                        SEVERITY_INFORMATION,
                        "RULE2-UNMAPPED-YET",
                        RULE2_MESSAGE_TEMPLATE.format(glyph=glyph),
                    )
                )

        # Guard 2: honest multi-parse ambiguity diagnostic (zero silent collapse)
        if result.status == "AMBIGUOUS_MULTI_PARSE" and result.ambiguities:
            alt_hashes = ", ".join(
                f"#{a.get('rank', idx + 1)} [{a.get('ast_hash', '')}]"
                for idx, a in enumerate(result.ambiguities)
            )
            sent.diagnostics.append(
                LocalDiagnostic(
                    start,
                    end,
                    SEVERITY_INFORMATION,
                    "AMBIGUOUS_MULTI_PARSE",
                    f"Ambiguous multi-parse ({result.parse_count} parses preserved; pin via ast_hash): {alt_hashes}",
                )
            )
        sentences.append(sent)

    if formal_chunks:
        formal_source = "\n".join(chunk for _, _, chunk in formal_chunks)
        elab_res = _route_formal_wen_to_elab(formal_source)
        if elab_res is not None:
            for sent in sentences:
                if sent.is_formal_wen:
                    sent.elab_result = elab_res
            if not elab_res.get("ok"):
                err_obj = elab_res.get("error") if isinstance(elab_res.get("error"), dict) else {}
                err_code = str(
                    elab_res.get("code")
                    or err_obj.get("code")
                    or elab_res.get("verdict")
                    or "E-ELAB-ERROR"
                )
                err_msg = str(
                    elab_res.get("message")
                    or err_obj.get("message")
                    or elab_res.get("detail")
                    or err_code
                )
                first_formal = next((s for s in sentences if s.is_formal_wen), None)
                if first_formal is not None:
                    first_formal.diagnostics.append(
                        LocalDiagnostic(
                            first_formal.start,
                            first_formal.end,
                            SEVERITY_ERROR,
                            err_code,
                            err_msg,
                        )
                    )

    return DocumentAnalysis(
        sentences=sentences,
        registry=reg,
        definition_sites=definition_sites,
        school=norm_school,
        raw_school=raw_school,
    )


# ---------------------------------------------------------------------------
# Hover rendering
# ---------------------------------------------------------------------------

def _walk(expr: SemExpr) -> list[SemExpr]:
    out: list[SemExpr] = []
    seen: set[int] = set()
    stack = [expr]
    while stack:
        node = stack.pop()
        if id(node) in seen:
            continue
        seen.add(id(node))
        out.append(node)
        children = list(node.args) + [rv for _, rv in node.roles]
        stack.extend(reversed(children))
    return out


def _node_at_glyph(root: SemExpr, glyph: str) -> SemExpr:
    """Smallest AST node whose label contains ``glyph`` (root when none does)."""
    best: SemExpr | None = None
    best_key: tuple[int, int] | None = None
    for node in _walk(root):
        if glyph and glyph in node.label:
            key = (len(node.label), 1 if node.kind is OperatorKind.CARRIER else 0)
            if best_key is None or key < best_key:
                best, best_key = node, key
    return best if best is not None else root


def _verb_name_of(node: SemExpr) -> str:
    name = str(meta_dict(node).get("verb") or node.label)
    if name.startswith("causative:"):
        name = name.split(":", 1)[1]
    if name.startswith("putative:"):
        name = name.split(":", 1)[1]
    return name


def _gloss_of(label: str) -> str | None:
    entry = LEXICON.get(label)
    if entry is None or not entry.senses:
        return None
    gloss = entry.senses[0].get("gloss")
    return str(gloss) if gloss else None


def _fmt_tuple(items: tuple[Any, ...] | list[Any]) -> str:
    return "`()`" if not items else ", ".join(f"`{item}`" for item in items)


def _format_school_label(school: str, raw_school: str) -> str:
    raw_clean = raw_school.strip()
    if raw_clean and raw_clean.lower() != school:
        return f"`{school}` (requested `{raw_clean}`)"
    return f"`{school}`"


def _resolve_unfolding_mode_info(schema: VerbSchema | None, glyph: str) -> tuple[str, str]:
    mode_val = schema.unfolding_mode if schema is not None and schema.unfolding_mode else ""
    if not mode_val:
        entry = CANONICAL_LEXICON_BY_GLYPH.get(glyph)
        if entry is not None and entry.unfolding_mode is not None:
            mode_val = entry.unfolding_mode.value
    if not mode_val:
        return "", ""
    try:
        enum_mode = UnfoldingMode(mode_val)
        spec = UNFOLDING_MODE_SPECS.get(enum_mode)
        if spec is not None:
            return enum_mode.value, f"{spec.zh_label}: {spec.unfolding_semantics}"
    except ValueError:
        pass
    return mode_val, ""


def _disambiguation_notes(
    sent: SentenceAnalysis,
    node: SemExpr | None,
) -> list[str]:
    notes: list[str] = []
    text = sent.text
    node_label = node.label if node is not None else ""
    diag_codes = {d.code for d in sent.diagnostics}
    if "当" in text or "当" in node_label or "OPEN-LOCUS-MULTI-FIBER" in diag_codes:
        splits = ", ".join(
            f"`当@{info['glyph']}` ({tag}, `{info['stratum']}`)"
            for tag, info in DANG_THREE_WAY_SPLIT.items()
        )
        notes.append(f"`当` 3-way FW2 split: {splits}")
    if "常" in text or "常" in node_label:
        splits = ", ".join(
            f"`常@{info['glyph']}` ({tag}, `{info['stratum']}`, `{info['time_atom']}`)"
            for tag, info in CHANG_THREE_WAY_SPLIT.items()
        )
        notes.append(f"`常` 3-way FW1/FW2 split: {splits}")
    for mf_glyph in ("欲", "敢", "应", "宜", "勿", "莫"):
        if mf_glyph in text or mf_glyph in node_label:
            mf_info = MULTI_FIBER_OPERATORS.get(mf_glyph)
            if mf_info is not None:
                layers_str = " / ".join(str(l) for l in mf_info.get("layers", ()))
                notes.append(f"`{mf_glyph}` multi-fiber coordinates ({layers_str}; S3 lean_anchors=())")
    if node is not None:
        md = meta_dict(node)
        sense_tag = md.get("sense_tag")
        node_school = md.get("school")
        if sense_tag or node_school:
            notes.append(f"Resolved sense: `{sense_tag or node_label}` (school `{node_school or sent.school}`)")
    if sent.result is not None and sent.result.ambiguities:
        for amb in sent.result.ambiguities:
            cands = ", ".join(f"`{c}`" for c in amb.get("candidates", ()))
            notes.append(
                f"Ambiguity `{amb.get('glyph')}` defaulted to `{amb.get('selected')}` "
                f"(candidates: {cands}; disambiguate with `@tag` or `daoli.school`)"
            )
    return notes


def render_hover_markdown(
    analysis: DocumentAnalysis,
    sent: SentenceAnalysis,
    node: SemExpr | None,
    doc: TextDocument | None = None,
) -> str:
    """Render the Markdown hover for ``node`` inside ``sent``."""
    school_label = _format_school_label(analysis.school, analysis.raw_school)
    lines: list[str] = [f"**见道 · 道理** — `{sent.text}`", ""]
    result = sent.result
    if sent.is_formal_wen:
        lines.append(f"- Active school: {school_label}")
        lines.append("- Kind: formal `文` declaration (routed to `daoli-elab` / `wasm_dispatch`, never `语` prose)")
        if sent.elab_result is not None:
            ok = bool(sent.elab_result.get("ok"))
            verdict = sent.elab_result.get("verdict") or sent.elab_result.get("code") or ("OK" if ok else "ERROR")
            lines.append(f"- `daoli-elab` verdict: `{verdict}` (`ok={ok}`)")
        for d in sent.diagnostics:
            lines.append(f"- `{d.code}`: {d.message}")
        return "\n".join(lines)
    if result is None or result.expr is None or node is None:
        lines.append(f"- Active school: {school_label}")
        for note in _disambiguation_notes(sent, node):
            lines.append(f"- Disambiguation: {note}")
        lines.append("**Compilation:** no expression")
        for d in sent.diagnostics:
            lines.append(f"- `{d.code}`: {d.message}")
        return "\n".join(lines)

    stratum = node.taint.stratum
    no_anchor = stratum in (Stratum.S3, Stratum.U) or node.kind is OperatorKind.FW2_OFFER
    anchors = () if no_anchor else tuple(node.lean_anchors)

    # 1. Register, stratum, school, Firewall 2 taint, lean anchors
    lines.append("**1 · Register & stratum**")
    lines.append(f"- Active school: {school_label}")
    lines.append(f"- Node stratum: {_STRATUM_REGISTER.get(stratum, stratum.value)}")
    root_stratum = result.expr.taint.stratum
    lines.append(f"- Sentence stratum: {_STRATUM_REGISTER.get(root_stratum, root_stratum.value)}")
    lines.append(
        f"- Firewall 2 taint: stratum `{stratum.value}`, offers {_fmt_tuple(sorted(node.taint.offers))}, "
        f"eff_vars {_fmt_tuple(sorted(node.taint.eff_vars))}"
    )
    lines.append(f"- `lean_anchors`: {_fmt_tuple(anchors)}")
    if sent.wire is not None:
        lines.append(
            f"- CGG wire: ok `{sent.wire.get('ok')}`, kernel_admissible `{sent.wire.get('kernel_admissible')}`, "
            f"fw2_meta_denial `{sent.wire.get('fw2_meta_denial')}`"
        )
        lines.append(f"- Certification: `{sent.wire.get('overall_certification', '')}`")
    lines.append("")

    # 2. OperatorKind, ConstId, role projection
    lines.append("**2 · Operator & combinator**")
    try:
        spec = operator_to_combinator(node.kind, meta=node.meta)
        lines.append(
            f"- `OperatorKind.{node.kind.name}` on `{node.label}` → ConstId `{spec.const_id}` "
            f"`{spec.symbol}` (`{spec.kernel_decl}`, generator `{spec.group}`)"
        )
    except KeyError:
        lines.append(f"- `OperatorKind.{node.kind.name}` on `{node.label}` (no combinator mapping)")
    node_wire: dict[str, Any] | None
    try:
        node_wire = expr_to_cgg_wire(node)
    except (FirewallError, TypeError, KeyError, ValueError):
        node_wire = None
    if node_wire is not None:
        roles = node_wire.get("ast", {}).get("roles", {})
        if roles:
            lines.append("- Role projection (SemExpr / zh-23 slot → cgg-11 → kernel-8):")
            for role_name, role_info in roles.items():
                role_label = role_info.get("expr", {}).get("label", "")
                lines.append(
                    f"  - `{role_name}` → `{role_info.get('cgg11_role')}` → "
                    f"`{role_info.get('kernel8_role')}` (`{role_label}`)"
                )
        else:
            lines.append("- Role projection: no roles on this node")
    lines.append("")

    # 3. Verb schema & Op 13 unfolding summary (document-local definitions included)
    lines.append("**3 · Verb schema**")
    verb_name = _verb_name_of(node)
    schema = get_verb_schema(verb_name, registry=sent.registry)
    if schema is None and sent.defined_schema is not None and node is result.expr:
        schema = sent.defined_schema
    if schema is None:
        lines.append(f"- No `VerbSchema` registered for `{verb_name}` at this point of the document")
        lex_mode, lex_mode_desc = _resolve_unfolding_mode_info(None, node.label)
        if lex_mode:
            lines.append(
                f"- Lexical `UnfoldingMode`: `{lex_mode}`"
                + (f" ({lex_mode_desc})" if lex_mode_desc else "")
            )
    else:
        where = schema.source
        site = analysis.definition_sites.get(schema.name)
        if schema.source == "definition" and site is not None and doc is not None:
            where = f"definition `X者，Y也` at line {doc.offset_to_position(site).line + 1}"
        lines.append(f"- `{schema.name}` ({where}); roles {_fmt_tuple(schema.roles)}")
        if schema.summary_zh:
            lines.append(f"- Summary: {schema.summary_zh}")
        lines.append("- Preconditions:" if schema.preconditions else "- Preconditions: none")
        for pre in schema.preconditions:
            lines.append(f"  - `{pre!r}`")
        lines.append("- Effects:" if schema.effects else "- Effects: none")
        for op in schema.effects:
            lines.append(f"  - `{op!r}`")
        lines.append(f"- Schema `lean_anchors`: {_fmt_tuple(schema.lean_anchors)}")

        mode_val, mode_desc = _resolve_unfolding_mode_info(schema, schema.name)
        if mode_val:
            lines.append(
                f"- Op 13 `UnfoldingMode`: `{mode_val}`"
                + (f" ({mode_desc})" if mode_desc else "")
            )
        else:
            lines.append("- Op 13 `UnfoldingMode`: `unclassified`")
        if getattr(schema, "disturbance_keys", ()):
            lines.append(f"- Disturbance keys: {_fmt_tuple(schema.disturbance_keys)}")
        op13_spec = _build_verb_schema_spec(schema, root_stratum)
        lines.append(
            f"- Op 13 unfolding summary: `{op13_spec.get('operator_kind')}` → "
            f"ConstId `{op13_spec.get('const_id')}` `{op13_spec.get('combinator_symbol')}`, "
            f"preconditions={len(schema.preconditions)}, effects={len(schema.effects)}, "
            f"stratum=`{root_stratum.value}`"
        )
        retraction = op13_spec.get("role_retraction", ())
        if retraction:
            parts = ", ".join(
                f"`{r['role']}`→`{r['cgg11_role']}`→`{r['kernel8_role']}`"
                for r in retraction
            )
            lines.append(f"- Op 13 role contraction: {parts}")
        elif schema.roles:
            parts = ", ".join(
                f"`{r}`→`{_ROLE_TO_CGG11.get(r, 'body')}`→`{_CGG11_TO_KERNEL8[_ROLE_TO_CGG11.get(r, 'body')]}`"
                for r in schema.roles
            )
            lines.append(f"- Op 13 role contraction: {parts}")
    lines.append("")

    # 4. Rule 2 status, disambiguation & gloss
    lines.append("**4 · Rule 2 & gloss**")
    if node.kind is OperatorKind.UNMAPPED_YET:
        lines.append(
            f"- `{node.label}` is 依然未知 (still unknown, not deadwood): finite checks stay "
            "UNDECIDED until it is mapped or defined via `X者，Y也`"
        )
    unmapped = tuple(
        g for g in result.unmapped_glyphs
        if not (sent.defined_schema is not None and g == sent.defined_schema.name)
    )
    lines.append(f"- Sentence `unmapped_glyphs` (依然未知): {_fmt_tuple(unmapped)}")
    for note in _disambiguation_notes(sent, node):
        lines.append(f"- Disambiguation: {note}")
    gloss = _gloss_of(node.label)
    if gloss:
        lines.append(f"- Gloss: {gloss}")
    try:
        lines.append(f"- Node reading (zh): {render_natural_zh(node)}")
    except Exception:  # noqa: BLE001 - rendering is best-effort for display only
        pass
    lines.append(f"- Sentence reading (zh): {result.natural_zh}")
    lines.append(f"- Clause structure: `{result.clause_structure}`")
    lines.append("")

    # 5. Op 14 unfolding theorem summary (live WASM result when cached, else Python oracle preview)
    lines.append("**5 · Op 14 unfolding theorems**")
    if sent.op14_summary is not None:
        lines.append(
            f"- Op 14 status: `{sent.op14_summary.get('status', 'UNKNOWN')}` "
            f"(sha256 `{sent.op14_summary.get('sha256')}`, "
            f"dcert_len `{sent.op14_summary.get('dcert_len')}`)"
        )
        if sent.op14_summary.get("open_future_branch") is not None:
            lines.append(
                f"- Op 14 branches: `open_future_branch={sent.op14_summary.get('open_future_branch')}`, "
                f"`disturbance_branch={sent.op14_summary.get('disturbance_branch')}`"
            )
        for thm_name in _OP14_THEOREM_TARGETS:
            thm_val = sent.op14_summary.get(thm_name)
            if thm_val is not None:
                lines.append(f"  - `{thm_name}`: `{thm_val}`")
    else:
        preview_oracle: dict[str, Any] | None = None
        if schema is not None or node.kind in (
            OperatorKind.VERB_ACTION,
            OperatorKind.OBSERVE,
            OperatorKind.DO_INTERVENE,
            OperatorKind.FIXPOINT,
            OperatorKind.PERSPECTIVE,
        ):
            preview_loci = (("agent", Locus("agent")), ("target", Locus("target")))
            preview_couplings = (
                (Coupling("agent", "target", (("observed", True),), ()),)
                if node.kind in (OperatorKind.OBSERVE, OperatorKind.PERSPECTIVE)
                else ()
            )
            preview_state = UnfoldingState(
                state_id="hover_q0",
                loci=preview_loci,
                couplings=preview_couplings,
            )
            preview_unmapped = [
                g
                for g in result.unmapped_glyphs
                if not (sent.defined_schema is not None and g == sent.defined_schema.name)
            ]
            try:
                preview_spec = unfolding_trajectory_to_cgg_spec(
                    preview_state,
                    verb_schema=schema,
                    stratum=root_stratum,
                    unmapped_slots=preview_unmapped,
                )
                preview_oracle = oracle_verify_verb_transition_op14(preview_spec)
            except (FirewallError, TypeError, ValueError):
                preview_oracle = None
        if preview_oracle is not None:
            lines.append(
                f"- Op 14 oracle preview: `{preview_oracle.get('status')}` "
                f"(open_future=`{preview_oracle.get('open_future_branch')}`, "
                f"disturbance=`{preview_oracle.get('disturbance_branch')}`)"
            )
            for thm in preview_oracle.get("theorems") or ():
                lines.append(
                    f"  - `{thm.get('name')}`: `{thm.get('branch')}` "
                    f"(anchor `{thm.get('becoming_anchor')}`)"
                )
        else:
            targets = ", ".join(f"`{t}`" for t in _OP14_THEOREM_TARGETS)
            lines.append(f"- Op 14 slot: awaiting live `Op 14` verification (targets: {targets})")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Framing
# ---------------------------------------------------------------------------

def read_lsp_message(stream: BinaryIO) -> dict[str, Any] | None:
    """Read one ``Content-Length``-framed JSON message; ``None`` at end of stream."""
    content_length: int | None = None
    saw_header = False
    while True:
        line = stream.readline()
        if not line:
            if saw_header:
                raise LspProtocolError("Unexpected end of stream inside headers")
            return None
        if line in (b"\r\n", b"\n"):
            if not saw_header:
                continue
            break
        saw_header = True
        name, sep, value = line.decode("ascii", errors="replace").partition(":")
        if not sep:
            raise LspProtocolError(f"Malformed header line: {line!r}")
        if name.strip().lower() == "content-length":
            try:
                content_length = int(value.strip())
            except ValueError as exc:
                raise LspProtocolError(f"Bad Content-Length: {value.strip()!r}") from exc
    if content_length is None or content_length < 0:
        raise LspProtocolError("Missing Content-Length header")
    body = b""
    while len(body) < content_length:
        chunk = stream.read(content_length - len(body))
        if not chunk:
            raise LspProtocolError("Unexpected end of stream inside body")
        body += chunk
    try:
        payload = json.loads(body.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise LspProtocolError(f"Invalid JSON body: {exc}") from exc
    if not isinstance(payload, dict):
        raise LspProtocolError("JSON-RPC message must be an object")
    return payload


def write_lsp_message(stream: BinaryIO, payload: dict[str, Any]) -> None:
    """Write ``payload`` as a ``Content-Length``-framed UTF-8 JSON message."""
    body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    stream.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    stream.flush()


# ---------------------------------------------------------------------------
# Server
# ---------------------------------------------------------------------------

def _json_safe_value(value: Any) -> Any:
    if isinstance(value, Fraction):
        return int(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    if isinstance(value, dict):
        return {str(k): _json_safe_value(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_safe_value(v) for v in value]
    return value


class DaoliLspServer:
    """Minimal LSP server: lifecycle, full text sync, diagnostics, hover, symbols, verifyKernel."""

    def __init__(self, instream: BinaryIO, outstream: BinaryIO) -> None:
        self.instream = instream
        self.outstream = outstream
        self.documents: dict[str, TextDocument] = {}
        self.analyses: dict[str, DocumentAnalysis] = {}
        self.initialized = False
        self.shutdown_requested = False
        self.exited = False
        env_school = os.environ.get("DAOLI_SCHOOL", "")
        self.raw_school: str = env_school.strip()
        self.school: str = normalize_school_name(self.raw_school)

    def _set_school(self, raw_school: str | None) -> None:
        self.raw_school = (raw_school or "").strip()
        self.school = normalize_school_name(self.raw_school)

    def _effective_context_school(self) -> str | None:
        return _effective_compiler_school(self.raw_school, self.school)

    # -- transport helpers -------------------------------------------------
    def _send(self, payload: dict[str, Any]) -> None:
        write_lsp_message(self.outstream, payload)

    def _respond(self, msg_id: Any, result: Any) -> None:
        self._send({"jsonrpc": "2.0", "id": msg_id, "result": result})

    def _error(self, msg_id: Any, code: int, message: str) -> None:
        self._send({"jsonrpc": "2.0", "id": msg_id, "error": {"code": code, "message": message}})

    def _notify(self, method: str, params: dict[str, Any]) -> None:
        self._send({"jsonrpc": "2.0", "method": method, "params": params})

    # -- analysis ----------------------------------------------------------
    def _reanalyze_and_publish(self, uri: str) -> None:
        doc = self.documents.get(uri)
        if doc is None:
            return
        analysis = analyze_document(
            doc.text,
            context_school=self._effective_context_school(),
            uri=uri,
        )
        self.analyses[uri] = analysis
        diags = [
            {
                "range": doc.range_of(d.start, d.end).to_lsp(),
                "severity": d.severity,
                "code": d.code,
                "source": "daoli",
                "message": d.message,
            }
            for d in analysis.diagnostics()
        ]
        params: dict[str, Any] = {"uri": uri, "diagnostics": diags}
        if doc.version is not None:
            params["version"] = doc.version
        self._notify("textDocument/publishDiagnostics", params)

    # -- handlers ----------------------------------------------------------
    def _initialize(self, params: dict[str, Any]) -> dict[str, Any]:
        init_opts = params.get("initializationOptions")
        opt_school = init_opts.get("school") if isinstance(init_opts, dict) else None
        if isinstance(opt_school, str) and opt_school.strip():
            self._set_school(opt_school)
        else:
            self._set_school(os.environ.get("DAOLI_SCHOOL", ""))
        self.initialized = True
        return {
            "capabilities": {
                "positionEncoding": "utf-16",
                "textDocumentSync": TEXT_DOCUMENT_SYNC_FULL,
                "hoverProvider": True,
                "documentSymbolProvider": True,
                "codeActionProvider": True,
            },
            "serverInfo": {"name": SERVER_NAME, "version": SERVER_VERSION},
        }

    def _did_change_configuration(self, params: dict[str, Any]) -> None:
        settings = params.get("settings")
        if not isinstance(settings, dict):
            return
        found = False
        new_school: str | None = None
        daoli_cfg = settings.get("daoli")
        if isinstance(daoli_cfg, dict) and "school" in daoli_cfg:
            raw_val = daoli_cfg.get("school")
            new_school = "" if raw_val is None else str(raw_val)
            found = True
        elif "school" in settings:
            raw_val = settings.get("school")
            new_school = "" if raw_val is None else str(raw_val)
            found = True
        if not found:
            return
        self._set_school(new_school)
        for uri in list(self.documents):
            self._reanalyze_and_publish(uri)

    def _did_open(self, params: dict[str, Any]) -> None:
        td = params.get("textDocument") or {}
        uri = str(td.get("uri", ""))
        if not uri:
            return
        self.documents[uri] = TextDocument(uri, str(td.get("text", "")), td.get("version"))
        self._reanalyze_and_publish(uri)

    def _did_change(self, params: dict[str, Any]) -> None:
        td = params.get("textDocument") or {}
        uri = str(td.get("uri", ""))
        doc = self.documents.get(uri)
        if doc is None:
            return
        text = doc.text
        for change in params.get("contentChanges") or ():
            if not isinstance(change, dict):
                continue
            rng = change.get("range")
            new_text = str(change.get("text", ""))
            if rng is None:
                text = new_text
            else:
                tmp = TextDocument(uri, text)
                s = tmp.position_to_offset(Position(int(rng["start"]["line"]), int(rng["start"]["character"])))
                e = tmp.position_to_offset(Position(int(rng["end"]["line"]), int(rng["end"]["character"])))
                text = text[:s] + new_text + text[e:]
        doc.set_text(text, td.get("version"))
        self._reanalyze_and_publish(uri)

    def _did_close(self, params: dict[str, Any]) -> None:
        uri = str((params.get("textDocument") or {}).get("uri", ""))
        self.documents.pop(uri, None)
        self.analyses.pop(uri, None)
        if uri:
            self._notify("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": []})

    def _hover(self, params: dict[str, Any]) -> dict[str, Any] | None:
        uri = str((params.get("textDocument") or {}).get("uri", ""))
        doc = self.documents.get(uri)
        analysis = self.analyses.get(uri)
        pos_raw = params.get("position") or {}
        if doc is None or analysis is None:
            return None
        offset = doc.position_to_offset(
            Position(int(pos_raw.get("line", 0)), int(pos_raw.get("character", 0)))
        )
        sent = analysis.sentence_at(offset)
        if sent is None:
            return None
        char_off = offset if offset < sent.end else sent.end - 1
        glyph = doc.text[char_off] if 0 <= char_off < len(doc.text) else ""
        node: SemExpr | None = None
        hover_start, hover_end = sent.start, sent.end
        if sent.result is not None and sent.result.expr is not None:
            if glyph and glyph.isalnum():
                node = _node_at_glyph(sent.result.expr, glyph)
                hover_start, hover_end = char_off, char_off + 1
            else:
                node = sent.result.expr
        md = render_hover_markdown(analysis, sent, node, doc)
        return {
            "contents": {"kind": "markdown", "value": md},
            "range": doc.range_of(hover_start, hover_end).to_lsp(),
        }

    def _document_symbol(self, params: dict[str, Any]) -> list[dict[str, Any]]:
        uri = str((params.get("textDocument") or {}).get("uri", ""))
        doc = self.documents.get(uri)
        analysis = self.analyses.get(uri)
        if doc is None or analysis is None:
            return []
        symbols: list[dict[str, Any]] = []
        for sent in analysis.sentences:
            full = doc.range_of(sent.start, sent.end).to_lsp()
            if sent.is_formal_wen:
                first_line = sent.text.splitlines()[0].strip()
                symbols.append(
                    {
                        "name": first_line[:80],
                        "detail": "formal 文 declaration (daoli-elab)",
                        "kind": SYMBOL_KIND_MODULE,
                        "range": full,
                        "selectionRange": full,
                    }
                )
                continue
            result = sent.result
            structure = result.clause_structure if result is not None else "COMPILE_ERROR"
            if sent.defined_schema is not None:
                name = sent.defined_schema.name
                hit = sent.text.find(name)
                sel = (
                    doc.range_of(sent.start + hit, sent.start + hit + len(name)).to_lsp()
                    if hit >= 0
                    else full
                )
                symbols.append(
                    {
                        "name": name,
                        "detail": (
                            f"X者，Y也 → VerbSchema roles={list(sent.defined_schema.roles)} "
                            f"effects={len(sent.defined_schema.effects)} "
                            f"preconditions={len(sent.defined_schema.preconditions)}"
                        ),
                        "kind": SYMBOL_KIND_FUNCTION,
                        "range": full,
                        "selectionRange": sel,
                    }
                )
                continue
            stratum = (
                result.expr.taint.stratum.value
                if result is not None and result.expr is not None
                else "?"
            )
            detail = f"{'DEF_EQ ' if sent.is_definition else ''}[{stratum}] {structure}"
            symbols.append(
                {
                    "name": sent.text,
                    "detail": detail,
                    "kind": SYMBOL_KIND_VARIABLE,
                    "range": full,
                    "selectionRange": full,
                }
            )
        return symbols

    def _code_action(self, params: dict[str, Any]) -> list[dict[str, Any]]:
        uri = str((params.get("textDocument") or {}).get("uri", ""))
        doc = self.documents.get(uri)
        analysis = self.analyses.get(uri)
        if doc is None or analysis is None:
            return []

        rng_raw = params.get("range")
        if isinstance(rng_raw, dict) and isinstance(rng_raw.get("start"), dict) and isinstance(rng_raw.get("end"), dict):
            req_start = doc.position_to_offset(
                Position(int(rng_raw["start"].get("line", 0)), int(rng_raw["start"].get("character", 0)))
            )
            req_end = doc.position_to_offset(
                Position(int(rng_raw["end"].get("line", 0)), int(rng_raw["end"].get("character", 0)))
            )
        else:
            req_start, req_end = 0, len(doc.text)
        if req_end < req_start:
            req_start, req_end = req_end, req_start

        context = params.get("context")
        ctx_diags = context.get("diagnostics") if isinstance(context, dict) else None
        ctx_diag_list = [d for d in (ctx_diags or ()) if isinstance(d, dict)]
        only_kinds = context.get("only") if isinstance(context, dict) else None
        if isinstance(only_kinds, list) and only_kinds:
            wants_quickfix = any(
                isinstance(k, str) and (k == "quickfix" or k.startswith("quickfix."))
                for k in only_kinds
            )
            if not wants_quickfix:
                return []

        def _overlaps(a0: int, a1: int, b0: int, b1: int) -> bool:
            return a0 <= b1 and b0 <= a1

        def _to_lsp_diag(d: LocalDiagnostic) -> dict[str, Any]:
            return {
                "range": doc.range_of(d.start, d.end).to_lsp(),
                "severity": d.severity,
                "code": d.code,
                "source": "daoli",
                "message": d.message,
            }

        open_codes = frozenset({
            "RULE2-UNMAPPED-YET",
            "OPEN_LOCUS",
            "OPEN-LOCUS-MULTI-FIBER",
            "UNDECIDED_UNMAPPED_YET",
        })
        actions: list[dict[str, Any]] = []
        seen_open_glyphs: set[str] = set()
        seen_ambig_sents: set[tuple[int, int]] = set()

        overlapping_sents = [
            s for s in analysis.sentences if _overlaps(s.start, s.end, req_start, req_end)
        ]

        for sent in overlapping_sents:
            result = sent.result
            if result is None:
                continue

            # 1. Quick-fix actions for OPEN_LOCUS / RULE2-UNMAPPED-YET diagnostics
            candidate_glyphs: list[tuple[str, list[dict[str, Any]]]] = []
            for d in sent.diagnostics:
                if d.code not in open_codes:
                    continue
                if not _overlaps(d.start, d.end, req_start, req_end):
                    continue
                span_text = doc.text[d.start:d.end]
                matched_g: str | None = None
                for g in result.unmapped_glyphs:
                    if g == span_text or f"({g})" in d.message:
                        matched_g = g
                        break
                if matched_g is None and span_text:
                    matched_g = span_text
                if matched_g:
                    candidate_glyphs.append((matched_g, [_to_lsp_diag(d)]))

            for cd in ctx_diag_list:
                code_str = str(cd.get("code") or "")
                if code_str not in open_codes:
                    continue
                msg_str = str(cd.get("message") or "")
                cd_rng = cd.get("range")
                cd_text = ""
                if isinstance(cd_rng, dict) and isinstance(cd_rng.get("start"), dict) and isinstance(cd_rng.get("end"), dict):
                    cs = doc.position_to_offset(
                        Position(int(cd_rng["start"].get("line", 0)), int(cd_rng["start"].get("character", 0)))
                    )
                    ce = doc.position_to_offset(
                        Position(int(cd_rng["end"].get("line", 0)), int(cd_rng["end"].get("character", 0)))
                    )
                    if not _overlaps(cs, ce, sent.start, sent.end):
                        continue
                    cd_text = doc.text[cs:ce]
                matched_g = None
                for g in result.unmapped_glyphs:
                    if g == cd_text or f"({g})" in msg_str or g in msg_str:
                        matched_g = g
                        break
                if matched_g is None and cd_text:
                    matched_g = cd_text
                if matched_g:
                    candidate_glyphs.append((matched_g, [cd]))

            if not candidate_glyphs and result.has_open_locus and not ctx_diag_list:
                for g in result.unmapped_glyphs:
                    candidate_glyphs.append((g, []))

            insert_pos = Position(doc.offset_to_position(sent.start).line, 0)
            insert_range = Range(insert_pos, insert_pos).to_lsp()

            for glyph, linked_diags in candidate_glyphs:
                if glyph in seen_open_glyphs:
                    continue
                seen_open_glyphs.add(glyph)
                specs = (
                    (
                        "S2 Carrier",
                        OverlayEntry(glyph=glyph, category="CARRIER", stratum="S2"),
                    ),
                    (
                        "S2 Action",
                        OverlayEntry(glyph=glyph, category="VERB_ACTION", stratum="S2"),
                    ),
                    (
                        "S3 Normative Offer",
                        OverlayEntry(
                            glyph=glyph,
                            category="CARRIER",
                            stratum="S3",
                            offer_tag=f"fw2:{glyph}",
                        ),
                    ),
                )
                for label_kind, entry in specs:
                    wen_line = materialize_overlay_to_wen((entry,))
                    title = f"Define `{glyph}` as {label_kind} ({wen_line})"
                    action_data: dict[str, Any] = {
                        "kind": "define_open_locus",
                        "glyph": glyph,
                        "category": entry.category,
                        "stratum": entry.stratum,
                        "wen_line": wen_line,
                    }
                    if entry.offer_tag is not None:
                        action_data["offer_tag"] = entry.offer_tag
                    action: dict[str, Any] = {
                        "title": title,
                        "kind": "quickfix",
                        "edit": {
                            "changes": {
                                uri: [
                                    {
                                        "range": insert_range,
                                        "newText": f"{wen_line}\n",
                                    }
                                ]
                            }
                        },
                        "data": action_data,
                    }
                    if linked_diags:
                        action["diagnostics"] = linked_diags
                    actions.append(action)

            # 2. Quick-fix actions for AMBIGUOUS_MULTI_PARSE diagnostics (honest disambiguation pin)
            sent_key = (sent.start, sent.end)
            has_ambig_ctx = any(
                str(cd.get("code") or "") == "AMBIGUOUS_MULTI_PARSE" for cd in ctx_diag_list
            )
            wants_ambig = has_ambig_ctx or (
                not ctx_diag_list and result.status == "AMBIGUOUS_MULTI_PARSE"
            )
            if sent_key not in seen_ambig_sents and result.ambiguities and wants_ambig:
                seen_ambig_sents.add(sent_key)
                ambig_diags = [
                    _to_lsp_diag(d)
                    for d in sent.diagnostics
                    if d.code == "AMBIGUOUS_MULTI_PARSE"
                ]
                if not ambig_diags:
                    ambig_diags = [
                        cd
                        for cd in ctx_diag_list
                        if str(cd.get("code") or "") == "AMBIGUOUS_MULTI_PARSE"
                    ]
                for idx, alt in enumerate(result.ambiguities):
                    ast_hash = str(alt.get("ast_hash") or "")
                    rank = int(alt.get("rank", idx + 1))
                    structure = str(alt.get("clause_structure") or "")
                    title = f"Pin parse #{rank} [{ast_hash}]: {structure}"
                    action = {
                        "title": title,
                        "kind": "quickfix",
                        "command": {
                            "title": title,
                            "command": "daoli.pinDisambiguation",
                            "arguments": [
                                {
                                    "uri": uri,
                                    "ast_hash": ast_hash,
                                    "rank": rank,
                                    "sentence": sent.text,
                                    "parse_count": result.parse_count,
                                }
                            ],
                        },
                        "data": {
                            "kind": "disambiguation_pin",
                            "ast_hash": ast_hash,
                            "rank": rank,
                            "parse_count": result.parse_count,
                            "clause_structure": structure,
                        },
                    }
                    if ambig_diags:
                        action["diagnostics"] = ambig_diags
                    actions.append(action)

        return actions

    def _verify_kernel(self, params: dict[str, Any]) -> dict[str, Any]:
        td = params.get("textDocument") or {}
        uri = str(td.get("uri", ""))
        inline_text = params.get("text")
        export_lean = bool(params.get("export_lean", True))
        stratum_override_raw = params.get("stratum")

        pos_raw = params.get("position")
        if not isinstance(pos_raw, dict) and isinstance(params.get("range"), dict):
            pos_raw = params["range"].get("start")

        doc: TextDocument | None
        analysis: DocumentAnalysis | None
        if isinstance(inline_text, str):
            doc = TextDocument(uri or "<inline>", inline_text)
            analysis = analyze_document(doc.text, context_school=self._effective_context_school())
        else:
            doc = self.documents.get(uri)
            analysis = self.analyses.get(uri)
            if doc is not None and analysis is None:
                analysis = analyze_document(
                    doc.text,
                    context_school=self._effective_context_school(),
                    uri=uri,
                )

        def _base_verdict(
            *,
            ok: bool,
            status: str,
            kernel_verified: bool,
            op: int | None,
            sentence: str,
            sha256: str | None = None,
            dcert_len: int | None = None,
            lean4: str | None = None,
            error_codes: list[str] | None = None,
            unmapped_glyphs: list[str] | None = None,
            unmapped_slots: list[str] | None = None,
            verb: str | None = None,
            op12: dict[str, Any] | None = None,
            op13: dict[str, Any] | None = None,
            op14: dict[str, Any] | None = None,
        ) -> dict[str, Any]:
            return _json_safe_value(
                {
                    "ok": ok,
                    "status": status,
                    "kernel_verified": kernel_verified,
                    "overall_certification": OVERALL_CERTIFICATION,
                    "op": op,
                    "sha256": sha256,
                    "dcert_len": dcert_len,
                    "lean4": lean4,
                    "sentence": sentence,
                    "school": self.school,
                    "raw_school": self.raw_school,
                    "verb": verb,
                    "error_codes": error_codes if error_codes is not None else [],
                    "unmapped_glyphs": unmapped_glyphs if unmapped_glyphs is not None else [],
                    "unmapped_slots": unmapped_slots if unmapped_slots is not None else [],
                    "op12": op12,
                    "op13": op13,
                    "op14": op14,
                }
            )

        def _run_op14(
            target_sent: SentenceAnalysis,
            target_schema: VerbSchema | None,
            target_stratum: Stratum,
        ) -> dict[str, Any]:
            unmapped_body = (
                [
                    g
                    for g in target_sent.result.unmapped_glyphs
                    if not (target_sent.defined_schema is not None and g == target_sent.defined_schema.name)
                ]
                if target_sent.result is not None
                else []
            )
            raw_loci = params.get("loci")
            if isinstance(raw_loci, list) and raw_loci:
                u_loci = tuple(
                    (
                        str(item.get("id") or item.get("locus_id") or f"l_{idx}"),
                        Locus(
                            locus_id=str(item.get("id") or item.get("locus_id") or f"l_{idx}"),
                            kind=str(item.get("kind") or "entity"),
                            allowed_transitions=tuple(str(a) for a in (item.get("allowed") or ())),
                            blocked_transitions=tuple(str(b) for b in (item.get("blocked") or ())),
                        ),
                    )
                    for idx, item in enumerate(raw_loci)
                    if isinstance(item, dict)
                )
            else:
                u_loci = (("agent", Locus("agent")), ("target", Locus("target")))
            raw_couplings = params.get("couplings")
            if isinstance(raw_couplings, list):
                u_couplings = tuple(
                    Coupling(
                        observer_locus=str(c.get("observer") or c.get("observer_locus") or "agent"),
                        observed_locus=str(c.get("observed") or c.get("observed_locus") or "target"),
                        fiber_map=tuple(
                            c.get("fiber_map").items()
                            if isinstance(c.get("fiber_map"), dict)
                            else tuple((str(k), v) for k, v in (c.get("fiber_map") or ()))
                        ),
                        disturbance=tuple(
                            c.get("disturbance").items()
                            if isinstance(c.get("disturbance"), dict)
                            else tuple((str(k), v) for k, v in (c.get("disturbance") or ()))
                        ),
                    )
                    for c in raw_couplings
                    if isinstance(c, dict)
                )
            else:
                dist_tuple = (
                    tuple((dk, True) for dk in target_schema.disturbance_keys)
                    if target_schema is not None and getattr(target_schema, "disturbance_keys", ())
                    else ()
                )
                u_couplings = (Coupling("agent", "target", (("observed", True),), dist_tuple),)

            u_state = UnfoldingState(state_id="lsp_q0", loci=u_loci, couplings=u_couplings)
            spec_kwargs: dict[str, Any] = {
                "verb_schema": target_schema,
                "stratum": target_stratum,
                "claim_non_disturbance": bool(params.get("claim_non_disturbance", False)),
                "unmapped_slots": unmapped_body,
                "unbounded": bool(params.get("unbounded", False)),
                "quantifier": params.get("quantifier"),
                "export_lean": export_lean,
            }
            if isinstance(params.get("trajectory"), dict):
                spec_kwargs["trajectory"] = params["trajectory"]
            if isinstance(params.get("unfolding_step"), dict):
                spec_kwargs["unfolding_step"] = params["unfolding_step"]
            if isinstance(params.get("theorem_targets"), list):
                spec_kwargs["theorem_targets"] = params["theorem_targets"]
            op14_spec = unfolding_trajectory_to_cgg_spec(u_state, **spec_kwargs)
            op14_res = verify_verb_transition_via_cgg_wasm(op14_spec, export_lean=export_lean)
            summary: dict[str, Any] = {
                "status": op14_res.get("status", "UNKNOWN"),
                "sha256": op14_res.get("sha256"),
                "dcert_len": op14_res.get("dcert_len"),
                "open_future_branch": op14_res.get("open_future_branch"),
                "disturbance_branch": op14_res.get("disturbance_branch"),
            }
            for thm in op14_res.get("theorems") or ():
                if isinstance(thm, dict) and thm.get("name"):
                    summary[str(thm["name"])] = f"{thm.get('branch')} ({thm.get('becoming_anchor')})"
            target_sent.op14_summary = summary
            return op14_res

        has_op14_payload = any(
            k in params
            for k in (
                "trajectory",
                "unfolding_step",
                "loci",
                "couplings",
                "claim_non_disturbance",
                "unbounded",
                "quantifier",
            )
        ) or params.get("op") == 14
        verify_op14_flag = bool(params.get("verify_op14", True))

        if doc is None or analysis is None:
            return _base_verdict(
                ok=False,
                status="NO_DOCUMENT",
                kernel_verified=False,
                op=None,
                sentence="",
                error_codes=["E-LSP-NO-DOCUMENT"],
            )

        offset = 0
        if isinstance(pos_raw, dict):
            offset = doc.position_to_offset(
                Position(int(pos_raw.get("line", 0)), int(pos_raw.get("character", 0)))
            )
        sent = analysis.sentence_at(offset)
        if sent is None and analysis.sentences:
            if not isinstance(pos_raw, dict):
                sent = analysis.sentences[0]
            else:
                target_line = int(pos_raw.get("line", 0))
                for cand in analysis.sentences:
                    if doc.offset_to_position(cand.start).line == target_line:
                        sent = cand
                        break
        if sent is None:
            return _base_verdict(
                ok=False,
                status="NO_SENTENCE",
                kernel_verified=False,
                op=None,
                sentence="",
                error_codes=["E-LSP-NO-SENTENCE"],
            )

        char_off = offset if offset < sent.end else max(sent.start, sent.end - 1)
        glyph = doc.text[char_off] if 0 <= char_off < len(doc.text) else ""
        node: SemExpr | None = None
        if sent.result is not None and sent.result.expr is not None:
            if glyph and glyph.isalnum():
                node = _node_at_glyph(sent.result.expr, glyph)
            else:
                node = sent.result.expr

        stratum_override: Stratum | None = None
        if isinstance(stratum_override_raw, str) and stratum_override_raw:
            try:
                stratum_override = Stratum(stratum_override_raw)
            except ValueError:
                return _base_verdict(
                    ok=False,
                    status="WIRE_ERROR",
                    kernel_verified=False,
                    op=None,
                    sentence=sent.text,
                    error_codes=["E-CGG-SYNTAX"],
                )

        # Case 1: `X者，Y也` verb definition -> FW2 / Rule 2 checks first, then Op 13
        if sent.defined_schema is not None:
            def_fw2_codes = [
                d.code
                for d in sent.diagnostics
                if d.code.startswith("E-FW2") or d.code == "E-READ-IMPORT"
            ]
            if def_fw2_codes:
                root_is_u = (
                    sent.result is not None
                    and sent.result.expr is not None
                    and sent.result.expr.taint.stratum is Stratum.U
                )
                fw_status = (
                    STATUS_REJECTED_READING_U
                    if root_is_u and not any(c.startswith("E-FW2") for c in def_fw2_codes)
                    else STATUS_REJECTED_FW2
                )
                return _base_verdict(
                    ok=False,
                    status=fw_status,
                    kernel_verified=False,
                    op=13,
                    sentence=sent.text,
                    error_codes=def_fw2_codes,
                    verb=sent.defined_schema.name,
                )

            body_unmapped = (
                [g for g in sent.result.unmapped_glyphs if g != sent.defined_schema.name]
                if sent.result is not None
                else []
            )
            if body_unmapped:
                return _base_verdict(
                    ok=True,
                    status=STATUS_UNMAPPED_YET,
                    kernel_verified=False,
                    op=13,
                    sentence=sent.text,
                    unmapped_glyphs=body_unmapped,
                    verb=sent.defined_schema.name,
                )

            schema_stratum = (
                stratum_override
                if stratum_override is not None
                else (
                    sent.result.expr.taint.stratum
                    if sent.result is not None and sent.result.expr is not None
                    else Stratum.S1
                )
            )
            op13_res = verify_verb_schema_via_cgg_wasm(
                sent.defined_schema,
                stratum=schema_stratum,
                export_lean=export_lean,
            )
            op14_res: dict[str, Any] | None = None
            if op13_res.get("status") in _VERIFIED_STATUSES and verify_op14_flag:
                op14_res = _run_op14(sent, sent.defined_schema, schema_stratum)
            eff_ok = bool(op13_res.get("ok")) and (op14_res is None or bool(op14_res.get("ok")))
            op14_unverified = op14_res is not None and (
                not op14_res.get("ok") or not op14_res.get("kernel_verified")
            )
            eff_status = (
                str(op14_res.get("status", "UNKNOWN"))
                if op14_unverified
                else str(op13_res.get("status", "UNKNOWN"))
            )
            eff_kv = bool(op13_res.get("kernel_verified")) and (
                op14_res is None or bool(op14_res.get("kernel_verified"))
            )
            eff_err_codes = (
                list(op14_res.get("error_codes") or [])
                if op14_unverified
                else list(op13_res.get("error_codes") or [])
            )
            eff_unmapped_slots = list(
                dict.fromkeys([
                    *(str(s) for s in (op13_res.get("unmapped_slots") or ())),
                    *(
                        str(s)
                        for s in (
                            (op14_res.get("unmapped_slots") or ())
                            if op14_res is not None
                            else ()
                        )
                    ),
                ])
            )
            use_op14_top = params.get("op") == 14 and op14_res is not None
            return _base_verdict(
                ok=eff_ok,
                status=eff_status,
                kernel_verified=eff_kv,
                op=14 if use_op14_top else 13,
                sentence=sent.text,
                sha256=(op14_res.get("sha256") if use_op14_top else op13_res.get("sha256")),
                dcert_len=(op14_res.get("dcert_len") if use_op14_top else op13_res.get("dcert_len")),
                lean4=(
                    op14_res.get("lean4")
                    if use_op14_top
                    else (op13_res.get("lean4") or (op14_res.get("lean4") if op14_res else None))
                ),
                error_codes=eff_err_codes,
                unmapped_slots=eff_unmapped_slots,
                verb=sent.defined_schema.name,
                op13=op13_res,
                op14=op14_res,
            )

        # Case 2: Compilation produced no expression (FirewallError / empty / syntax error)
        if sent.result is None or sent.result.expr is None:
            codes = [d.code for d in sent.diagnostics] or ["E-COMPILE-ERROR"]
            is_fw2 = any(c.startswith("E-FW2") or c == "E-READ-IMPORT" for c in codes)
            return _base_verdict(
                ok=False,
                status=STATUS_REJECTED_FW2 if is_fw2 else "COMPILE_ERROR",
                kernel_verified=False,
                op=None,
                sentence=sent.text,
                error_codes=codes,
            )

        # Case 3: Sentence AST exists -> check Python FW2 diagnostics & Op 12
        py_fw2_codes = [
            d.code
            for d in sent.diagnostics
            if d.code.startswith("E-FW2") or d.code == "E-READ-IMPORT"
        ]
        op12_res = verify_expr_via_cgg_wasm(sent.result.expr, export_lean=export_lean)
        op12_status = str(op12_res.get("status", "UNKNOWN"))

        if py_fw2_codes and op12_status not in (STATUS_REJECTED_FW2, STATUS_REJECTED_READING_U):
            return _base_verdict(
                ok=False,
                status=STATUS_REJECTED_FW2,
                kernel_verified=False,
                op=12,
                sentence=sent.text,
                error_codes=py_fw2_codes,
                op12=op12_res,
            )

        if op12_status not in _VERIFIED_STATUSES:
            unmapped_g = list(op12_res.get("unmapped_glyphs") or [])
            if op12_status == STATUS_UNMAPPED_YET and not unmapped_g:
                unmapped_g = list(sent.result.unmapped_glyphs)
            return _base_verdict(
                ok=bool(op12_res.get("ok")),
                status=op12_status,
                kernel_verified=False,
                op=12,
                sentence=sent.text,
                sha256=op12_res.get("sha256"),
                dcert_len=op12_res.get("dcert_len"),
                lean4=op12_res.get("lean4"),
                error_codes=list(op12_res.get("error_codes") or []),
                unmapped_glyphs=unmapped_g,
                op12=op12_res,
            )

        # Case 4: Op 12 verified; if cursor is on a verb with a VerbSchema, also run Op 13
        schema: VerbSchema | None = None
        if node is not None:
            verb_name = _verb_name_of(node)
            schema = get_verb_schema(verb_name, registry=sent.registry)

        if schema is not None:
            if stratum_override is not None:
                schema_stratum = stratum_override
            elif node is not None:
                schema_stratum = node.taint.stratum
            else:
                schema_stratum = Stratum.S1

            op13_res = verify_verb_schema_via_cgg_wasm(
                schema,
                stratum=schema_stratum,
                export_lean=export_lean,
            )
            op14_res: dict[str, Any] | None = None
            if op13_res.get("status") in _VERIFIED_STATUSES and verify_op14_flag:
                op14_res = _run_op14(sent, schema, schema_stratum)
            eff_ok = bool(op13_res.get("ok")) and (op14_res is None or bool(op14_res.get("ok")))
            op14_unverified = op14_res is not None and (
                not op14_res.get("ok") or not op14_res.get("kernel_verified")
            )
            eff_status = (
                str(op14_res.get("status", "UNKNOWN"))
                if op14_unverified
                else str(op13_res.get("status", "UNKNOWN"))
            )
            eff_kv = bool(op13_res.get("kernel_verified")) and (
                op14_res is None or bool(op14_res.get("kernel_verified"))
            )
            eff_err_codes = (
                list(op14_res.get("error_codes") or [])
                if op14_unverified
                else list(op13_res.get("error_codes") or [])
            )
            eff_unmapped_slots = list(
                dict.fromkeys([
                    *(str(s) for s in (op13_res.get("unmapped_slots") or ())),
                    *(
                        str(s)
                        for s in (
                            (op14_res.get("unmapped_slots") or ())
                            if op14_res is not None
                            else ()
                        )
                    ),
                ])
            )
            use_op14_top = params.get("op") == 14 and op14_res is not None
            return _base_verdict(
                ok=eff_ok,
                status=eff_status,
                kernel_verified=eff_kv,
                op=14 if use_op14_top else 13,
                sentence=sent.text,
                sha256=(op14_res.get("sha256") if use_op14_top else op13_res.get("sha256")),
                dcert_len=(op14_res.get("dcert_len") if use_op14_top else op13_res.get("dcert_len")),
                lean4=(
                    op14_res.get("lean4")
                    if use_op14_top
                    else (op13_res.get("lean4") or (op14_res.get("lean4") if op14_res else None))
                ),
                error_codes=eff_err_codes,
                unmapped_slots=eff_unmapped_slots,
                verb=schema.name,
                op12=op12_res,
                op13=op13_res,
                op14=op14_res,
            )

        if has_op14_payload and verify_op14_flag:
            node_stratum = (
                stratum_override
                if stratum_override is not None
                else (node.taint.stratum if node is not None else Stratum.S1)
            )
            op14_res = _run_op14(sent, None, node_stratum)
            return _base_verdict(
                ok=bool(op14_res.get("ok")),
                status=str(op14_res.get("status", "UNKNOWN")),
                kernel_verified=bool(op14_res.get("kernel_verified")),
                op=14,
                sentence=sent.text,
                sha256=op14_res.get("sha256"),
                dcert_len=op14_res.get("dcert_len"),
                lean4=op14_res.get("lean4") or op12_res.get("lean4"),
                error_codes=list(op14_res.get("error_codes") or []),
                unmapped_slots=list(op14_res.get("unmapped_slots") or []),
                op12=op12_res,
                op14=op14_res,
            )

        return _base_verdict(
            ok=bool(op12_res.get("ok")),
            status=op12_status,
            kernel_verified=bool(op12_res.get("kernel_verified")),
            op=12,
            sentence=sent.text,
            sha256=op12_res.get("sha256"),
            dcert_len=op12_res.get("dcert_len"),
            lean4=op12_res.get("lean4"),
            error_codes=list(op12_res.get("error_codes") or []),
            op12=op12_res,
        )

    # -- dispatch ----------------------------------------------------------
    def handle_message(self, msg: dict[str, Any]) -> None:
        """Dispatch one decoded JSON-RPC message (request, notification, or response)."""
        method = msg.get("method")
        has_id = "id" in msg
        msg_id = msg.get("id")
        params = msg.get("params")
        if not isinstance(params, dict):
            params = {}

        if method is None:
            if has_id and "result" not in msg and "error" not in msg:
                self._error(msg_id, INVALID_REQUEST, "Missing method")
            return  # responses from the client are ignored

        if not has_id:
            if method == "exit":
                self.exited = True
            elif method == "initialized":
                pass
            elif not self.initialized:
                return
            elif method == "textDocument/didOpen":
                self._did_open(params)
            elif method == "textDocument/didChange":
                self._did_change(params)
            elif method == "textDocument/didClose":
                self._did_close(params)
            elif method == "workspace/didChangeConfiguration":
                self._did_change_configuration(params)
            return

        if method == "initialize":
            self._respond(msg_id, self._initialize(params))
            return
        if not self.initialized:
            self._error(msg_id, SERVER_NOT_INITIALIZED, "Server not initialized")
            return
        if method == "shutdown":
            self.shutdown_requested = True
            self._respond(msg_id, None)
            return
        if self.shutdown_requested:
            self._error(msg_id, INVALID_REQUEST, "Server is shutting down")
            return
        if method == "textDocument/hover":
            self._respond(msg_id, self._hover(params))
            return
        if method == "textDocument/documentSymbol":
            self._respond(msg_id, self._document_symbol(params))
            return
        if method == "textDocument/codeAction":
            self._respond(msg_id, self._code_action(params))
            return
        if method == "daoli/verifyKernel":
            self._respond(msg_id, self._verify_kernel(params))
            return
        self._error(msg_id, METHOD_NOT_FOUND, f"Method not found: {method}")

    def serve(self) -> int:
        """Serve until ``exit`` or end of stream; exit code 0 iff ``shutdown`` came first."""
        while not self.exited:
            try:
                msg = read_lsp_message(self.instream)
            except LspProtocolError as exc:
                self._error(None, PARSE_ERROR, str(exc))
                continue
            if msg is None:
                break
            try:
                self.handle_message(msg)
            except Exception as exc:  # noqa: BLE001 - report, keep serving
                if "id" in msg and msg.get("method") is not None:
                    self._error(msg.get("id"), INTERNAL_ERROR, f"{type(exc).__name__}: {exc}")
        return 0 if self.shutdown_requested else 1


def run_lsp_stdio(
    instream: BinaryIO | None = None,
    outstream: BinaryIO | None = None,
) -> int:
    """Run ``DaoliLspServer`` over stdin/stdout (or the given binary streams)."""
    server = DaoliLspServer(
        instream if instream is not None else sys.stdin.buffer,
        outstream if outstream is not None else sys.stdout.buffer,
    )
    return server.serve()


__all__ = [
    "DaoliLspServer",
    "DocumentAnalysis",
    "LspProtocolError",
    "Position",
    "Range",
    "SentenceAnalysis",
    "TextDocument",
    "analyze_document",
    "read_lsp_message",
    "render_hover_markdown",
    "run_lsp_stdio",
    "split_sentences",
    "write_lsp_message",
]
