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
import sys
from bisect import bisect_right
from dataclasses import dataclass, field
from typing import Any, BinaryIO

from .semantic_compiler.algebra import FirewallError, OperatorKind, SemExpr, Stratum, meta_dict
from .semantic_compiler.bridge_cgg import expr_to_cgg_wire, operator_to_combinator
from .semantic_compiler.evaluator import define_verb_from_chinese
from .semantic_compiler.lexicon import LEXICON
from .semantic_compiler.parser import ParseResult, compile_chinese_sentence, render_natural_zh
from .semantic_compiler.verb_schemas import (
    VerbRegistry,
    VerbSchema,
    default_verb_registry,
    get_verb_schema,
)

SERVER_NAME = "daoli-lsp"
SERVER_VERSION = "0.1.0"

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

def split_sentences(text: str) -> list[tuple[int, int]]:
    """Split ``text`` into ``(start, end)`` char spans on Chinese sentence boundaries.

    The terminating ``。！？；`` is kept inside its sentence; newlines are not.
    Leading/trailing whitespace is trimmed and punctuation-only pieces dropped.
    """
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


@dataclass(slots=True)
class DocumentAnalysis:
    """All sentence analyses of a document plus its final document-local registry."""

    sentences: list[SentenceAnalysis]
    registry: VerbRegistry
    definition_sites: dict[str, int]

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


def analyze_document(text: str, registry: VerbRegistry | None = None) -> DocumentAnalysis:
    """Compile every sentence of ``text`` top-to-bottom with a growing local registry."""
    reg = registry if registry is not None else default_verb_registry()
    sentences: list[SentenceAnalysis] = []
    definition_sites: dict[str, int] = {}

    for start, end in split_sentences(text):
        sent_text = text[start:end]
        sent = SentenceAnalysis(start=start, end=end, text=sent_text, result=None, registry=reg)
        try:
            result = compile_chinese_sentence(sent_text, registry=reg)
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

        # Compilation / Firewall 2 errors -> Error on the token span or the sentence
        for diag in result.diagnostics:
            d_start, d_end = start, end
            span = getattr(diag, "span", (0, 0)) or (0, 0)
            if span != (0, 0) and 0 <= span[0] < span[1] <= len(sent_text):
                d_start, d_end = start + span[0], start + span[1]
            sent.diagnostics.append(
                LocalDiagnostic(d_start, d_end, SEVERITY_ERROR, str(diag.code), str(diag.message))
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

        # Rule 2: still unknown, never deadwood
        for glyph in result.unmapped_glyphs:
            if sent.defined_schema is not None and glyph == sent.defined_schema.name:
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
        sentences.append(sent)

    return DocumentAnalysis(sentences=sentences, registry=reg, definition_sites=definition_sites)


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


def render_hover_markdown(
    analysis: DocumentAnalysis,
    sent: SentenceAnalysis,
    node: SemExpr | None,
    doc: TextDocument | None = None,
) -> str:
    """Render the Markdown hover for ``node`` inside ``sent``."""
    lines: list[str] = [f"**见道 · 道理** — `{sent.text}`", ""]
    result = sent.result
    if result is None or result.expr is None or node is None:
        lines.append("**Compilation:** no expression")
        for d in sent.diagnostics:
            lines.append(f"- `{d.code}`: {d.message}")
        return "\n".join(lines)

    stratum = node.taint.stratum
    no_anchor = stratum in (Stratum.S3, Stratum.U) or node.kind is OperatorKind.FW2_OFFER
    anchors = () if no_anchor else tuple(node.lean_anchors)

    # 1. Register, stratum, Firewall 2 taint, lean anchors
    lines.append("**1 · Register & stratum**")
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

    # 3. Verb schema (document-local definitions included)
    lines.append("**3 · Verb schema**")
    verb_name = _verb_name_of(node)
    schema = get_verb_schema(verb_name, registry=sent.registry)
    if schema is None and sent.defined_schema is not None and node is result.expr:
        schema = sent.defined_schema
    if schema is None:
        lines.append(f"- No `VerbSchema` registered for `{verb_name}` at this point of the document")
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
    lines.append("")

    # 4. Rule 2 status & gloss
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
    gloss = _gloss_of(node.label)
    if gloss:
        lines.append(f"- Gloss: {gloss}")
    try:
        lines.append(f"- Node reading (zh): {render_natural_zh(node)}")
    except Exception:  # noqa: BLE001 - rendering is best-effort for display only
        pass
    lines.append(f"- Sentence reading (zh): {result.natural_zh}")
    lines.append(f"- Clause structure: `{result.clause_structure}`")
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

class DaoliLspServer:
    """Minimal LSP server: lifecycle, full text sync, diagnostics, hover, symbols."""

    def __init__(self, instream: BinaryIO, outstream: BinaryIO) -> None:
        self.instream = instream
        self.outstream = outstream
        self.documents: dict[str, TextDocument] = {}
        self.analyses: dict[str, DocumentAnalysis] = {}
        self.initialized = False
        self.shutdown_requested = False
        self.exited = False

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
        analysis = analyze_document(doc.text)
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
        self.initialized = True
        return {
            "capabilities": {
                "positionEncoding": "utf-16",
                "textDocumentSync": TEXT_DOCUMENT_SYNC_FULL,
                "hoverProvider": True,
                "documentSymbolProvider": True,
            },
            "serverInfo": {"name": SERVER_NAME, "version": SERVER_VERSION},
        }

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
