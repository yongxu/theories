"""Four-Channel Surface Language Frontend, Open-Identifier Resolver & Alpha-Equivalence (Phase 3).

Pure Python 3.11+ standard library (`-O`-safe, zero `assert` statements, exact `Fraction`).
Implements the Phase 3 surface grammar over the 4 orthogonal channels:
  - Channel 1: Construct keywords (`系 耦 映 律 测 愿 行 监 读 策` / ASCII
    `sys pair map law claim offer run monitor reading policy`) and domain operators
    (`际 同 界同 拟确 □ 核 闭 几 解锁 零 独 返 遗 言` / ASCII equivalents)
  - Channel 2: Logic & math operators (`前[...] ⊩ (...)` / `pre[...] |- (...)`,
    `↔ <->`, `→ ->`, `∧ /\\`, `∨ \\/`, `¬ ~`, `∀ forall`, `∃ exists`, `≤ <=`, `<`, `=`, `+`)
  - Channel 3: Latin variable / type / field binders (`S U A D V R P C M X Y x y s u t a d v`)
  - Channel 4: Greek parameter & threshold binders (`δ ε θ τ κ λ π σ φ ω`) + exact integers/rationals

Key invariants verified under `-O`:
  1. Source-mapped diagnostics (`SourceSpan(line, col, end_col)`) for PR1-PR5 negative regressions.
  2. Bidirectional canonical printers (`print_wen`, `print_ascii`) satisfying:
       resolve(parse(print_wen(A)), Gamma) ≡_alpha A
       resolve(parse(print_ascii(A)), Gamma) ≡_alpha A
       print_ascii(parse(print_wen(A))) == print_ascii(A)
  3. Zero-parser-edit open-identifier resolution against `prc_import_manifest.json` (plus any
     runtime-supplied extension manifest), routing `noncomputable` Mathlib theorems to Target A
     and marking Target B unsupported (`UNBOUNDED_DELEGATE_TO_LEAN`).
"""

from __future__ import annotations

import json
import re
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Any, Collection, Mapping, Sequence

from . import prc_ir as ir
from . import zh_grammar
from .zh_grammar import CANONICAL_TOKEN_DISAMBIGUATION, check_cultural_advisories


DEFAULT_IMPORT_MANIFEST_PATH = Path(__file__).resolve().parent / "prc_import_manifest.json"
DEFAULT_PRIMER_PATH = Path(__file__).resolve().parents[1] / "_process" / "PREMISE-REFUTATION-COMPILER-PLAN.md"
VALID_EXECUTION_CLASSES: frozenset[str] = frozenset({"wasm_pure", "host_lean_only"})

_GREEK_CHANNEL4_NAMES: frozenset[str] = frozenset(
    set(ir.CHANNEL4_GREEK)
    | {"delta", "eps", "epsilon", "theta", "tau", "kappa", "lambda", "lam", "pi", "sigma", "phi", "omega"}
)


def _infer_channel_from_code(code: str, offending_token: str = "") -> str:
    if offending_token in _GREEK_CHANNEL4_NAMES or offending_token.startswith("."):
        return "channel_4"
    if code == ir.TAMPER_ENUM_SYNTAX:
        return "channel_4"
    if code == ir.COMPILE_ERR_SCOPE_COLLISION:
        return "channel_3"
    if code in {ir.COMPILE_ERR_PRECEDENCE, ir.COMPILE_ERR_SCALE_AMBIGUITY}:
        return "channel_2"
    return "channel_1"


# ---------------------------------------------------------------------------
# Source Spans & Source-Mapped Diagnostics
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SourceSpan:
    line: int
    col: int
    end_col: int
    end_line: int | None = None
    channel: str = ""
    offending_token: str = ""
    text: str = ""

    def __post_init__(self) -> None:
        if self.end_line is None:
            object.__setattr__(self, "end_line", self.line)

    def to_dict(self) -> dict[str, Any]:
        return {
            "line": self.line,
            "col": self.col,
            "end_line": self.end_line if self.end_line is not None else self.line,
            "end_col": self.end_col,
            "channel": self.channel,
            "offending_token": self.offending_token,
            "text": self.text,
        }


class SurfaceParseError(ir.PrcCompileError):
    """Source-mapped surface parse or resolution error."""

    def __init__(
        self,
        code: str,
        message: str,
        *,
        span: SourceSpan | None = None,
        location: str = "",
        channel: str = "",
        offending_token: str = "",
        detail: Mapping[str, Any] | None = None,
    ) -> None:
        loc = location or (f"L{span.line}:C{span.col}" if span else "")
        tok_val = offending_token or (span.offending_token if span else "") or (span.text if span else "")
        chan_val = channel or (span.channel if span and span.channel else "") or _infer_channel_from_code(code, tok_val)
        merged_detail = dict(detail or {})
        if span is not None:
            merged_detail["span"] = span.to_dict()
        merged_detail["channel"] = chan_val
        merged_detail["offending_token"] = tok_val
        super().__init__(code, message, location=loc)
        self.span = span
        self.channel = chan_val
        self.offending_token = tok_val
        self.meta = merged_detail

    def to_dict(self) -> dict[str, Any]:
        out = super().to_dict()
        out["span"] = self.span.to_dict() if self.span is not None else None
        out["line"] = self.span.line if self.span is not None else None
        out["col"] = self.span.col if self.span is not None else None
        out["end_line"] = (
            (self.span.end_line if self.span.end_line is not None else self.span.line)
            if self.span is not None
            else None
        )
        out["end_col"] = self.span.end_col if self.span is not None else None
        out["channel"] = self.channel
        out["offending_token"] = self.offending_token
        return out


# ---------------------------------------------------------------------------
# Canonical Channel 1 & Operator Maps (Bidirectional Wen <-> EN ASCII)
# ---------------------------------------------------------------------------

KEYWORD_WEN_TO_KIND: dict[str, str] = {
    "系": "sys",
    "耦": "pair",
    "映": "map",
    "律": "law",
    "测": "claim",
    "愿": "offer",
    "行": "run_monitor",
    "监": "run_monitor",
    "读": "reading",
    "策": "policy",
}

KEYWORD_ASCII_TO_KIND: dict[str, str] = {
    "sys": "sys",
    "pair": "pair",
    "map": "map",
    "law": "law",
    "claim": "claim",
    "offer": "offer",
    "run": "run_monitor",
    "monitor": "run_monitor",
    "run_monitor": "run_monitor",
    "reading": "reading",
    "policy": "policy",
}

KIND_TO_WEN_KEYWORD: dict[str, str] = {
    "sys": "系",
    "pair": "耦",
    "map": "映",
    "law": "律",
    "claim": "测",
    "offer": "愿",
    "run_monitor": "行(监)",
    "reading": "读",
    "policy": "策",
}

KIND_TO_ASCII_KEYWORD: dict[str, str] = {
    "sys": "sys",
    "pair": "pair",
    "map": "map",
    "law": "law",
    "claim": "claim",
    "offer": "offer",
    "run_monitor": "run_monitor",
    "reading": "reading",
    "policy": "policy",
}

MAP_KIND_WEN_TO_CANON: dict[str, str] = {
    "obs": "obs",
    "观": "obs",
    "chan": "chan",
    "渠": "chan",
    "量渠": "chan",
    "handoff": "handoff",
    "撤": "handoff",
    "revocable": "handoff",
    "sim": "sim",
    "模": "sim",
}

MAP_KIND_CANON_TO_WEN: dict[str, str] = {
    "obs": "obs",
    "chan": "渠",
    "handoff": "撤",
    "sim": "模",
}

DOMAIN_OP_TO_CANON: dict[str, str] = {
    "同": "agree",
    "agree": "agree",
    "界同": "ctx_eq",
    "ctx_eq": "ctx_eq",
    "拟确": "exact_summary",
    "exact_summary": "exact_summary",
    "通": "exact_summary",
    "□": "box",
    "承": "box",
    "box": "box",
    "核": "gfp",
    "gfp": "gfp",
    "闭": "closed",
    "closed": "closed",
    "几": "window_open",
    "window_open": "window_open",
    "解锁": "escapes",
    "escapes": "escapes",
    "零": "zero",
    "zero": "zero",
    "独": "param_indep",
    "param_indep": "param_indep",
    "返": "open_future",
    "open_future": "open_future",
    "遗": "gap",
    "gap": "gap",
    "言": "says",
    "says": "says",
    "际": "rel",
    "rel": "rel",
}

CANON_OP_TO_WEN: dict[str, str] = {
    "agree": "同",
    "ctx_eq": "界同",
    "exact_summary": "拟确",
    "box": "□",
    "gfp": "核",
    "closed": "闭",
    "window_open": "几",
    "escapes": "解锁",
    "zero": "零",
    "param_indep": "独",
    "open_future": "返",
    "gap": "遗",
    "says": "言",
    "rel": "际",
}

CANON_OP_TO_ASCII: dict[str, str] = {
    "agree": "agree",
    "ctx_eq": "ctx_eq",
    "exact_summary": "exact_summary",
    "box": "box",
    "gfp": "gfp",
    "closed": "closed",
    "window_open": "window_open",
    "escapes": "escapes",
    "zero": "zero",
    "param_indep": "param_indep",
    "open_future": "open_future",
    "gap": "gap",
    "says": "says",
    "rel": "rel",
}


# ---------------------------------------------------------------------------
# Open-Identifier Import Manifest (Zero-Parser-Edit Extensibility)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ManifestEntry:
    id: str
    wen_name: str
    en_name: str
    module: str
    decl: str
    en_decl: str
    stratum: str
    axiom_profile: str
    noncomputable: bool
    supported_backends: tuple[str, ...]
    telescope: tuple[dict[str, str], ...]
    instances: tuple[str | dict[str, str], ...]
    required_premises: tuple[str, ...]
    conclusion_template: str
    spec_id: str | None = None
    upstream_decl: str | None = None
    unsupported_backend_reasons: dict[str, str] = field(default_factory=dict)
    let_bindings: tuple[str, ...] = ()
    ir_premises: tuple[dict[str, Any], ...] = ()
    aliases: tuple[str, ...] = ()
    execution_class: str | None = None

    def effective_execution_class(self) -> str:
        if self.execution_class in VALID_EXECUTION_CLASSES:
            return self.execution_class
        if self.noncomputable or self.module == "CompilerTarget.Periphery" or self.stratum == "S1/Std3":
            return "host_lean_only"
        return "wasm_pure"

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "wen_name": self.wen_name,
            "en_name": self.en_name,
            "module": self.module,
            "decl": self.decl,
            "en_decl": self.en_decl,
            "spec_id": self.spec_id,
            "upstream_decl": self.upstream_decl,
            "stratum": self.stratum,
            "axiom_profile": self.axiom_profile,
            "noncomputable": self.noncomputable,
            "execution_class": self.effective_execution_class(),
            "supported_backends": list(self.supported_backends),
            "unsupported_backend_reasons": dict(self.unsupported_backend_reasons),
            "telescope": [dict(t) for t in self.telescope],
            "instances": [dict(item) if isinstance(item, Mapping) else item for item in self.instances],
            "required_premises": list(self.required_premises),
            "let_bindings": list(self.let_bindings),
            "ir_premises": [dict(p) for p in self.ir_premises],
            "aliases": list(self.aliases),
            "conclusion_template": self.conclusion_template,
        }


class OpenIdentifierManifest:
    """Declarative registry mapping open surface identifiers to Lean targets."""

    def __init__(self, entries: Sequence[ManifestEntry]) -> None:
        defaults = ir.load_exact_json_file(DEFAULT_IMPORT_MANIFEST_PATH)
        self._canonical = {row["id"]: _entry_from_dict(row) for row in defaults["entries"]}
        self._entries: dict[str, ManifestEntry] = {}
        self._aliases: dict[str, str] = {}
        for entry in entries:
            self.register(entry)

    def register(self, entry: ManifestEntry) -> None:
        if entry.id in self._entries:
            raise SurfaceParseError(
                ir.COMPILE_ERR_SCOPE_COLLISION,
                f"Manifest entry id collision: {entry.id!r} is already registered",
                channel="channel_1",
                offending_token=entry.id,
            )
        candidate_aliases = [
            entry.id,
            entry.wen_name,
            entry.en_name,
            *entry.aliases,
        ]
        # Only shipped registrations own their Lean declaration names as surface aliases.
        canonical = self._canonical.get(entry.id)
        if canonical is not None:
            if ir.same_ir(canonical.to_dict(), entry.to_dict()):
                candidate_aliases.extend((entry.decl, entry.en_decl, entry.upstream_decl))
        for alias in candidate_aliases:
            if not alias:
                continue
            existing = self._aliases.get(alias)
            if existing is not None and existing != entry.id:
                raise SurfaceParseError(
                    ir.COMPILE_ERR_SCOPE_COLLISION,
                    f"Manifest alias collision: {alias!r} already bound to {existing!r}, cannot bind to {entry.id!r}",
                    channel="channel_1",
                    offending_token=alias,
                )
        self._entries[entry.id] = entry
        for alias in candidate_aliases:
            if alias:
                self._aliases[alias] = entry.id

    def lookup(self, ident: str) -> ManifestEntry | None:
        key = self._aliases.get(ident)
        if key is None:
            return None
        return self._entries[key]

    def entries(self) -> tuple[ManifestEntry, ...]:
        return tuple(self._entries.values())

    def with_extra_entries(self, raw_entries: Sequence[Mapping[str, Any]]) -> "OpenIdentifierManifest":
        combined = list(self._entries.values()) + [_entry_from_dict(e) for e in raw_entries]
        return OpenIdentifierManifest(combined)


def _validate_backend_reasons(entry: Mapping[str, Any]) -> None:
    reasons = entry.get("unsupported_backend_reasons", {})
    if not isinstance(reasons, Mapping):
        raise SurfaceParseError(ir.COMPILE_ERR_STRATUM, "Invalid backend delegation reasons")
    if "target_b" in reasons and reasons["target_b"] != ir.VERDICT_UNBOUNDED_DELEGATE:
        raise SurfaceParseError(ir.COMPILE_ERR_STRATUM, "Invalid Target B delegation reason")


def _entry_from_dict(raw: Mapping[str, Any]) -> ManifestEntry:
    if not isinstance(raw, Mapping):
        raise ValueError("Expected a manifest entry object")
    _validate_backend_reasons(raw)

    def text(key: str, default: str | None = None) -> str:
        value = raw.get(key, default)
        if not isinstance(value, str):
            raise ValueError(f"Manifest {key} must be a string")
        return value

    def array(key: str, default: tuple = ()) -> Sequence[Any]:
        values = raw.get(key, default)
        if not isinstance(values, (list, tuple)):
            raise ValueError(f"Manifest {key} must be an array")
        return values

    def strings(key: str, default: tuple = ()) -> tuple[str, ...]:
        values = array(key, default)
        if any(not isinstance(value, str) for value in values):
            raise ValueError(f"Manifest {key} requires string items")
        return tuple(values)

    def binder(value: Any, *, instance: bool) -> dict[str, str]:
        required = {"type"} if instance else {"name", "type"}
        allowed = {"name", "type"} if instance else {"name", "type", "kind"}
        if (not isinstance(value, Mapping) or not required <= value.keys() <= allowed
                or not all(isinstance(part, str) for part in value.values())):
            raise ValueError("Invalid manifest instance or telescope binder")
        return dict(value)

    entry_id = text("id")
    decl = text("decl")
    exec_cls = text("execution_class") if raw.get("execution_class") is not None else None
    if exec_cls is not None and exec_cls not in VALID_EXECUTION_CLASSES:
        raise ValueError(f"Invalid execution_class {exec_cls!r}; expected one of {sorted(VALID_EXECUTION_CLASSES)}")
    reasons = raw.get("unsupported_backend_reasons", {})
    if any(not isinstance(k, str) or not isinstance(v, str) for k, v in reasons.items()):
        raise ValueError("Manifest unsupported_backend_reasons requires string keys and values")
    premises = array("ir_premises")
    if any(not isinstance(p, Mapping) for p in premises):
        raise ValueError("Manifest ir_premises requires object items")
    return ManifestEntry(
        id=entry_id,
        wen_name=text("wen_name", entry_id) or entry_id,
        en_name=text("en_name", entry_id) or entry_id,
        module=text("module"),
        decl=decl,
        en_decl=text("en_decl", decl) or decl,
        stratum=text("stratum", "S1/0ax"),
        axiom_profile=text("axiom_profile", "zero"),
        noncomputable=ir.require_bool(raw, "noncomputable", False),
        supported_backends=strings("supported_backends", ("target_a",)),
        telescope=tuple(binder(item, instance=False) for item in array("telescope")),
        instances=tuple(item if isinstance(item, str) else binder(item, instance=True)
                        for item in array("instances")),
        required_premises=strings("required_premises"),
        conclusion_template=text("conclusion_template", ""),
        spec_id=text("spec_id") if raw.get("spec_id") is not None else None,
        upstream_decl=text("upstream_decl") if raw.get("upstream_decl") is not None else None,
        unsupported_backend_reasons=dict(reasons),
        let_bindings=strings("let_bindings"),
        ir_premises=tuple(dict(p) for p in premises),
        aliases=strings("aliases"),
        execution_class=exec_cls,
    )


def load_import_manifest(
    path: Path | str | None = None,
    *,
    extra_entries: Sequence[Mapping[str, Any]] = (),
) -> OpenIdentifierManifest:
    manifest_path = Path(path) if path is not None else DEFAULT_IMPORT_MANIFEST_PATH
    data = ir.load_exact_json_file(manifest_path)
    if not isinstance(data, Mapping) or not isinstance(data.get("entries", []), list):
        raise ValueError("Expected a manifest object containing an entries array")
    entries = [_entry_from_dict(row) for row in data.get("entries", [])]
    if extra_entries:
        entries.extend(_entry_from_dict(row) for row in extra_entries)
    return OpenIdentifierManifest(entries)


# ---------------------------------------------------------------------------
# Four-Channel Tokenizer (Line/Col Source Spans)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    span: SourceSpan


_MULTI_PUNCT = (
    ("TENSOR", "(*)"),
    ("IFF", "<->"),
    ("IFF", "↔"),
    ("TURNSTILE", "|-"),
    ("TURNSTILE", "⊩"),
    ("IMP", "->"),
    ("IMP", "→"),
    ("AND", "/\\"),
    ("AND", "∧"),
    ("OR", "\\/"),
    ("OR", "∨"),
    ("LE", "<="),
    ("LE", "≤"),
    ("GE", ">="),
    ("GE", "≥"),
    ("NE", "!="),
    ("NE", "≠"),
    ("ASSIGN", ":="),
)

_SINGLE_PUNCT = {
    "⊗": "TENSOR",
    "~": "NOT",
    "¬": "NOT",
    "∀": "FORALL",
    "∃": "EXISTS",
    "(": "LPAREN",
    ")": "RPAREN",
    "[": "LBRACK",
    "]": "RBRACK",
    "{": "LBRACE",
    "}": "RBRACE",
    ";": "SEMI",
    ",": "COMMA",
    ":": "COLON",
    "=": "EQ",
    "<": "LT",
    ">": "GT",
    "+": "PLUS",
    "-": "MINUS",
    "*": "MUL",
    "·": "MUL",
    "/": "DIV",
    "@": "AT",
    "□": "IDENT",
    "⊤": "BOOL_LITERAL",
    "⊥": "BOOL_LITERAL",
}

_IDENT_CHAR_RE = re.compile(r"[A-Za-z0-9_\u4e00-\u9fff\u0370-\u03ff\u2080-\u2089\u2090-\u209c']")
_HANZI_RE = re.compile(r"[\u4e00-\u9fff]")


def _classify_token_channel(kind: str, val: str) -> str:
    if kind in {
        "IFF", "TURNSTILE", "IMP", "AND", "OR", "LE", "LT", "GE", "GT",
        "EQ", "NE", "NOT", "FORALL", "EXISTS", "PLUS", "MINUS", "MUL", "DIV",
        "TENSOR", "ASSIGN",
    }:
        return "channel_2"
    if kind in {"DOT_TAG", "NUMBER"}:
        return "channel_4"
    if kind == "IDENT":
        if (
            val in KEYWORD_WEN_TO_KIND
            or val in KEYWORD_ASCII_TO_KIND
            or val in DOMAIN_OP_TO_CANON
            or val == "□"
            or _HANZI_RE.search(val)
        ):
            return "channel_1"
        if val in _GREEK_CHANNEL4_NAMES:
            return "channel_4"
        return "channel_3"
    return "channel_1"


def _tok_span(line: int, col: int, end_col: int, kind: str, val: str, *, end_line: int | None = None) -> SourceSpan:
    return SourceSpan(
        line=line,
        col=col,
        end_col=end_col,
        end_line=line if end_line is None else end_line,
        channel=_classify_token_channel(kind, val),
        offending_token=val,
        text=val,
    )


_NONPRINTING = re.compile(r"[\x00-\x1f\x7f-\x9f\u2028\u2029]")


def _validate_quoted_identifier(value: str, line: int, col: int) -> None:
    if len(value) < 3 or "«" in value[1:] or _NONPRINTING.search(value):
        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Invalid quoted identifier",
                                span=_tok_span(line, col, col + 1, "IDENT", "«"))


def _validate_lean_type_fragment(text: Any, *, span: SourceSpan | None = None) -> str:
    """Validate a single type before interpolating it into a Lean binder or definition."""
    if not isinstance(text, str) or not text.strip() or _NONPRINTING.search(text):
        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Expected a single-line Lean type", span=span)
    # This surface accepts type applications, dependent binders, and operator expressions.
    # Declaration/term syntax, comments, directives, and quotation forms are outside it.
    forbidden = ir._LEAN_RESERVED_ATOMS - {"Type", "Prop", "Sort", "True", "False", "_", "forall", "exists"}
    tactics = {"run_tac", "run_meta", "run_elab", "exact", "apply", "intro", "intros", "rw", "rwa",
               "change", "refine", "rcases", "cases", "induction", "unfold", "subst", "assumption"}
    if (re.search(r'--|/-|-/|:=|[#;"`{}\\]', text)
            or ir._FORBIDDEN_TARGET_A_CORE.search(text) or ir._FORBIDDEN_TARGET_A_SYNTAX.search(text)
            or any(word in forbidden or word in tactics for word in re.findall(r"[^\W\d]\w*", text))):
        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Invalid Lean type fragment", span=span)
    stack: list[str] = []
    closers = {"(": ")", "[": "]", "«": "»"}
    for ch in text:
        if stack and stack[-1] == "»" and ch != "»":
            if ch == "«":
                raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Nested quoted identifier", span=span)
            continue
        if ch in closers:
            stack.append(closers[ch])
        elif ch in closers.values() and (not stack or stack.pop() != ch):
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Unbalanced Lean type", span=span)
    if stack:
        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Unbalanced Lean type", span=span)
    return text.strip()


def tokenize_surface(source: str) -> list[Token]:
    """Tokenize four-channel Wen / EN ASCII surface code with exact source spans."""
    tokens: list[Token] = []
    i = 0
    n = len(source)
    line = 1
    col = 1

    while i < n:
        ch = source[i]
        # Whitespace
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == "\n":
            tokens.append(Token("NEWLINE", "\n", SourceSpan(line, col, col + 1, end_line=line, channel="channel_1", offending_token="\\n")))
            i += 1
            line += 1
            col = 1
            continue
        # Line comments: `-- ...`, `// ...`, or `# ...` (Unified 文 1.0)
        if (ch == "-" and i + 1 < n and source[i + 1] == "-") or (ch == "/" and i + 1 < n and source[i + 1] == "/") or ch == "#":
            while i < n and source[i] != "\n":
                i += 1
                col += 1
            continue
        # Block comments: `/* ... */` (Unified 文 1.0)
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            start_line, start_col = line, col
            i += 2
            col += 2
            closed = False
            while i < n:
                if source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    i += 2
                    col += 2
                    closed = True
                    break
                if source[i] == "\n":
                    i += 1
                    line += 1
                    col = 1
                else:
                    i += 1
                    col += 1
            if not closed:
                raise SurfaceParseError(
                    ir.COMPILE_ERR_PRECEDENCE,
                    "Unterminated block comment",
                    span=_tok_span(start_line, start_col, col, "COMMENT", "/*"),
                    channel="channel_1",
                    offending_token="/*",
                )
            continue
        # String literal `"..."`
        if ch == '"':
            start_col = col
            i += 1
            col += 1
            chars: list[str] = []
            closed = False
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    nxt = source[i + 1]
                    if nxt == "u" and re.fullmatch(r"[0-9a-fA-F]{4}", source[i + 2:i + 6]):
                        chars.append(chr(int(source[i + 2:i + 6], 16)))
                        i += 6
                        col += 6
                        continue
                    esc = {"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f", '"': '"', "\\": "\\"}.get(nxt, nxt)
                    chars.append(esc)
                    i += 2
                    col += 2
                elif c == '"':
                    i += 1
                    col += 1
                    closed = True
                    break
                elif c == "\n":
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_PRECEDENCE,
                        "Unterminated string literal",
                        span=_tok_span(line, start_col, col, "STRING", "".join(chars)),
                        channel="channel_1",
                        offending_token='"',
                    )
                else:
                    chars.append(c)
                    i += 1
                    col += 1
            if not closed:
                raise SurfaceParseError(
                    ir.COMPILE_ERR_PRECEDENCE,
                    "Unterminated string literal at EOF",
                    span=_tok_span(line, start_col, col, "STRING", "".join(chars)),
                    channel="channel_1",
                    offending_token='"',
                )
            val = "".join(chars)
            tokens.append(Token("STRING", val, _tok_span(line, start_col, col, "STRING", val)))
            continue
        # Guillemet-quoted identifier `«...»` (including qualified `«见道».«道»`)
        if ch == "«":
            start_col = col
            parts: list[str] = []
            while i < n and source[i] == "«":
                end_q = source.find("»", i + 1)
                if end_q == -1:
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_PRECEDENCE,
                        "Unclosed guillemet identifier",
                        span=_tok_span(line, start_col, col + 1, "IDENT", "«"),
                        channel="channel_1",
                        offending_token="«",
                    )
                seg = source[i : end_q + 1]
                _validate_quoted_identifier(seg, line, start_col)
                parts.append(seg)
                col += len(seg)
                i = end_q + 1
                if i < n and source[i] == "." and i + 1 < n and source[i + 1] == "«":
                    parts.append(".")
                    i += 1
                    col += 1
                else:
                    break
            val = "".join(parts)
            tokens.append(Token("IDENT", val, _tok_span(line, start_col, col, "IDENT", val)))
            continue
        # Field projection or enum literal: `.«...»` or `.ident`
        if ch == ".":
            start_col = col
            if i + 1 < n and source[i + 1] == "«":
                end_q = source.find("»", i + 2)
                if end_q == -1:
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_PRECEDENCE,
                        "Unclosed guillemet field projection",
                        span=_tok_span(line, start_col, col + 2, "DOT_FIELD", ".«"),
                        channel="channel_1",
                        offending_token=".«",
                    )
                val = source[i : end_q + 1]
                _validate_quoted_identifier(val[1:], line, start_col + 1)
                col += len(val)
                i = end_q + 1
                tokens.append(Token("DOT_FIELD", val, _tok_span(line, start_col, col, "DOT_FIELD", val)))
                continue
            j = i + 1
            while j < n and _IDENT_CHAR_RE.match(source[j]):
                j += 1
            if j == i + 1:
                raise SurfaceParseError(
                    ir.TAMPER_ENUM_SYNTAX,
                    "Bare '.' without enum tag or field name",
                    span=_tok_span(line, start_col, start_col + 1, "DOT_TAG", "."),
                    channel="channel_4",
                    offending_token=".",
                )
            if source[j:j+1] == "!" and source[j:j+2] != "!=":
                j += 1
            val = source[i:j]
            col += len(val)
            i = j
            tokens.append(Token("DOT_TAG", val, _tok_span(line, start_col, col, "DOT_TAG", val)))
            continue
        # Multi-char operators
        matched_multi = False
        for kind, lit in _MULTI_PUNCT:
            if source.startswith(lit, i):
                tokens.append(Token(kind, lit, _tok_span(line, col, col + len(lit), kind, lit)))
                i += len(lit)
                col += len(lit)
                matched_multi = True
                break
        if matched_multi:
            continue
        # Single-char punctuation
        if ch in _SINGLE_PUNCT:
            kind = _SINGLE_PUNCT[ch]
            tokens.append(Token(kind, ch, _tok_span(line, col, col + 1, kind, ch)))
            i += 1
            col += 1
            continue
        # Integer / rational literal
        if ch.isdigit():
            start_col = col
            j = i
            while j < n and source[j].isdigit():
                j += 1
            if j + 1 < n and source[j] == "/" and source[j + 1].isdigit():
                j += 1
                while j < n and source[j].isdigit():
                    j += 1
            val = source[i:j]
            col += len(val)
            i = j
            tokens.append(Token("NUMBER", val, _tok_span(line, start_col, col, "NUMBER", val)))
            continue
        # Identifier (ASCII, Greek, or Hanzi, including qualified `Mod.decl`)
        if _IDENT_CHAR_RE.match(ch):
            start_col = col
            j = i
            while j < n:
                if _IDENT_CHAR_RE.match(source[j]):
                    j += 1
                elif (
                    source[j] == "."
                    and j + 1 < n
                    and (source[j + 1] == "«" or _IDENT_CHAR_RE.match(source[j + 1]))
                ):
                    if source[j + 1] == "«":
                        # Stop before `.«field»` so field projections stay separate tokens
                        break
                    # Keep module-qualified identifiers like `OperationalSpace.dv_gap_eq_kl`
                    j += 1
                else:
                    break
            if source[j:j+1] == "!" and source[j:j+2] != "!=":
                j += 1
            val = source[i:j]
            col += len(val)
            i = j
            if val == "forall":
                tokens.append(Token("FORALL", val, _tok_span(line, start_col, col, "FORALL", val)))
            elif val == "exists":
                tokens.append(Token("EXISTS", val, _tok_span(line, start_col, col, "EXISTS", val)))
            elif val == "let":
                tokens.append(Token("LET", val, _tok_span(line, start_col, col, "LET", val)))
            elif val == "in":
                tokens.append(Token("IN", val, _tok_span(line, start_col, col, "IN", val)))
            else:
                tokens.append(Token("IDENT", val, _tok_span(line, start_col, col, "IDENT", val)))
            continue
        raise SurfaceParseError(
            ir.COMPILE_ERR_PRECEDENCE,
            f"Unexpected character {ch!r}",
            span=_tok_span(line, col, col + 1, "UNKNOWN", ch),
            channel="channel_2",
            offending_token=ch,
        )
    return tokens


# ---------------------------------------------------------------------------
# Surface AST Dataclasses
# ---------------------------------------------------------------------------


# IR slots without a lossless native surface clause. Keep opaque evidence typed
# through the text codec and let the IR slot walker apply each slot's own role.
_IR_METADATA_KEYS = frozenset("""
    V_set premises conclusion eternal_from_prefix target_stratum monitor_id param_indep_cert val_obj_decls
    unqualified_primitives taint_set reexports dependencies aliases let_aliases bindings
    flat_tables n R P carrier predicates relations fixed_relations ops clocks prop_expr expr env expected_bool scale_sort scale_sort_explicit
    monitor_spec system_id pair_id premise_inventory declared_premises lean_proof_ref
    trajectory twin_trajectory mechanism_hooks target_claim_id payload
    mapping channel_law vsim_spec attached_to left_sys right_sys interchange_proof allowed weights bound_R
    step_rel desugared_sys_id desugared_proc_id is_unbounded_diagonal moves_present
    is_continuous_periphery higher_order_nonmonotone_gfp
""".split())


@dataclass(frozen=True)
class SurfaceDecl:
    kind: str  # sys | pair | map | law | claim | offer | run_monitor | reading | policy
    id: str
    stratum: str
    v_set: tuple[str, ...]
    scale_sort: str | None
    extra_scales: tuple[str, ...]
    map_kind: str | None
    params: tuple[tuple[str, str], ...]
    imports: tuple[str, ...]
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...]
    premises: tuple[dict[str, Any], ...]
    conclusion: dict[str, Any] | None
    allowed_expr: dict[str, Any] | None
    reading_src_span: str | None
    reading_delta_premise: tuple[str, ...]
    reading_role: str | None
    normative_text: str | None
    lean_anchors_forbidden_attempt: tuple[str, ...]
    enums: tuple[str, ...]
    resolved_ref: str | None
    span: SourceSpan
    revocable_proof: str | None = None
    execution_class: str | None = None
    ir_slot_ext: dict[str, Any] | None = None
    map_source: str | None = None
    map_target: str | None = None
    horizon_T: int | None = None
    obs_map_id: str | None = None
    lean_anchors_present: bool = False
    right_cancellative_proof: str | None = None
    ir_metadata: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class SurfaceModule:
    declarations: tuple[SurfaceDecl, ...]
    source_style: str  # "wen" | "ascii" | "mixed"
    query: dict[str, Any] | None = None


SurfaceAST = SurfaceModule


# ---------------------------------------------------------------------------
# Recursive-Descent Surface Parser
# ---------------------------------------------------------------------------


def _check_quantifier_shadowing(
    node: Mapping[str, Any] | None,
    outer_vars: set[str],
    fallback_span: SourceSpan,
) -> None:
    if not isinstance(node, Mapping):
        return
    op = node.get("op")
    if op in {"forall", "exists"}:
        span_d = node.get("_span")
        sp = SourceSpan(**span_d) if isinstance(span_d, dict) else fallback_span
        new_vars = set(outer_vars)
        for v in node.get("vars", ()):
            v_s = str(v)
            if v_s in new_vars:
                var_span = node.get("_var_spans", {}).get(v_s)
                if var_span:
                    sp = SourceSpan(**var_span)
                chan = "channel_4" if v_s in _GREEK_CHANNEL4_NAMES else "channel_3"
                raise SurfaceParseError(
                    ir.COMPILE_ERR_SCOPE_COLLISION,
                    f"PR4 scope collision: quantifier binder {v_s!r} shadows existing binder in scope",
                    span=SourceSpan(
                        sp.line,
                        sp.col,
                        sp.end_col,
                        end_line=sp.end_line,
                        channel=chan,
                        offending_token=v_s,
                        text=v_s,
                    ),
                    channel=chan,
                    offending_token=v_s,
                )
            new_vars.add(v_s)
        _check_quantifier_shadowing(node.get("body"), new_vars, fallback_span)
        return
    for key in ("arg", "left", "right", "conclusion", "body", "target", "allowed"):
        sub = node.get(key)
        if isinstance(sub, Mapping):
            _check_quantifier_shadowing(sub, outer_vars, fallback_span)
    for key in ("premises", "args"):
        seq = node.get(key)
        if isinstance(seq, (list, tuple)):
            for item in seq:
                if isinstance(item, Mapping):
                    _check_quantifier_shadowing(item, outer_vars, fallback_span)


class _SurfaceParser:
    def __init__(self, tokens: Sequence[Token], *, source: str, mode: str = "auto",
                 eof: tuple[int, int] | None = None) -> None:
        self.tokens = list(tokens)
        self.source_lines = source.split("\n")
        self.pos = 0
        self.mode = mode
        self.eof = eof

    def _skip_newlines(self) -> None:
        while self.pos < len(self.tokens) and self.tokens[self.pos].kind == "NEWLINE":
            self.pos += 1

    def peek(self, offset: int = 0) -> Token | None:
        idx = self.pos + offset
        if 0 <= idx < len(self.tokens):
            return self.tokens[idx]
        return None

    def _eof_span(self) -> SourceSpan:
        if self.eof is not None:
            return SourceSpan(self.eof[0], self.eof[1], self.eof[1], offending_token="EOF")
        last = self.tokens[-1].span if self.tokens else SourceSpan(1, 1, 1)
        return SourceSpan(last.end_line or last.line, last.end_col, last.end_col,
                          offending_token="EOF")

    def consume(self, expected: str | None = None) -> Token:
        if self.pos < len(self.tokens) and all(t.kind == "NEWLINE" for t in self.tokens[self.pos:]):
            self.pos = len(self.tokens)
        tok = self.peek()
        if tok is None:
            raise SurfaceParseError(
                ir.COMPILE_ERR_PRECEDENCE,
                f"Unexpected end of file (expected {expected or 'token'})",
                span=self._eof_span(),
            )
        if expected is not None and tok.kind != expected:
            raise SurfaceParseError(
                ir.COMPILE_ERR_PRECEDENCE,
                f"Expected {expected}, got {tok.kind} ({tok.value!r})",
                span=tok.span,
                channel=tok.span.channel,
                offending_token=tok.value,
            )
        self.pos += 1
        return tok

    def parse_module(self) -> SurfaceModule:
        decls: list[SurfaceDecl] = []
        query = None
        saw_wen = False
        saw_ascii = False
        self._skip_newlines()
        while self.pos < len(self.tokens):
            tok = self.peek()
            if tok is None:
                break
            if tok.kind == "IDENT" and tok.value == "ir_query":
                self.consume("IDENT")
                self.consume("EQ")
                token = self.consume("STRING")
                if query is not None:
                    raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Duplicate ir_query", span=token.span)
                query = ir.loads_exact_json(token.value)
                if not isinstance(query, dict):
                    raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Expected query object", span=token.span)
                self._skip_newlines()
                continue
            if tok.kind == "IDENT" and tok.value in KEYWORD_WEN_TO_KIND:
                if self.mode == "ascii":
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_PRECEDENCE,
                        f"Wen keyword {tok.value!r} not allowed in mode='ascii'",
                        span=tok.span,
                        channel="channel_1",
                        offending_token=tok.value,
                    )
                saw_wen = True
            elif tok.kind == "IDENT" and tok.value in KEYWORD_ASCII_TO_KIND:
                if self.mode == "wen":
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_PRECEDENCE,
                        f"ASCII keyword {tok.value!r} not allowed in mode='wen'",
                        span=tok.span,
                        channel="channel_1",
                        offending_token=tok.value,
                    )
                saw_ascii = True
            decls.append(self.parse_decl())
            self._skip_newlines()
        style = "wen" if (saw_wen and not saw_ascii) else ("ascii" if saw_ascii and not saw_wen else "mixed")
        return SurfaceModule(declarations=tuple(decls), source_style=style, query=query)

    def _parse_stratum_tag(self) -> tuple[str, tuple[str, ...]]:
        """Parse `[S1/0ax]`, `[S1/Std3]`, `[S2]`, `[S2@V1,V2]`, `[S3]`, `[U]`."""
        self.consume("LBRACK")
        parts: list[str] = []
        v_set: list[str] = []
        in_v = False
        while True:
            tok = self.peek()
            if tok is None:
                raise SurfaceParseError(ir.COMPILE_ERR_STRATUM, "Unclosed stratum tag `[`", span=self._eof_span())
            if tok.kind == "RBRACK":
                self.consume("RBRACK")
                break
            if tok.kind == "AT":
                self.consume("AT")
                in_v = True
                continue
            if tok.kind == "COMMA":
                self.consume("COMMA")
                continue
            if tok.kind in {"IDENT", "NUMBER"}:
                val = self.consume().value
                if in_v:
                    v_set.append(val)
                else:
                    parts.append(val)
                continue
            raise SurfaceParseError(
                ir.COMPILE_ERR_STRATUM,
                f"Unexpected token {tok.value!r} in stratum tag",
                span=tok.span,
                channel=tok.span.channel,
                offending_token=tok.value,
            )
        raw_stratum = "".join(parts)
        if in_v and raw_stratum == "S2":
            raw_stratum = "S2@V"
        if raw_stratum not in ir.VALID_STRATA:
            raise SurfaceParseError(
                ir.COMPILE_ERR_STRATUM,
                f"Unknown stratum {raw_stratum!r}",
                channel="channel_1",
                offending_token=raw_stratum,
            )
        return raw_stratum, tuple(v_set)

    def _parse_pair_compose_rhs(self) -> dict[str, Any]:
        left_tok = self.consume("IDENT")
        self.consume("TENSOR")
        self.consume("LBRACK")
        allow_expr = self.parse_expr()
        self.consume("RBRACK")
        right_tok = self.consume("IDENT")
        scale_ann: str | None = None
        hi_ann: str | None = None
        hrc = None
        if self.peek() and self.peek().kind == "IDENT" and self.peek().value == "using":
            self.consume("IDENT")
            scale_ann = self.consume("IDENT").value
            if self.peek() and self.peek().kind == "COMMA":
                self.consume("COMMA")
            if self.peek() and self.peek().kind == "IDENT":
                hi_ann = self.consume("IDENT").value
                if self.peek() and self.peek().kind == "COMMA":
                    self.consume("COMMA")
                    hrc = self._consume_clause_ident()
        return {
            "op": "pair_compose",
            "left": left_tok.value,
            "right": right_tok.value,
            "allowed": allow_expr,
            "scale": scale_ann,
            "interchange": hi_ann,
            **({"right_cancellative_proof": hrc} if hrc else {}),
            "_span": left_tok.span.to_dict(),
        }

    def _consume_clause_ident(self):
        name = self.consume("IDENT").value
        while self.peek() and self.peek().kind in {"DOT_FIELD", "DOT_TAG"}:
            name += "." + self.consume().value.lstrip(".")
        return name

    def _parse_revocable_clause(self) -> str:
        start = self.consume("IDENT")
        try:
            self.consume("LBRACK")
            args = [self._consume_clause_ident()]
            for _ in range(3):
                self.consume("COMMA")
                args.append(self._consume_clause_ident())
            self.consume("RBRACK")
            if self.consume("IDENT").value != "by":
                raise ValueError("Missing by")
            proof = self._consume_clause_ident()
        except (ValueError, SurfaceParseError) as exc:
            raise SurfaceParseError(ir.COMPILE_ERR_REVOCABLE,
                                    "Revocable clause requires four arguments and by <proof>",
                                    span=start.span) from exc
        return f"可撤[{', '.join(args)}] by {proof}"

    def _has_revocable_clause(self):
        return (self.peek() and self.peek().value in {"revocable", "可撤"}
                and self.peek(1) and self.peek(1).kind == "LBRACK")

    def _parse_metadata_block(self, stratum, params, seen_binders, shorthand_pair_conc):
        # Optional metadata block `{ key = val; ... }`
        scale_sort: str | None = None
        extra_scales: list[str] = []
        imports: list[str] = []
        let_aliases: list[tuple[str, str, tuple[str, ...]]] = []
        allowed_expr: dict[str, Any] | None = (
            shorthand_pair_conc["allowed"] if shorthand_pair_conc is not None else None
        )
        reading_src_span: str | None = None
        reading_delta_premise: list[str] = []
        reading_role: str | None = None
        normative_text: str | None = None
        lean_anchors_attempt: list[str] = []
        lean_anchors_present = False
        right_cancellative_proof = None
        enums: list[str] = []
        resolved_ref: str | None = None
        revocable_proof: str | None = None
        execution_class: str | None = None
        map_source: str | None = None
        map_target: str | None = None
        horizon_t: int | None = None
        obs_map_id: str | None = None
        ir_slot_ext: dict[str, Any] | None = None
        ir_metadata = {}

        if self.peek() and self.peek().kind == "LBRACE":
            self.consume("LBRACE")
            self._skip_newlines()
            while self.peek() and self.peek().kind != "RBRACE":
                key_tok = self.consume("LET" if self.peek().kind == "LET" else "IDENT")
                if self.peek() and self.peek().kind in {"EQ", "COLON", "ASSIGN"}:
                    self.consume()
                k = key_tok.value
                if k in {"scale", "scale_sort"}:
                    val_tok = self.consume("IDENT")
                    try:
                        ir.validate_scale_sort(val_tok.value)
                    except ValueError as exc:
                        raise SurfaceParseError(ir.COMPILE_ERR_SCALE_AMBIGUITY,
                                                str(exc), span=val_tok.span) from exc
                    scale_sort = val_tok.value
                elif k == "extra_scales":
                    for sc_name in self._parse_ident_list():
                        try:
                            ir.validate_scale_sort(sc_name, "extra_scales")
                        except ValueError as exc:
                            raise SurfaceParseError(
                                ir.COMPILE_ERR_SCALE_AMBIGUITY,
                                str(exc),
                                span=key_tok.span,
                            ) from exc
                        extra_scales.append(sc_name)
                elif k == "imports":
                    imports.extend(self._parse_ident_list())
                elif k == "enums":
                    enums.extend(self._parse_enum_list())
                elif k == "allowed":
                    allowed_expr = self.parse_expr()
                elif k == "src_span":
                    reading_src_span = self.consume("STRING").value
                elif k == "delta_premise":
                    reading_delta_premise.extend(self._parse_string_or_ident_list())
                elif k == "role":
                    reading_role = self.consume("IDENT").value
                elif k == "text":
                    normative_text = self.consume("STRING").value
                elif k in {"right_cancellative_proof", "hRC"}:
                    right_cancellative_proof = self._consume_clause_ident()
                elif k == "lean_anchors":
                    lean_anchors_present = True
                    lean_anchors_attempt.extend(self._parse_string_or_ident_list())
                elif k == "ref":
                    resolved_ref = self._consume_clause_ident()
                elif k in {"revocable", "revocable_proof", "proof", "可撤"}:
                    if revocable_proof is not None:
                        raise SurfaceParseError(ir.COMPILE_ERR_REVOCABLE, "Duplicate revocability proof", span=key_tok.span)
                    if self.peek() and self.peek().kind == "STRING":
                        revocable_proof = self.consume("STRING").value
                    else:
                        revocable_proof = self._consume_clause_ident()
                elif k == "execution_class":
                    ec_tok = self.consume("STRING") if (self.peek() and self.peek().kind == "STRING") else self.consume("IDENT")
                    if ec_tok.value not in VALID_EXECUTION_CLASSES:
                        raise SurfaceParseError(
                            ir.COMPILE_ERR_STRATUM,
                            f"Unknown execution_class {ec_tok.value!r}",
                            span=ec_tok.span,
                            channel="channel_1",
                            offending_token=ec_tok.value,
                        )
                    execution_class = ec_tok.value
                elif k in {"ir_slot_ext", "ir_metadata"}:
                    token = self.consume("STRING")
                    extension = ir.loads_exact_json(token.value)
                    if not isinstance(extension, dict):
                        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Expected extension object", span=token.span)
                    if k == "ir_metadata":
                        if extension.keys() - _IR_METADATA_KEYS:
                            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Unknown IR metadata slot", span=token.span)
                        ir_metadata.update(extension)
                    else:
                        ir_slot_ext = {**(ir_slot_ext or {}), **extension}
                elif k == "source":
                    map_source = self._consume_clause_ident()
                elif k == "target":
                    map_target = self._consume_clause_ident()
                elif k == "obs_map":
                    obs_map_id = self._consume_clause_ident()
                elif k == "horizon_T":
                    h_tok = self.consume("NUMBER")
                    try:
                        horizon_t = int(h_tok.value, 10)
                    except ValueError as exc:
                        raise SurfaceParseError(
                            ir.COMPILE_ERR_PRECEDENCE,
                            f"horizon_T requires a non-negative integer, got {h_tok.value!r}",
                            span=h_tok.span,
                            channel="channel_4",
                            offending_token=h_tok.value,
                        ) from exc
                elif k == "let":
                    alias_name = self.consume("IDENT").value
                    self.consume("ASSIGN")
                    alias_ref = _fmt_expr(self.parse_expr(), "ascii")
                    alias_v: tuple[str, ...] = ()
                    if self.peek() and self.peek().kind == "AT":
                        self.consume("AT")
                        alias_v = tuple(self._parse_ident_list())
                    let_aliases.append((alias_name, alias_ref, alias_v))
                elif k in {"型", "type"}:
                    if self.peek() and self.peek().kind == "LBRACK":
                        value = self._parse_string_or_ident_list()
                        if stratum in ir.S1_STRATA and any(
                            name.strip("«»") in ir.FORBIDDEN_S1_PRIMITIVES for name in value
                        ):
                            raise SurfaceParseError(ir.COMPILE_ERR_SMUGGLE, "Forbidden S1 type", span=key_tok.span)
                        _validate_lean_type_fragment(value, span=key_tok.span)
                    if ir_slot_ext is None:
                        ir_slot_ext = {}
                    ir_slot_ext[k] = self._parse_type_text()
                elif k == "bind":
                    b_sym = self.consume("IDENT")
                    self.consume("COLON")
                    b_tgt = self._parse_type_text()
                    if b_sym.value in seen_binders:
                        chan = "channel_4" if b_sym.value in _GREEK_CHANNEL4_NAMES else "channel_3"
                        raise SurfaceParseError(
                            ir.COMPILE_ERR_SCOPE_COLLISION,
                            f"PR4 scope collision: duplicate binder {b_sym.value!r} in same scope",
                            span=b_sym.span,
                            channel=chan,
                            offending_token=b_sym.value,
                        )
                    seen_binders[b_sym.value] = b_tgt
                    params.append((b_sym.value, b_tgt))
                else:
                    # Open metadata extension field: capture cleanly in ir_slot_ext
                    if ir_slot_ext is None:
                        ir_slot_ext = {}
                    if self.peek() and self.peek().kind == "STRING":
                        ir_slot_ext[k] = self.consume("STRING").value
                    elif self.peek() and self.peek().kind == "LBRACK":
                        ir_slot_ext[k] = self._parse_string_or_ident_list()
                    else:
                        ir_slot_ext[k] = self.parse_expr()
                while self.peek() and self.peek().kind in {"SEMI", "COMMA", "NEWLINE"}:
                    self.consume()
            self.consume("RBRACE")

        return dict(
            scale_sort=scale_sort,
            extra_scales=tuple(extra_scales),
            imports=tuple(imports),
            reading_src_span=reading_src_span,
            reading_delta_premise=tuple(reading_delta_premise),
            reading_role=reading_role,
            normative_text=normative_text,
            lean_anchors_forbidden_attempt=tuple(lean_anchors_attempt),
            enums=tuple(enums),
            resolved_ref=resolved_ref,
            execution_class=execution_class,
            ir_slot_ext=ir_slot_ext, ir_metadata=ir_metadata,
            map_source=map_source,
            map_target=map_target,
            horizon_T=horizon_t,
            obs_map_id=obs_map_id,
            let_aliases=let_aliases, allowed_expr=allowed_expr, revocable_proof=revocable_proof,
            lean_anchors_present=lean_anchors_present, right_cancellative_proof=right_cancellative_proof,
        )

    def parse_decl(self) -> SurfaceDecl:
        kw = self.consume("IDENT")
        start_span = kw.span
        kind = KEYWORD_WEN_TO_KIND.get(kw.value) or KEYWORD_ASCII_TO_KIND.get(kw.value)
        if kind is None:
            raise SurfaceParseError(
                ir.COMPILE_ERR_PRECEDENCE,
                f"Expected construct keyword (系/耦/映/律/测/愿/行/读/策 or ASCII), got {kw.value!r}",
                span=kw.span,
                channel="channel_1",
                offending_token=kw.value,
            )

        # Support `行(监)` syntax
        if kw.value == "行" and self.peek() and self.peek().kind == "LPAREN":
            self.consume("LPAREN")
            inner = self.consume("IDENT")
            if inner.value != "监":
                raise SurfaceParseError(
                    ir.COMPILE_ERR_PRECEDENCE,
                    f"Expected `行(监)`, got `行({inner.value})`",
                    span=inner.span,
                    channel="channel_1",
                    offending_token=inner.value,
                )
            self.consume("RPAREN")

        # Optional map kind `映[obs]` / `map[chan]`
        map_kind: str | None = None
        if kind == "map" and self.peek() and self.peek().kind == "LBRACK":
            self.consume("LBRACK")
            mk_tok = self.consume("IDENT")
            self.consume("RBRACK")
            map_kind = MAP_KIND_WEN_TO_CANON.get(mk_tok.value)
            if map_kind is None:
                raise SurfaceParseError(
                    ir.COMPILE_ERR_PRECEDENCE,
                    f"Unknown map_kind {mk_tok.value!r}",
                    span=mk_tok.span,
                    channel="channel_1",
                    offending_token=mk_tok.value,
                )

        # Support shorthand `耦 D1 ⊗[Allow] D2` as well as `耦 D12 := D1 ⊗[Allow] D2`
        shorthand_pair_conc: dict[str, Any] | None = None
        if kind == "pair" and self.peek() and self.peek().kind == "IDENT" and self.peek(1) and self.peek(1).kind == "TENSOR":
            shorthand_pair_conc = self._parse_pair_compose_rhs()
            decl_id = f"{shorthand_pair_conc['left']}_{shorthand_pair_conc['right']}"
        else:
            # Declaration identifier (Channel 1 keyword allowed in binder position for `映[obs] obs`!)
            decl_id = self._consume_clause_ident()

        # Optional stratum tag `[S1/0ax]` / `[S2@V]` / `[S3]` / `[U]`
        default_stratum = {"offer": "S3", "reading": "U", "claim": "S2", "run_monitor": "S2"}.get(kind, "S1/0ax")
        stratum = default_stratum
        v_set: tuple[str, ...] = ()
        if self.peek() and self.peek().kind == "LBRACK":
            nxt = self.peek(1)
            if nxt and nxt.kind == "IDENT" and (nxt.value.startswith("S1") or nxt.value in {"S2", "S3", "U"}):
                stratum, v_set = self._parse_stratum_tag_flex()

        # Optional parameter telescope `(x : T, ...)`
        params: list[tuple[str, str]] = []
        seen_binders: dict[str, str] = {}
        while self.peek() and self.peek().kind == "LPAREN":
            self.consume("LPAREN")
            while self.peek() and self.peek().kind != "RPAREN":
                p_tok = self.consume("IDENT")
                p_type = "Any"
                if self.peek() and self.peek().kind == "COLON":
                    self.consume("COLON")
                    p_type = self._parse_type_text()
                if p_tok.value in seen_binders:
                    chan = "channel_4" if p_tok.value in _GREEK_CHANNEL4_NAMES else "channel_3"
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_SCOPE_COLLISION,
                        f"PR4 scope collision: duplicate binder {p_tok.value!r} in same scope",
                        span=p_tok.span,
                        channel=chan,
                        offending_token=p_tok.value,
                    )
                seen_binders[p_tok.value] = p_type
                params.append((p_tok.value, p_type))
                if self.peek() and self.peek().kind in {"COMMA", "SEMI"}:
                    self.consume()
            self.consume("RPAREN")

        handoff = kind == "map" and map_kind == "handoff"
        leading_proof = self._parse_revocable_clause() if handoff and self._has_revocable_clause() else None
        if leading_proof:
            self._skip_newlines()
        metadata = self._parse_metadata_block(stratum, params, seen_binders, shorthand_pair_conc)
        let_aliases = metadata.pop("let_aliases")
        allowed_expr = metadata.pop("allowed_expr")
        revocable_proof = metadata.pop("revocable_proof")
        if leading_proof and revocable_proof:
            raise SurfaceParseError(ir.COMPILE_ERR_REVOCABLE, "Duplicate revocability proof", span=start_span)
        revocable_proof = leading_proof or revocable_proof
        if handoff and self._has_revocable_clause():
            if revocable_proof:
                raise SurfaceParseError(ir.COMPILE_ERR_REVOCABLE, "Duplicate revocability proof", span=start_span)
            revocable_proof = self._parse_revocable_clause()
            self._skip_newlines()

        # Optional `:= <expr>` body (including `前[H1; H2] ⊩ (C)`, `D1 ⊗[Allow] D2`, or `let ... in ...`)
        premises: list[dict[str, Any]] = []
        conclusion: dict[str, Any] | None = shorthand_pair_conc
        if self.peek() and self.peek().kind in {"ASSIGN", "COLON"}:
            self.consume()
            while self.peek() and self.peek().kind == "LET":
                self.consume("LET")
                alias_name = self.consume("IDENT").value
                self.consume("ASSIGN")
                alias_ref = _fmt_expr(self.parse_expr(), "ascii")
                alias_v = ()
                if self.peek() and self.peek().kind == "AT":
                    self.consume("AT")
                    alias_v = tuple(self._parse_ident_list())
                self.consume("IN")
                let_aliases.append((alias_name, alias_ref, alias_v))
            if kind == "pair" and self.peek() and self.peek().kind == "IDENT" and self.peek(1) and self.peek(1).kind == "TENSOR":
                conclusion = self._parse_pair_compose_rhs()
                if allowed_expr is None:
                    allowed_expr = conclusion["allowed"]
            else:
                starts_with_lparen = bool(self.peek() and self.peek().kind == "LPAREN")
                body_expr = self.parse_expr()
                if not starts_with_lparen and body_expr.get("op") == "pre_imp":
                    premises = list(body_expr["premises"])
                    conclusion = body_expr["conclusion"]
                else:
                    conclusion = body_expr
        elif self.peek() and self.peek().kind == "STRING" and kind == "offer":
            metadata["normative_text"] = self.consume("STRING").value

        # Optional `revocable[P, Q, s0, c0] (by pf)?` clause on `映[撤]`
        if handoff and self._has_revocable_clause():
            if revocable_proof:
                raise SurfaceParseError(ir.COMPILE_ERR_REVOCABLE, "Duplicate revocability proof", span=start_span)
            revocable_proof = self._parse_revocable_clause()
            self._skip_newlines()

        # Optional trailing `;`
        if self.peek() and self.peek().kind == "SEMI":
            self.consume("SEMI")

        outer_vars = set(seen_binders.keys())
        for p_expr in premises:
            _check_quantifier_shadowing(p_expr, outer_vars, start_span)
        _check_quantifier_shadowing(conclusion, outer_vars, start_span)
        _check_quantifier_shadowing(allowed_expr, outer_vars, start_span)

        if conclusion and conclusion.get("right_cancellative_proof"):
            proof = conclusion["right_cancellative_proof"]
            if metadata["right_cancellative_proof"] not in (None, proof):
                raise SurfaceParseError(ir.COMPILE_ERR_SCOPE_COLLISION, "Conflicting right-cancellative proofs", span=start_span)
            metadata["right_cancellative_proof"] = proof

        return SurfaceDecl(
            kind=kind,
            id=decl_id,
            stratum=stratum,
            v_set=v_set,
            map_kind=map_kind,
            params=tuple(params),
            let_aliases=tuple(let_aliases),
            premises=tuple(premises),
            conclusion=conclusion,
            allowed_expr=allowed_expr,
            span=start_span,
            revocable_proof=revocable_proof,
            **metadata,
        )

    def _parse_stratum_tag_flex(self) -> tuple[str, tuple[str, ...]]:
        """Parse `[S1/0ax]`, `[S1/Std3]`, `[S1]`, `[S2]`, `[S2@V]`, `[S2@V1,V2]`, `[S3]`, `[U]`."""
        open_tok = self.consume("LBRACK")
        base_tok = self.consume("IDENT")
        stratum = base_tok.value
        v_set: list[str] = []
        if self.peek() and self.peek().kind == "AT":
            self.consume("AT")
            if self.peek() and self.peek().kind != "RBRACK":
                v_set.append(self._consume_clause_ident())
                while self.peek() and self.peek().kind == "COMMA":
                    self.consume("COMMA")
                    v_set.append(self._consume_clause_ident())
            stratum = "S2@V" if stratum == "S2" else f"{stratum}@{','.join(v_set)}"
        self.consume("RBRACK")
        stratum_norm = {"S1_0ax": "S1/0ax", "S1_Std3": "S1/Std3"}.get(stratum, stratum)
        if stratum_norm not in ir.VALID_STRATA:
            raise SurfaceParseError(
                ir.COMPILE_ERR_STRATUM,
                f"Unknown stratum {stratum!r}",
                span=open_tok.span,
                channel="channel_1",
                offending_token=stratum,
            )
        return stratum_norm, tuple(v_set)

    def _parse_type_text(self) -> str:
        first = self.peek()
        if first is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Missing Lean type", span=self._eof_span())
        start = self.pos
        depth = 0
        while (tok := self.peek()) is not None:
            if depth == 0 and tok.kind in {"RPAREN", "COMMA", "SEMI", "RBRACE", "NEWLINE"}:
                break
            if tok.kind in {"LPAREN", "LBRACK"}:
                depth += 1
            elif tok.kind in {"RPAREN", "RBRACK"}:
                depth -= 1
            self.consume()
        end = self.peek().span if self.peek() else self._eof_span()
        if end.line != first.span.line:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Multiline Lean type", span=first.span)
        line = self.source_lines[first.span.line - 1]
        if first.kind == "STRING" and self.pos == start + 1:
            if line[first.span.end_col - 1:end.col - 1].strip(" "):
                raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Unexpected text after type", span=first.span)
            text = first.value
        else:
            text = line[first.span.col - 1:end.col - 1]
        return _validate_lean_type_fragment(text, span=first.span)

    def _parse_ident_list(self) -> list[str]:
        items: list[str] = []
        if self.peek() and self.peek().kind == "LBRACK":
            self.consume("LBRACK")
            while self.peek() and self.peek().kind != "RBRACK":
                items.append(self._consume_clause_ident())
                if self.peek() and self.peek().kind in {"COMMA", "SEMI"}:
                    self.consume()
            self.consume("RBRACK")
        else:
            items.append(self._consume_clause_ident())
        return items

    def _parse_enum_list(self) -> list[str]:
        items: list[str] = []
        self.consume("LBRACK")
        while self.peek() and self.peek().kind != "RBRACK":
            tok = self.peek()
            if tok is None:
                break
            if tok.kind == "DOT_TAG":
                val = self.consume("DOT_TAG").value
                bare = val[1:]
                if bare in ir.SURFACE_CONSTRUCT_KEYWORDS:
                    raise SurfaceParseError(
                        ir.TAMPER_ENUM_SYNTAX,
                        f"Enum literal {val!r} collides with Channel 1 keyword",
                        span=tok.span,
                        channel="channel_4",
                        offending_token=val,
                    )
                items.append(val)
            else:
                bad = self.consume()
                raise SurfaceParseError(
                    ir.TAMPER_ENUM_SYNTAX,
                    f"Enum literal {bad.value!r} must carry dot prefix `.tag`",
                    span=bad.span,
                    channel="channel_4",
                    offending_token=bad.value,
                )
            if self.peek() and self.peek().kind in {"COMMA", "SEMI"}:
                self.consume()
        self.consume("RBRACK")
        return items

    def _parse_string_or_ident_list(self) -> list[str]:
        items: list[str] = []
        if self.peek() and self.peek().kind == "LBRACK":
            self.consume("LBRACK")
            while self.peek() and self.peek().kind != "RBRACK":
                tok = self.peek()
                if tok and tok.kind == "STRING":
                    items.append(self.consume("STRING").value)
                else:
                    items.append(self._consume_clause_ident())
                if self.peek() and self.peek().kind in {"COMMA", "SEMI"}:
                    self.consume()
            self.consume("RBRACK")
        elif self.peek() and self.peek().kind == "STRING":
            items.append(self.consume("STRING").value)
        else:
            items.append(self._consume_clause_ident())
        return items

    # --- Expression Grammar (PR1 precedence: pre_imp (10) < iff (20) < imp (25) < or (30) < and (35) < cmp (40) < add (50) < mul (55) < not (60)) ---

    def parse_expr(self) -> dict[str, Any]:
        return self.parse_pre()

    def parse_pre(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok.kind == "IDENT" and tok.value in {"前", "pre"} and self.peek(1) and self.peek(1).kind == "LBRACK":
            pre_tok = self.consume("IDENT")
            self.consume("LBRACK")
            premises: list[dict[str, Any]] = []
            if self.peek() and self.peek().kind != "RBRACK":
                premises.append(self.parse_pre())
                while self.peek() and self.peek().kind == "SEMI":
                    self.consume("SEMI")
                    if self.peek() and self.peek().kind == "RBRACK":
                        break
                    premises.append(self.parse_pre())
            self.consume("RBRACK")
            self.consume("TURNSTILE")
            conc = self.parse_pre()
            return {"op": "pre_imp", "premises": premises, "conclusion": conc, "_span": pre_tok.span.to_dict()}
        return self.parse_iff()

    def parse_iff(self) -> dict[str, Any]:
        left = self.parse_imp()
        while self.peek() and self.peek().kind == "IFF":
            self.consume("IFF")
            right = self.parse_imp()
            left = {"op": "iff", "left": left, "right": right}
        return left

    def parse_imp(self) -> dict[str, Any]:
        left = self.parse_or()
        if self.peek() and self.peek().kind == "IMP":
            self.consume("IMP")
            right = self.parse_imp()
            return {"op": "imp", "left": left, "right": right}
        return left

    def parse_or(self) -> dict[str, Any]:
        left = self.parse_and()
        while self.peek() and self.peek().kind == "OR":
            self.consume("OR")
            right = self.parse_and()
            left = {"op": "or", "left": left, "right": right}
        return left

    def parse_and(self) -> dict[str, Any]:
        left = self.parse_cmp()
        while self.peek() and self.peek().kind == "AND":
            self.consume("AND")
            right = self.parse_cmp()
            left = {"op": "and", "left": left, "right": right}
        return left

    def parse_cmp(self) -> dict[str, Any]:
        left = self.parse_add()
        tok = self.peek()
        if tok is not None and tok.kind in {"LE", "LT", "GE", "GT", "EQ", "NE"}:
            op_tok = self.consume()
            scale_ann: str | None = None
            if self.peek() and self.peek().kind == "LBRACK":
                self.consume("LBRACK")
                scale_ann = self.consume("IDENT").value
                self.consume("RBRACK")
            right = self.parse_add()
            op_name = {"LE": "le", "LT": "lt", "GE": "ge", "GT": "gt", "EQ": "eq", "NE": "ne"}[op_tok.kind]
            node: dict[str, Any] = {"op": op_name, "left": left, "right": right, "_span": op_tok.span.to_dict()}
            if scale_ann is not None:
                node["scale"] = scale_ann
            return node
        return left

    def parse_add(self) -> dict[str, Any]:
        left = self.parse_mul()
        while self.peek() and self.peek().kind in {"PLUS", "MINUS"}:
            op_tok = self.consume()
            scale_ann: str | None = None
            if op_tok.kind == "PLUS" and self.peek() and self.peek().kind == "LBRACK":
                self.consume("LBRACK")
                scale_ann = self.consume("IDENT").value
                self.consume("RBRACK")
            right = self.parse_mul()
            op_name = "add" if op_tok.kind == "PLUS" else "sub"
            node: dict[str, Any] = {"op": op_name, "left": left, "right": right, "_span": op_tok.span.to_dict()}
            if scale_ann is not None:
                node["scale"] = scale_ann
            left = node
        return left

    def parse_mul(self) -> dict[str, Any]:
        left = self.parse_unary()
        while self.peek() and self.peek().kind in {"MUL", "DIV"}:
            op_tok = self.consume()
            right = self.parse_unary()
            op_name = "mul" if op_tok.kind == "MUL" else "div"
            left = {"op": op_name, "left": left, "right": right, "_span": op_tok.span.to_dict()}
        return left

    def parse_unary(self) -> dict[str, Any]:
        if self.pos < len(self.tokens) and all(t.kind == "NEWLINE" for t in self.tokens[self.pos:]):
            self.pos = len(self.tokens)
        tok = self.peek()
        if tok is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Expected expression", span=self._eof_span())
        if tok.kind == "NOT":
            self.consume("NOT")
            return {"op": "not", "arg": self.parse_unary()}
        if tok.kind == "MINUS":
            m_tok = self.consume("MINUS")
            nxt = self.peek()
            if nxt is not None and nxt.kind == "NUMBER":
                if nxt.value == "0" and self.peek(1) and self.peek(1).kind == "LBRACK":
                    return {
                        "op": "sub",
                        "left": {"op": "zero", "_span": m_tok.span.to_dict()},
                        "right": self.parse_primary(),
                        "_span": m_tok.span.to_dict(),
                    }
                num_tok = self.consume("NUMBER")
                span = SourceSpan(
                    line=m_tok.span.line,
                    col=m_tok.span.col,
                    end_col=num_tok.span.end_col,
                    end_line=num_tok.span.end_line,
                    channel=num_tok.span.channel,
                    offending_token=f"-{num_tok.value}",
                    text=f"-{num_tok.value}",
                )
                return {"op": "num", "value": f"-{num_tok.value}", "_span": span.to_dict()}
            return {
                "op": "sub",
                "left": {"op": "num", "value": "0", "_span": m_tok.span.to_dict()},
                "right": self.parse_unary(),
                "_span": m_tok.span.to_dict(),
            }
        if tok.kind in {"FORALL", "EXISTS"}:
            q_tok = self.consume()
            vars_bound: list[str] = []
            var_types: dict[str, str] = {}
            var_spans: dict[str, Any] = {}
            while self.peek() and self.peek().kind == "LPAREN":
                self.consume("LPAREN")
                binder = self.consume("IDENT")
                vars_bound.append(binder.value)
                var_spans[binder.value] = binder.span.to_dict()
                if self.peek() and self.peek().kind == "COLON":
                    self.consume("COLON")
                    var_types[binder.value] = self._parse_type_text()
                self.consume("RPAREN")
            grouped = bool(vars_bound)
            if grouped:
                self.consume("COMMA")
            while not grouped:
                if not self.peek() or self.peek().kind != "IDENT":
                    break
                var_tok = self.consume("IDENT")
                vars_bound.append(var_tok.value)
                var_spans[var_tok.value] = var_tok.span.to_dict()
                if self.peek() and self.peek().kind == "COLON":
                    self.consume("COLON")
                    binder_type = self._parse_type_text()
                    var_types.update({v: binder_type for v in vars_bound})
                    if self.peek() and self.peek().kind == "COMMA":
                        self.consume("COMMA")
                    break
                if self.peek() and self.peek().kind == "COMMA":
                    self.consume("COMMA")
                    break
            body = self.parse_pre()
            return {
                "op": "forall" if q_tok.kind == "FORALL" else "exists",
                "vars": vars_bound,
                "var_types": var_types,
                "_var_spans": var_spans,
                "body": body,
                "_span": q_tok.span.to_dict(),
            }
        return self.parse_primary()

    def parse_primary(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Expected primary expression", span=self._eof_span())
        if tok.kind == "LPAREN":
            self.consume("LPAREN")
            inner = self.parse_pre()
            self.consume("RPAREN")
            node = inner
        elif tok.kind == "BOOL_LITERAL":
            node = {"op": "bool", "value": self.consume().value == "⊤"}
        elif tok.kind == "NUMBER":
            num_tok = self.consume("NUMBER")
            scale_ann: str | None = None
            if num_tok.value == "0" and self.peek() and self.peek().kind == "LBRACK":
                self.consume("LBRACK")
                scale_ann = self.consume("IDENT").value
                self.consume("RBRACK")
                node = {"op": "zero", "scale": scale_ann, "_span": num_tok.span.to_dict()}
            else:
                node = {"op": "num", "value": num_tok.value, "_span": num_tok.span.to_dict()}
        elif tok.kind == "DOT_TAG":
            dt = self.consume("DOT_TAG")
            node = {"op": "enum", "tag": dt.value, "_span": dt.span.to_dict()}
        elif tok.kind == "IDENT":
            id_tok = self.consume("IDENT")
            raw_name = id_tok.value
            # Domain operator with bracketed index: `同[R] u1 u2`, `界同[L] s t`, `拟确[L, q]`, `通[q, L] -> (L, q)`, `□[R] P`, `零[M]`
            if raw_name in DOMAIN_OP_TO_CANON and self.peek() and self.peek().kind == "LBRACK":
                canon_op = DOMAIN_OP_TO_CANON[raw_name]
                self.consume("LBRACK")
                indices: list[str] = []
                named = None
                if self.peek() and self.peek().kind == "STRING":
                    token = self.consume("STRING")
                    named = ir.loads_exact_json(token.value)
                    if not isinstance(named, dict) or {"op", "canon_op", "indices", "args"} & named.keys():
                        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Invalid named operator fields", span=token.span)
                    if self.peek() and self.peek().kind == "SEMI":
                        self.consume("SEMI")
                while self.peek() and self.peek().kind != "RBRACK":
                    indices.append(self._consume_clause_ident())
                    if self.peek() and self.peek().kind == "COMMA":
                        self.consume("COMMA")
                self.consume("RBRACK")
                # Bug 1 (`通[q, L]`): legacy `通[q, L]` swaps `(q, L) -> (L, q)` to canonical `拟确[L, q]`
                if raw_name == "通" and len(indices) == 2:
                    indices = [indices[1], indices[0]]
                args: list[dict[str, Any]] = []
                if canon_op in {"agree", "ctx_eq"} and self.peek() and self.peek().kind == "LPAREN":
                    self.consume("LPAREN")
                    args.append(self.parse_expr())
                    while self.peek() and self.peek().kind == "COMMA":
                        self.consume("COMMA")
                        args.append(self.parse_expr())
                    self.consume("RPAREN")
                while self.peek() and self.peek().kind in {"IDENT", "NUMBER", "DOT_TAG", "LPAREN", "MINUS"}:
                    if self.peek().kind == "MINUS":
                        m_tok = self.peek()
                        a_tok = self.peek(1)
                        attached = a_tok is not None and m_tok.span.end_col == a_tok.span.col
                        if (canon_op == "zero"
                                or (canon_op in {"agree", "ctx_eq"} and len(args) >= 2)
                                or (len(args) >= 1 and not attached)):
                            break
                    nxt = self.peek()
                    if nxt and nxt.kind == "IDENT" and (nxt.value in KEYWORD_WEN_TO_KIND or nxt.value in KEYWORD_ASCII_TO_KIND):
                        break
                    if nxt and nxt.kind == "IDENT" and nxt.value in {"前", "pre"} and self.peek(1) and self.peek(1).kind == "LBRACK":
                        break
                    if nxt and nxt.kind == "IDENT" and nxt.value in {"revocable", "可撤", "using"}:
                        break
                    args.append(self._parse_atom_arg())
                node = {
                    "op": "domain_op",
                    "canon_op": canon_op,
                    "raw_op": raw_name,
                    **({"ir_fields": named} if named is not None else {}),
                    "indices": indices,
                    "args": args,
                    "_span": id_tok.span.to_dict(),
                }
                if canon_op == "zero":
                    if len(indices) != 1 or args:
                        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "zero requires one scale", span=id_tok.span)
                    node = {"op": "zero", "scale": indices[0], "_span": id_tok.span.to_dict()}
            elif self.peek() and self.peek().kind == "LPAREN":
                self.consume("LPAREN")
                call_args: list[dict[str, Any]] = []
                while self.peek() and self.peek().kind != "RPAREN":
                    call_args.append(self.parse_expr())
                    if self.peek() and self.peek().kind == "COMMA":
                        self.consume("COMMA")
                self.consume("RPAREN")
                node = {"op": "call", "name": raw_name, "args": call_args, "_span": id_tok.span.to_dict()}
            else:
                node = {"op": "ident", "name": raw_name, "_span": id_tok.span.to_dict()}
        else:
            raise SurfaceParseError(
                ir.COMPILE_ERR_PRECEDENCE,
                f"Unexpected token {tok.kind} ({tok.value!r}) in expression",
                span=tok.span,
                channel=tok.span.channel,
                offending_token=tok.value,
            )

        # Postfix field projections: `x.«映»`, `x.«行»`, `ρ.mat`
        while self.peek() and self.peek().kind in {"DOT_FIELD", "DOT_TAG"}:
            proj = self.consume()
            node = {"op": "field", "target": node, "field": proj.value[1:], "_span": proj.span.to_dict()}
        return node

    def _parse_atom_arg(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Expected argument", span=self._eof_span())
        if tok.kind == "LPAREN":
            self.consume("LPAREN")
            inner = self.parse_expr()
            self.consume("RPAREN")
            return inner
        if tok.kind == "NUMBER":
            t = self.consume("NUMBER")
            return {"op": "num", "value": t.value, "_span": t.span.to_dict()}
        if tok.kind == "MINUS":
            return self.parse_unary()
        if tok.kind == "DOT_TAG":
            t = self.consume("DOT_TAG")
            return {"op": "enum", "tag": t.value, "_span": t.span.to_dict()}
        t = self.consume("IDENT")
        node: dict[str, Any] = {"op": "ident", "name": t.value, "_span": t.span.to_dict()}
        while self.peek() and self.peek().kind in {"DOT_FIELD", "DOT_TAG"}:
            proj = self.consume()
            node = {"op": "field", "target": node, "field": proj.value[1:], "_span": proj.span.to_dict()}
        return node


def _preprocess_stratum_slashes(source: str) -> str:
    """Normalize `[S1/0ax]` and `[S1/Std3]` outside strings so `/` stays unambiguous."""
    out: list[str] = []
    i = 0
    n = len(source)
    in_str = False
    while i < n:
        ch = source[i]
        if in_str and ch == "\\" and i + 1 < n:
            out.extend(source[i:i + 2])
            i += 2
            continue
        if ch == '"':
            in_str = not in_str
            out.append(ch)
            i += 1
            continue
        if not in_str and source.startswith("[S1/0ax]", i):
            out.append("[S1_0ax]")
            i += len("[S1/0ax]")
            continue
        if not in_str and source.startswith("[S1/Std3]", i):
            out.append("[S1_Std3]")
            i += len("[S1/Std3]")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def parse_surface(
    source: str,
    mode: str = "auto",
    manifest: OpenIdentifierManifest | None = None,
) -> SurfaceModule:
    """Parse four-channel Wen or EN ASCII surface text into a typed SurfaceModule AST."""
    if mode not in {"auto", "wen", "ascii"}:
        raise SurfaceParseError(
            ir.COMPILE_ERR_PRECEDENCE,
            f"Invalid parse_surface mode {mode!r}; expected 'auto', 'wen', or 'ascii'",
            channel="channel_1",
            offending_token=str(mode),
        )
    _ = manifest  # Optional manifest accepted for signature compatibility; open IDs resolve in resolve_surface.
    normalized = _preprocess_stratum_slashes(source)
    tokens = tokenize_surface(normalized)
    eof_source = source.replace("\r\n", "\n").replace("\r", "\n")
    eof = (eof_source.count("\n") + 1, len(eof_source.rsplit("\n", 1)[-1]) + 1)
    return _SurfaceParser(tokens, source=normalized, mode=mode, eof=eof).parse_module()


def detect_surface_input(text: str) -> bool:
    """Return True if `text` is non-JSON four-channel surface input rather than a JSON bundle."""
    stripped = text.lstrip("\ufeff \t\r\n")
    if not stripped or stripped[0] in {"{", "["}:
        return False
    # Strip line comments (`-- ...` or `# ...`) before checking head tokens
    meaningful_lines: list[str] = []
    for raw_line in stripped.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("--") or line.startswith("#"):
            continue
        meaningful_lines.append(line)
    if not meaningful_lines:
        return False
    first = meaningful_lines[0]
    first_head = re.split(r"[\s(\[\{:]+", first, maxsplit=1)[0]
    if first_head == "ir_query" or first_head in KEYWORD_WEN_TO_KIND or first_head in KEYWORD_ASCII_TO_KIND:
        return True
    if first_head in {"前", "pre"} or "⊩" in first or "|-" in first:
        return True
    return False


# ---------------------------------------------------------------------------
# Resolution, Firewall Enforcement (PR2-PR5), and Open-Identifier Binding
# ---------------------------------------------------------------------------


def _walk_expr(node: Mapping[str, Any] | None, inherited_scale: str | None = None):
    if not isinstance(node, Mapping):
        return
    scale_op = node.get("op") in {"le", "lt", "ge", "gt", "eq", "add", "zero", "num", "const"}
    try:
        marker = ir.resolve_node_scale(node) if scale_op else None
    except ValueError as exc:
        span_d = node.get("_span")
        sp = SourceSpan(**span_d) if isinstance(span_d, dict) else None
        raise SurfaceParseError(ir.COMPILE_ERR_SCALE_AMBIGUITY, str(exc), span=sp) from exc
    effective = (marker or inherited_scale) if node.get("op") in {"num", "const"} else marker
    yield {**node, "scale": effective} if effective is not None else node
    for key, value in node.items():
        if key.startswith("_"):
            continue
        if key == "var_types" and isinstance(value, Mapping):
            for typ in value.values():
                if isinstance(typ, str):
                    for name in ir.extract_qualified_tokens(typ):
                        yield {"op": "ident", "name": name}
                elif isinstance(typ, Mapping):
                    yield from _walk_expr(typ)
        elif isinstance(value, Mapping):
            yield from _walk_expr(value, effective if key in {"left", "right", "args"} else None)
        elif isinstance(value, (list, tuple)):
            for item in value:
                if isinstance(item, Mapping):
                    yield from _walk_expr(item, effective if key == "args" else None)


def _slot_expressions(slots: Mapping[str, Any] | None):
    for key, value in (slots or {}).items():
        if isinstance(value, Mapping):
            yield value
        elif key in {"型", "type"}:
            values = value if isinstance(value, (tuple, list)) else (value,)
            for typ in values:
                if isinstance(typ, str):
                    for name in ir.extract_qualified_tokens(typ):
                        yield {"op": "ident", "name": name}


def _expr_references(node: Any, bound: set[str]) -> set[str]:
    return set(ir._collect_expr_symbols(node, bound))


def resolve_surface(
    module: SurfaceModule,
    manifest: OpenIdentifierManifest | None = None,
    *,
    _enforce_ir_metadata: bool = True,
) -> dict[str, Any]:
    """Resolve open identifiers against manifest and enforce PR2-PR5 + Firewall 2 taint rules."""
    mf = manifest if manifest is not None else load_import_manifest()
    by_id: dict[str, SurfaceDecl] = {}
    v_set_map: dict[str, tuple[str, ...]] = {}
    resolved_decls: list[dict[str, Any]] = []

    declared_names = {}
    known_scales: set[str] = set()
    context_families: set[str] = set()
    for d in module.declarations:
        if ir._name_key(d.id) in declared_names:
            raise SurfaceParseError(
                ir.COMPILE_ERR_SCOPE_COLLISION,
                f"Duplicate declaration id {d.id!r}",
                span=d.span,
                channel="channel_3",
                offending_token=d.id,
            )
        declared_names[ir._name_key(d.id)] = d.id
        by_id[d.id] = d
        if d.kind in {"sys", "pair"}:
            if d.scale_sort:
                known_scales.add(d.scale_sort)
            known_scales.update(d.extra_scales)
        if d.kind == "pair" and d.conclusion and d.conclusion.get("scale"):
            known_scales.add(d.conclusion["scale"])
        for p_name, p_type in d.params:
            arrow_count = p_type.count("→") + p_type.count("->")
            if ("Context" in p_type
                    or (arrow_count == 1 and ("→ Prop" in p_type or "-> Prop" in p_type))
                    or p_name == "L"):
                context_families.add(p_name)

    def declared_ref(name):
        return declared_names.get(ir._name_key(name), name) if isinstance(name, str) else name

    # Compute closure before checking any declaration, including forward references and cycles.
    def references(d: SurfaceDecl) -> set[str]:
        extra = d.ir_metadata.get("dependencies", ())
        if not isinstance(extra, (list, tuple)) or not all(isinstance(name, str) for name in extra):
            raise ValueError("Metadata dependencies must be a sequence of names")
        refs = set(d.imports).union(extra)
        bound: set[str] = set()
        for name, typ in d.params:
            refs.update(_expr_references({"op": "ident", "name": typ}, bound))
            bound.add(ir._name_key(name))
        for alias, ref, _ in d.let_aliases:
            if isinstance(ref, str):
                raw_ref = ref.strip()
                if raw_ref in by_id and not ir._QUALIFIED_IDENT_RE.fullmatch(raw_ref) and ir._name_key(raw_ref) not in bound:
                    refs.add(raw_ref)
            refs.update(_expr_references({"op": "ident", "name": ref}, bound))
            bound.add(ir._name_key(alias))
        if d.conclusion and d.conclusion.get("op") == "pair_compose":
            refs.update((d.conclusion["left"], d.conclusion["right"]))
        for name in (d.resolved_ref, d.obs_map_id, d.map_source, d.map_target):
            if name:
                raw_name = name.strip()
                if raw_name in by_id and not ir._QUALIFIED_IDENT_RE.fullmatch(raw_name):
                    refs.add(raw_name)
                refs.update(_expr_references(name, set()))
        for expr in (*d.premises, d.conclusion, d.allowed_expr, d.ir_slot_ext, d.revocable_proof, d.right_cancellative_proof):
            refs.update(_expr_references(expr, bound))
        return {declared_ref(ref) for ref in refs}

    dependencies = {d.id: references(d) - {d.id} for d in module.declarations}
    for d in module.declarations:
        v_set_map[d.id] = tuple(sorted({d.id} if d.kind == "offer" else
                                     set(map(declared_ref, d.v_set)) | {declared_ref(v) for _, _, vs in d.let_aliases for v in vs}))
    changed = True
    while changed:
        changed = False
        for name, refs in dependencies.items():
            closure = refs | {r for ref in refs for r in dependencies.get(ref, ())}
            values = set(v_set_map[name]) | {v for ref in closure for v in v_set_map.get(ref, ())}
            if closure != refs or values != set(v_set_map[name]):
                dependencies[name] = closure
                v_set_map[name] = tuple(sorted(values))
                changed = True

    for d in module.declarations:
        allowed_strata = (ir.S1_STRATA if d.kind in {"sys", "law", "pair", "map"} else
                          {"S2", "S2@V"} if d.kind in {"claim", "run_monitor"} else
                          (ir.S1_STRATA | {"S2", "S2@V"}) if d.kind == "policy" else
                          {"offer": {"S3"}, "reading": {"U"}}.get(d.kind, ir.VALID_STRATA))
        if d.stratum not in allowed_strata:
            raise SurfaceParseError(ir.COMPILE_ERR_STRATUM, f"Invalid stratum {d.stratum!r} on {d.kind}", span=d.span)
        counter_certificate = d.kind == "law" and isinstance(d.ir_metadata.get("param_indep_cert"), Mapping)
        if (_enforce_ir_metadata and d.stratum in ir.S1_STRATA | {"S2"}
                and d.ir_metadata.get("target_stratum") == "S3" and not counter_certificate):
            raise SurfaceParseError(ir.COMPILE_ERR_SMUGGLE, "Normative target requires a counter-certificate",
                                    span=d.span, offending_token="target_stratum")
        inventory = d.ir_metadata.get("V_set")
        if "V_set" in d.ir_metadata:
            metadata_values = set(map(declared_ref, ir._commitments(inventory)))
            if _enforce_ir_metadata and metadata_values and not counter_certificate and d.stratum in ir.S1_STRATA | {"S2"}:
                code = ir.COMPILE_ERR_TAINT_DROP if d.stratum == "S2" else ir.COMPILE_ERR_SMUGGLE
                raise SurfaceParseError(code, "Commitments conflict with the declared stratum", span=d.span)
            if d.stratum == "S2@V" and metadata_values != set(map(declared_ref, d.v_set)):
                raise SurfaceParseError(ir.COMPILE_ERR_TAINT_DROP, "Metadata disagrees with commitment tag", span=d.span)
        commitments = (*d.v_set, *ir._str_tuple((d.ir_slot_ext or {}).get("taint_set")), *(v for _, _, vs in d.let_aliases for v in vs))
        if (any(not isinstance(v, str) or not v.strip() for v in commitments)
                or ((d.stratum == "S2@V") != bool(d.v_set)
                    and not (d.kind in {"claim", "run_monitor"} and inventory == [] and not d.v_set))):
            raise SurfaceParseError(ir.COMPILE_ERR_TAINT_DROP, "Invalid commitment set for stratum", span=d.span)
        # Offer Firewall 2 lock: physical rejection of lean_anchors on [S3]
        if d.kind == "offer" and (d.lean_anchors_present or d.lean_anchors_forbidden_attempt):
            raise SurfaceParseError(
                ir.TAMPER_S3_ANCHOR,
                f"Stratum-3 offer {d.id!r} cannot declare lean_anchors",
                span=d.span,
                channel="channel_1",
                offending_token="lean_anchors",
            )

        # Transitive E-READ-IMPORT & S1->non-S1 dependency checks (B5/B6)
        if d.kind in {"law", "claim", "pair", "sys", "map", "run_monitor", "policy"}:
            for imp in dependencies[d.id]:
                target_d = by_id.get(imp)
                if target_d is not None and target_d.kind == "reading":
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_READ_IMPORT,
                        f"Declaration {d.id!r} cannot import untrusted reading {imp!r}",
                        span=d.span,
                        channel="channel_1",
                        offending_token=imp,
                    )
                if d.stratum in ir.S1_STRATA and target_d is not None and target_d.stratum not in ir.S1_STRATA:
                    code = ir.COMPILE_ERR_SMUGGLE if target_d.stratum in {"S3", "S2@V"} else ir.COMPILE_ERR_STRATUM
                    raise SurfaceParseError(
                        code,
                        f"[S1] declaration {d.id!r} cannot import [{target_d.stratum}] {target_d.kind} {imp!r}",
                        span=d.span,
                        channel="channel_1",
                        offending_token=imp,
                    )

        # Reading mandatory delta_premise (B6)
        if d.kind == "reading" and (not (d.reading_src_span or "").strip() or not any(x.strip() for x in d.reading_delta_premise)):
            raise SurfaceParseError(
                ir.TAMPER_MISSING_DELTA,
                f"Reading {d.id!r} must declare non-empty delta_premise",
                span=d.span,
                channel="channel_1",
                offending_token=d.id,
            )

        # Compute pre-reduction taint union V_set (B5 / PR5)
        inherited_v: set[str] = set()
        if d.kind == "offer":
            v_set_map[d.id] = (d.id,)
        else:
            for imp in dependencies[d.id]:
                if imp in v_set_map:
                    inherited_v.update(v_set_map[imp])
            for _alias, alias_ref, alias_v in d.let_aliases:
                inherited_v.update(map(declared_ref, alias_v))
            declared_v = set(map(declared_ref, d.v_set))
            if inherited_v:
                if d.stratum in ir.S1_STRATA:
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_SMUGGLE,
                        f"PR5/Firewall 2 violation: [S1] declaration {d.id!r} depends on Stratum-3 commitments {sorted(inherited_v)}",
                        span=d.span,
                        channel="channel_1",
                        offending_token=d.id,
                    )
                if not inherited_v.issubset(declared_v):
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_TAINT_DROP,
                        f"PR5 taint erasure in {d.id!r}: inherited {sorted(inherited_v)} not subset of declared {sorted(declared_v)}",
                        span=d.span,
                        channel="channel_1",
                        offending_token=d.id,
                    )
            v_set_map[d.id] = tuple(sorted(declared_v | inherited_v))

        if (d.kind == "pair" and d.scale_sort and d.conclusion and d.conclusion.get("scale")
                and d.conclusion["scale"] != d.scale_sort):
            raise SurfaceParseError(ir.COMPILE_ERR_SCALE_AMBIGUITY, "Conflicting pair scale annotations", span=d.span)
        decl_scales, _, unannotated = ir.compute_decl_scale_scope(
            d, by_id, dependencies, (), (), (known_scales, known_scales, False))
        multi_scale = len(decl_scales) > 1 or unannotated

        all_exprs = list(d.premises)
        if d.conclusion is not None:
            all_exprs.append(d.conclusion)
        if d.allowed_expr is not None:
            all_exprs.append(d.allowed_expr)

        local_names = {name for name, _ in d.params} | {a for a, _, _ in d.let_aliases}
        for alias_name, alias_ref, _ in d.let_aliases:
            all_exprs.append(_parse_expression_text(alias_ref))
            if d.stratum in ir.S1_STRATA:
                all_exprs.append({"op": "ident", "name": alias_name})
        for endpoint in (d.map_source, d.map_target):
            if endpoint and endpoint.partition(".")[0] not in local_names:
                all_exprs.append({"op": "ident", "name": endpoint})
        all_exprs.extend(_slot_expressions(d.ir_slot_ext))
        for _, typ in d.params:
            all_exprs.extend({"op": "ident", "name": name} for name in ir.extract_qualified_tokens(typ))

        # Strict Channel 3/4 scope uniqueness & quantifier shadowing
        seen_p: set[str] = set()
        for p_name, _ in d.params:
            if p_name in seen_p:
                chan = "channel_4" if p_name in _GREEK_CHANNEL4_NAMES else "channel_3"
                raise SurfaceParseError(
                    ir.COMPILE_ERR_SCOPE_COLLISION,
                    f"PR4 scope collision: duplicate binder {p_name!r} in {d.id!r}",
                    span=d.span,
                    channel=chan,
                    offending_token=p_name,
                )
            seen_p.add(p_name)
        for expr in all_exprs:
            _check_quantifier_shadowing(expr, seen_p, d.span)

        if d.stratum in ir.S1_STRATA:
            if _enforce_ir_metadata:
                for vo in d.ir_metadata.get("val_obj_decls") or ():
                    if isinstance(vo, Mapping):
                        vo_stratum = str(vo.get("stratum", "S1"))
                        if vo_stratum not in ir.S1_STRATA:
                            raise SurfaceParseError(
                                ir.COMPILE_ERR_SMUGGLE if vo_stratum in {"S3", "S2@V"} else ir.COMPILE_ERR_STRATUM,
                                f"Internal val_obj {vo.get('id', '?')!r} requires S1, got {vo_stratum!r}",
                                span=d.span,
                                offending_token=vo_stratum,
                            )
            metadata = dict(d.ir_metadata) if _enforce_ir_metadata else {}
            metadata.pop("param_indep_cert", None)
            if isinstance(metadata.get("flat_tables"), Mapping):
                metadata["flat_tables"] = tuple(metadata["flat_tables"])
            if d.kind == "map" and d.map_kind == "obs" and "mapping" in metadata:
                metadata["mapping"] = ir._observation_map_symbols(metadata["mapping"])
            structural = (d.id, d.params, d.imports, d.let_aliases, d.resolved_ref, d.map_source,
                          d.map_target, d.obs_map_id, d.revocable_proof, d.right_cancellative_proof,
                          d.ir_slot_ext, metadata,
                          *d.premises, d.conclusion, d.allowed_expr)
            forbidden = ir.check_s1_forbidden_tokens(ir._collect_expr_symbols(structural, (), include_keys=True))
            if forbidden:
                name = min(forbidden)
                raise SurfaceParseError(ir.COMPILE_ERR_SMUGGLE, f"Forbidden S1 primitive {name!r}",
                                        span=d.span, offending_token=name)

        # PR4: `映[撤]` (`map[handoff]`) requires explicit `可撤` proof
        revocable_proof = d.revocable_proof
        if d.kind == "map" and d.map_kind == "handoff":
            if revocable_proof is None:
                revocable_proof = next((name for name, typ in d.params if ir.is_revocable_type(typ)), None)
            if revocable_proof is None:
                for premise in d.premises:
                    if premise.get("op") != "call" or not premise.get("args"):
                        continue
                    evidence = " ".join([premise["name"], *(_fmt_expr(a, "ascii") for a in premise["args"])])
                    if ir.is_revocable_type(evidence):
                        revocable_proof = evidence
                        break
            def valid_law(name):
                return by_id[name].kind == "law" and by_id[name].stratum in ir.S1_STRATA

            if not ir._revocable_evidence(revocable_proof, dict(d.params), by_id, valid_law):
                raise SurfaceParseError(
                    ir.COMPILE_ERR_REVOCABLE,
                    f"PR4 violation: `映[撤]` / `map[handoff]` {d.id!r} requires explicit `可撤` revocability proof",
                    span=d.span,
                    channel="channel_1",
                    offending_token="映[撤]",
                )

        bound_manifest_entries: list[dict[str, Any]] = []
        for ref in sorted(references(d)):
            me = mf.lookup(ref)
            if me is not None and all(e["id"] != me.id for e in bound_manifest_entries):
                bound_manifest_entries.append(me.to_dict())
        for expr in all_exprs:
            for node in _walk_expr(expr):
                op = node.get("op")
                span_d = node.get("_span")
                sp = SourceSpan(**span_d) if isinstance(span_d, dict) else d.span
                # PR2: `同[L]` homograph on context family
                if op == "domain_op" and node.get("canon_op") == "agree":
                    idxs = node.get("indices") or []
                    if idxs and idxs[0] in context_families:
                        raise SurfaceParseError(
                            ir.COMPILE_ERR_HOMOGRAPH,
                            f"PR2 homograph: `同[{idxs[0]}]` on context family must be written `界同[{idxs[0]}]` / `ctx_eq[{idxs[0]}]`",
                            span=sp,
                            channel="channel_1",
                            offending_token=f"同[{idxs[0]}]",
                        )
                # PR3: bare `≤`, `+`, `0` when >1 OrderedScale shares a carrier
                if multi_scale and not node.get("scale") and (
                        op in {"le", "lt", "gt", "ge", "eq", "add", "zero"}
                        or op in {"num", "const"} and str(node.get("value")) == "0"):
                    raise SurfaceParseError(
                        ir.COMPILE_ERR_SCALE_AMBIGUITY,
                        f"PR3 scale ambiguity: bare operator {op!r} requires explicit `[M]` annotation across scales {sorted(decl_scales)}",
                        span=sp,
                        channel="channel_2",
                        offending_token=op,
                    )

        # Also check declaration ID itself against manifest
        me_self = mf.lookup(d.id) if d.id not in local_names and d.id.partition(".")[0] not in local_names else None
        if me_self is not None and all(e["id"] != me_self.id for e in bound_manifest_entries):
            bound_manifest_entries.append(me_self.to_dict())

        host_required = (d.stratum == "S1/Std3" or d.scale_sort == "realPeriphery"
                         or any(node.get("scale") == "realPeriphery" for expr in all_exprs for node in _walk_expr(expr))
                         or any(e.get("execution_class") == "host_lean_only"
                                or e.get("noncomputable") or e.get("stratum") == "S1/Std3"
                                for e in bound_manifest_entries))
        if d.execution_class == "wasm_pure" and host_required:
            raise SurfaceParseError(ir.COMPILE_ERR_STRATUM, "Cannot downgrade host dependency to wasm_pure", span=d.span)
        eff_exec_class = "host_lean_only" if host_required else (d.execution_class or "wasm_pure")

        system_ref = (d.ir_slot_ext or {}).get("system_id")
        if isinstance(system_ref, Mapping):
            system_ref = system_ref.get("name")
        conclusion = _strip_spans(d.conclusion)
        if conclusion and conclusion.get("op") == "pair_compose":
            conclusion.update(left=declared_ref(conclusion["left"]), right=declared_ref(conclusion["right"]))
        resolved_decls.append(
            {
                "ast_kind": ir.DECL_KIND_TO_AST_ID.get(d.kind, f"cmd:{d.kind}"),
                "kind": d.kind,
                "id": d.id,
                "stratum": d.stratum,
                "v_set": list(v_set_map[d.id]),
                "scale_sort": d.scale_sort,
                "extra_scales": list(d.extra_scales),
                "map_kind": d.map_kind,
                **({"lean_anchors": list(d.lean_anchors_forbidden_attempt)} if d.lean_anchors_present else {}),
                "revocable_proof": revocable_proof,
                "right_cancellative_proof": d.right_cancellative_proof,
                "resolved_ref": declared_ref(d.resolved_ref),
                "execution_class": eff_exec_class,
                "ir_slot_ext": _strip_spans(d.ir_slot_ext) if d.ir_slot_ext is not None else None,
                "ir_metadata": d.ir_metadata,
                "dependencies": sorted(dependencies[d.id]),
                "map_source": declared_ref(d.map_source),
                "map_target": declared_ref(d.map_target),
                "system_id": declared_ref(system_ref),
                "horizon_T": d.horizon_T,
                "obs_map_id": declared_ref(d.obs_map_id),
                "params": [[k, t] for k, t in d.params],
                "imports": [declared_ref(name) for name in d.imports],
                "let_aliases": [[a, r, list(vs)] for a, r, vs in d.let_aliases],
                "premises": [_strip_spans(p) for p in d.premises],
                "conclusion": conclusion,
                "allowed_expr": _strip_spans(d.allowed_expr) if d.allowed_expr is not None else None,
                "reading_src_span": d.reading_src_span,
                "reading_delta_premise": list(d.reading_delta_premise),
                "reading_role": d.reading_role,
                "normative_text": d.normative_text,
                "enums": list(d.enums),
                "manifest_bindings": bound_manifest_entries,
            }
        )

    resolved_by_id = {d["id"]: d for d in resolved_decls}
    for rd in resolved_decls:
        if any(resolved_by_id[ref]["execution_class"] == "host_lean_only"
               for ref in dependencies[rd["id"]] if ref in resolved_by_id):
            original = by_id[rd["id"]]
            if original.execution_class == "wasm_pure":
                raise SurfaceParseError(ir.COMPILE_ERR_STRATUM, "Cannot downgrade host dependency to wasm_pure", span=original.span)
            rd["execution_class"] = "host_lean_only"
    return {
        "declarations": resolved_decls,
        "query": module.query,
        "v_set_map": {k: list(v) for k, v in v_set_map.items()},
    }


def _strip_spans(obj: Any) -> Any:
    if isinstance(obj, Mapping):
        return {k: _strip_spans(v) for k, v in obj.items() if k not in {"_span", "_var_spans", "raw_op"}}
    if isinstance(obj, list):
        return [_strip_spans(x) for x in obj]
    if isinstance(obj, tuple):
        return [_strip_spans(x) for x in obj]
    return obj


# ---------------------------------------------------------------------------
# Alpha-Equivalence & Bidirectional Canonical Printers (`print_wen` / `print_ascii`)
# ---------------------------------------------------------------------------


def _rename_type(text: str, env: Mapping[str, str]) -> str:
    return re.sub(r"«[^«»]*»|(?<![\w.])[^\W\d]\w*'*",
                  lambda m: env.get(m.group(), m.group()) if not m.group().startswith("«") else m.group(), text)


def _alpha_normalize_expr(node: Any, env: Mapping[str, str], counter: list[int]) -> Any:
    if not isinstance(node, Mapping):
        return node
    op = node.get("op")
    if op == "ident":
        nm = str(node["name"])
        head, dot, tail = nm.partition(".")
        renamed = env.get(nm, env.get(head, head) + dot + tail)
        return {"op": "ident", "name": renamed}
    if op in {"forall", "exists"}:
        new_env = dict(env)
        norm_vars: list[str] = []
        for v in node.get("vars", ()):
            fresh = f"\0bound{counter[0]}"
            counter[0] += 1
            new_env[str(v)] = fresh
            norm_vars.append(fresh)
        return {
            "op": op,
            "vars": norm_vars,
            "var_types": {new_env.get(k, k): (_alpha_normalize_expr(t, env, counter) if isinstance(t, Mapping) else _rename_type(t, env)) for k, t in node.get("var_types", {}).items()},
            "body": _alpha_normalize_expr(node["body"], new_env, counter),
        }
    out: dict[str, Any] = {}
    for k, v in sorted(node.items()):
        if k in {"_span", "_var_spans", "raw_op"}:
            continue
        # Bug 4 (`_alpha_normalize_expr`): handle `"indices"` BEFORE generic `isinstance(v, list)`!
        if k == "indices" and isinstance(v, (list, tuple)):
            out[k] = [env.get(str(x), str(x)) for x in v]
        elif k in {"型", "type"} and isinstance(v, str):
            out[k] = _rename_type(v, env)
        elif (k in {"scale", "name", "interchange"} or (op == "pair_compose" and k in {"left", "right"})) and isinstance(v, str):
            head, dot, tail = v.partition(".")
            out[k] = env.get(v, env.get(head, head) + dot + tail)
        elif isinstance(v, Mapping):
            out[k] = _alpha_normalize_expr(v, env, counter)
        elif isinstance(v, (list, tuple)):
            out[k] = [_alpha_normalize_expr(x, env, counter) for x in v]
        else:
            out[k] = v
    return out


def alpha_normalize_resolved(resolved: Mapping[str, Any]) -> list[dict[str, Any]]:
    """De-Bruijn / alpha-canonical form for semantic AST equivalence checks."""
    out: list[dict[str, Any]] = []
    for d in resolved.get("declarations", ()):
        counter = [0]
        env: dict[str, str] = {}
        norm_params: list[list[str]] = []
        for p_name, p_type in d.get("params", ()):
            fresh = f"\0bound{counter[0]}"
            counter[0] += 1
            norm_params.append([fresh, _rename_type(str(p_type), env)])
            env[str(p_name)] = fresh
        norm_aliases = []
        for name, ref, v_set in d.get("let_aliases", ()):
            fresh = f"\0bound{counter[0]}"
            counter[0] += 1
            norm_aliases.append([fresh, _rename_type(ref, env), list(v_set)])
            env[name] = fresh
        out.append(
            {
                "ast_kind": d["ast_kind"],
                "kind": d["kind"],
                "id": d["id"],
                "stratum": d["stratum"],
                "v_set": sorted(d["v_set"]),
                "scale_sort": d["scale_sort"],
                "extra_scales": list(d["extra_scales"]),
                "map_kind": d["map_kind"],
                "right_cancellative_proof": d.get("right_cancellative_proof"),
                "revocable_proof": _rename_type(d["revocable_proof"], env) if d.get("revocable_proof") else None,
                "resolved_ref": d.get("resolved_ref"),
                "horizon_T": d.get("horizon_T"),
                "obs_map_id": d.get("obs_map_id"),
                "execution_class": d.get("execution_class"),
                "ir_metadata": d["ir_metadata"],
                "ir_slot_ext": _alpha_normalize_expr(_strip_spans(d.get("ir_slot_ext")), env, counter),
                "map_source": _rename_type(d.get("map_source") or "", env),
                "map_target": _rename_type(d.get("map_target") or "", env),
                "params": norm_params,
                "imports": list(d["imports"]),
                "let_aliases": norm_aliases,
                "premises": [_alpha_normalize_expr(p, env, counter) for p in d["premises"]],
                "conclusion": _alpha_normalize_expr(d["conclusion"], env, counter)
                if d["conclusion"] is not None
                else None,
                "allowed_expr": _alpha_normalize_expr(d["allowed_expr"], env, counter)
                if d["allowed_expr"] is not None
                else None,
                "reading_src_span": d["reading_src_span"],
                "reading_delta_premise": list(d["reading_delta_premise"]),
                "reading_role": d["reading_role"],
                "normative_text": d["normative_text"],
                "enums": list(d["enums"]),
                "manifest_ids": sorted(m["id"] for m in d.get("manifest_bindings", ())),
            }
        )
    if resolved.get("query") is not None:
        out.append({"query": resolved["query"]})
    return out


def alpha_equiv(
    mod_a: SurfaceModule,
    mod_b: SurfaceModule,
    manifest: OpenIdentifierManifest | None = None,
) -> bool:
    """Return True iff `resolve(mod_a, manifest) ≡_alpha resolve(mod_b, manifest)`."""
    res_a = resolve_surface(mod_a, manifest)
    res_b = resolve_surface(mod_b, manifest)
    return ir.same_ir(alpha_normalize_resolved(res_a), alpha_normalize_resolved(res_b))


_EXPR_PRECEDENCE = {"pre_imp": 10, "iff": 20, "imp": 25, "or": 30, "and": 35,
                    "le": 40, "lt": 40, "ge": 40, "gt": 40, "eq": 40, "ne": 40,
                    "add": 50, "sub": 50, "mul": 55, "div": 55,
                    "forall": 0, "exists": 0, "domain_op": 0}


def _fmt_child(node: Mapping[str, Any], parent: str, side: str, style: str) -> str:
    text = _fmt_expr(node, style)
    child_prec = _EXPR_PRECEDENCE.get(str(node.get("op")), 100)
    prec = _EXPR_PRECEDENCE[parent]
    equal_needs_parens = (parent in {"le", "lt", "ge", "gt", "eq", "ne"}
                          or side == ("left" if parent == "imp" else "right"))
    if child_prec < prec or (child_prec == prec and equal_needs_parens):
        return f"({text})"
    return text


def _quote(value: Any) -> str:
    return json.dumps(str(value), ensure_ascii=False)


def _fmt_expr(node: Mapping[str, Any], style: str) -> str:
    if isinstance(node, bool):
        return "True" if node else "False"
    op = str(node["op"])
    if op == "bool":
        return "⊤" if node["value"] else "⊥"
    if op == "ident":
        return str(node["name"])
    if op == "num":
        return str(node["value"])
    if op == "enum":
        return str(node["tag"])
    if op == "zero":
        head = "零" if style == "wen" else "zero"
        sc = node.get("scale")
        return f"{head}[{sc}]" if sc else head
    if op == "field":
        tgt = _fmt_expr(node["target"], style)
        if node["target"].get("op") not in {"ident", "field"}:
            tgt = f"({tgt})"
        fld = str(node["field"])
        return f"{tgt}.{fld}"
    if op == "call":
        args_s = ", ".join(_fmt_expr(a, style) for a in node.get("args", ()))
        return f"{node['name']}({args_s})"
    if op == "pair_compose":
        sym = "⊗" if style == "wen" else "(*)"
        allow_s = _fmt_expr(node["allowed"], style)
        base = f"{node['left']} {sym}[{allow_s}] {node['right']}"
        if node.get("scale"):
            hi = f", {node['interchange']}" if node.get("interchange") else ""
            rc = ", " + node["right_cancellative_proof"] if node.get("right_cancellative_proof") else ""
            base += f" using {node['scale']}{hi}{rc}"
        return base
    if op == "domain_op":
        cop = str(node["canon_op"])
        head = CANON_OP_TO_WEN[cop] if style == "wen" else CANON_OP_TO_ASCII[cop]
        idxs = ", ".join(str(x) for x in node.get("indices", ()))
        if "ir_fields" in node:
            fields = _quote(json.dumps(ir.json_safe(node["ir_fields"]), ensure_ascii=False))
            idxs = fields + ("; " + idxs if idxs else "")
        args = node.get("args", ())
        if not args:
            return f"{head}[{idxs}]"
        arg_parts: list[str] = []
        for a in args:
            s = _fmt_expr(a, style)
            if (a.get("op") not in {"ident", "num", "enum", "field"}
                    or (a.get("op") == "field" and a["target"].get("op") not in {"ident", "field"})):
                s = f"({s})"
            arg_parts.append(s)
        return f"{head}[{idxs}] " + " ".join(arg_parts)
    if op == "not":
        sym = "¬" if style == "wen" else "~"
        inner = _fmt_expr(node["arg"], style)
        if node["arg"].get("op") not in {"ident", "num", "enum", "field", "call", "zero", "not"}:
            return f"{sym}({inner})"
        return f"{sym}{inner}"
    if op in {"forall", "exists"}:
        sym = ("∀" if op == "forall" else "∃") if style == "wen" else op
        variables = ir.quantifier_vars(node)
        vs = " ".join(variables)
        types = node.get("var_types", {})
        if types and (len(set(types.values())) > 1 or set(types) != set(variables)):
            vs = " ".join(f"({v} : {types[v]})" if v in types else f"({v})" for v in variables)
        elif types:
            vs += " : " + str(next(iter(types.values())))
        return f"{sym} {vs}, {_fmt_expr(node['body'], style)}"
    if op in {"add", "sub", "mul", "div", "le", "lt", "ge", "gt", "eq", "ne"}:
        sym_map = {
            "wen": {"add": "+", "sub": "-", "mul": "·", "div": "/", "le": "≤", "lt": "<", "ge": "≥", "gt": ">", "eq": "=", "ne": "≠"},
            "ascii": {"add": "+", "sub": "-", "mul": "*", "div": "/", "le": "<=", "lt": "<", "ge": ">=", "gt": ">", "eq": "=", "ne": "!="},
        }
        sym = sym_map[style][op]
        if node.get("scale"):
            sym = f"{sym}[{node['scale']}]"
        lhs = _fmt_child(node["left"], op, "left", style)
        rhs = _fmt_child(node["right"], op, "right", style)
        return f"{lhs} {sym} {rhs}"
    if op in {"and", "or", "imp", "iff"}:
        sym_map = {
            "wen": {"and": " ∧ ", "or": " ∨ ", "imp": " → ", "iff": " ↔ "},
            "ascii": {"and": " /\\ ", "or": " \\/ ", "imp": " -> ", "iff": " <-> "},
        }
        sep = sym_map[style][op]
        lhs = _fmt_child(node["left"], op, "left", style)
        rhs = _fmt_child(node["right"], op, "right", style)
        return f"{lhs}{sep}{rhs}"
    if op == "pre_imp":
        head = "前" if style == "wen" else "pre"
        turn = "⊩" if style == "wen" else "|-"
        pres = "; ".join(f"({_fmt_expr(p, style)})" if p.get("op") == "pre_imp" else _fmt_expr(p, style) for p in node.get("premises", ()))
        conc = _fmt_expr(node["conclusion"], style)
        if node["conclusion"].get("op") in {"and", "or", "imp", "iff", "pre_imp"}:
            conc = f"({conc})"
        return f"{head}[{pres}] {turn} {conc}"
    if op == "pred_at":
        if "state" in node:
            return f"{node['predicate']}({_fmt_expr(node['state'], style)})"
        return str(node["predicate"])
    raise ValueError(f"Unsupported surface AST op: {op!r}")


def _fmt_stratum_tag(stratum: str, v_set: Sequence[str]) -> str:
    if stratum == "S2@V":
        parts = []
        for name in v_set:
            if ir._QUALIFIED_IDENT_RE.fullmatch(name):
                parts.append(name)
            elif "«" not in name and "»" not in name and "\r" not in name and "\n" not in name:
                parts.append(f"«{name}»")
            else:
                raise ValueError("Commitments require printable identifiers")
        return f"[S2@{','.join(parts)}]"
    return f"[{stratum}]"


def format_surface(module: SurfaceModule, *, style: str = "wen") -> str:
    """Canonical printer emitting either four-channel `wen` or 1:1 `ascii`."""
    if style not in {"wen", "ascii"}:
        raise ValueError(f"Invalid surface format style {style!r}")
    lines: list[str] = []
    for d in module.declarations:
        kw = KIND_TO_WEN_KEYWORD[d.kind] if style == "wen" else KIND_TO_ASCII_KEYWORD[d.kind]
        head = kw
        if d.kind == "map" and d.map_kind:
            mk = MAP_KIND_CANON_TO_WEN[d.map_kind] if style == "wen" else d.map_kind
            head = f"{kw}[{mk}]"
        parts = [head, d.id, _fmt_stratum_tag(d.stratum, d.v_set)]
        if d.params:
            p_str = ", ".join(f"{n} : {t}" for n, t in d.params)
            parts.append(f"({p_str})")
        meta: list[str] = []
        if d.scale_sort:
            meta.append(f"scale = {d.scale_sort}")
        if d.extra_scales:
            meta.append(f"extra_scales = [{', '.join(d.extra_scales)}]")
        if d.imports:
            meta.append(f"imports = [{', '.join(d.imports)}]")
        if d.enums:
            meta.append(f"enums = [{', '.join(d.enums)}]")
        if d.allowed_expr is not None and not (
            d.conclusion is not None
            and d.conclusion.get("op") == "pair_compose"
            and d.allowed_expr == d.conclusion.get("allowed")
        ):
            meta.append(f"allowed = {_fmt_expr(d.allowed_expr, style)}")
        if d.reading_src_span is not None:
            meta.append(f"src_span = {_quote(d.reading_src_span)}")
        if d.reading_delta_premise:
            dp = ", ".join(_quote(x) for x in d.reading_delta_premise)
            meta.append(f"delta_premise = [{dp}]")
        if d.reading_role is not None:
            meta.append(f"role = {d.reading_role}")
        if d.normative_text is not None:
            meta.append(f"text = {_quote(d.normative_text)}")
        if d.resolved_ref is not None:
            meta.append(f"ref = {d.resolved_ref}")
        if d.revocable_proof is not None:
            meta.append(f"revocable = {_quote(d.revocable_proof)}")
        if d.execution_class is not None:
            meta.append(f"execution_class = {d.execution_class}")
        if d.map_source is not None:
            meta.append(f"source = {d.map_source}")
        if d.map_target is not None:
            meta.append(f"target = {d.map_target}")
        if d.obs_map_id is not None:
            meta.append(f"obs_map = {d.obs_map_id}")
        if d.horizon_T is not None:
            meta.append(f"horizon_T = {d.horizon_T}")
        if d.ir_metadata:
            meta.append("ir_metadata = " + _quote(json.dumps(ir.json_safe(d.ir_metadata), ensure_ascii=False)))
        structured = {}
        for key, value in (d.ir_slot_ext or {}).items():
            if key in {"aliases", "expr"} or isinstance(value, Mapping) and "op" not in value:
                structured[key] = value
                continue
            if isinstance(value, Mapping):
                rendered = _fmt_expr(value, style)
            elif isinstance(value, (list, tuple)):
                rendered = "[" + ", ".join(_quote(x) for x in value) + "]"
            else:
                rendered = _quote(value)
            meta.append(f"{key} = {rendered}")
        if structured:
            meta.append("ir_slot_ext = " + _quote(json.dumps(structured, ensure_ascii=False)))
        if d.lean_anchors_present:
            meta.append("lean_anchors = [" + ", ".join(map(_quote, d.lean_anchors_forbidden_attempt)) + "]")
        if d.right_cancellative_proof and not (d.conclusion or {}).get("right_cancellative_proof"):
            meta.append(f"hRC = {d.right_cancellative_proof}")
        lets = []
        for name, ref, values in d.let_aliases:
            suffix = f" @[{', '.join(values)}]" if values else ""
            lets.append(f"let {name} := {ref}{suffix}")
        if d.conclusion is None:
            meta.extend(lets)
        if meta:
            parts.append("{ " + "; ".join(meta) + " }")
        body_prefix = "".join(binding + " in " for binding in lets)
        if d.premises and d.conclusion is not None:
            pre_node = {"op": "pre_imp", "premises": list(d.premises), "conclusion": d.conclusion}
            parts.append(f":= {body_prefix}{_fmt_expr(pre_node, style)}")
        elif d.conclusion is not None:
            body_text = _fmt_expr(d.conclusion, style)
            if not d.premises and d.conclusion.get("op") == "pre_imp":
                body_text = f"({body_text})"
            parts.append(f":= {body_prefix}{body_text}")
        lines.append(" ".join(parts))
    if module.query is not None:
        lines.append("ir_query = " + _quote(json.dumps(ir.json_safe(module.query), ensure_ascii=False)))
    return "\n".join(lines) + "\n"


def print_wen(module: SurfaceModule) -> str:
    return format_surface(module, style="wen")


def print_ascii(module: SurfaceModule) -> str:
    return format_surface(module, style="ascii")


def to_wen(ast: SurfaceModule) -> str:
    """Canonical four-channel Wen printer."""
    return print_wen(ast)


def to_ascii(ast: SurfaceModule) -> str:
    """Canonical 1:1 EN ASCII printer."""
    return print_ascii(ast)


def to_ascii_via_wen(module: SurfaceModule) -> str:
    """Verify `toASCII(to文(AST)) == toASCII(AST)` round-trip identity."""
    return print_ascii(parse_surface(print_wen(module)))


def check_roundtrip(
    source_or_ast: str | SurfaceModule,
    *,
    manifest: OpenIdentifierManifest | None = None,
) -> dict[str, Any]:
    """Check lossless `文 ↔ EN ASCII ↔ Typed AST` round-trip and `≡α` invariants."""
    mod = parse_surface(source_or_ast) if isinstance(source_or_ast, str) else source_or_ast
    wen_text = to_wen(mod)
    ascii_text = to_ascii(mod)
    mod_from_wen = parse_surface(wen_text)
    mod_from_ascii = parse_surface(ascii_text)
    via_wen_ascii = to_ascii(mod_from_wen)
    ascii_eq = via_wen_ascii == ascii_text
    alpha_wen = alpha_equiv(mod, mod_from_wen, manifest)
    alpha_asc = alpha_equiv(mod, mod_from_ascii, manifest)
    return {
        "ok": bool(ascii_eq and alpha_wen and alpha_asc),
        "wen_text": wen_text,
        "ascii_text": ascii_text,
        "via_wen_ascii": via_wen_ascii,
        "ascii_eq": ascii_eq,
        "alpha_wen": alpha_wen,
        "alpha_ascii": alpha_asc,
    }


# ---------------------------------------------------------------------------
# Lean 4 Printer (`to_lean` / `print_lean`, supporting `use_dsl=True`)
# ---------------------------------------------------------------------------


def _escape_lean_string(text: str) -> str:
    escapes = {"\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t"}
    return "".join(escapes.get(ch, f"\\u{ord(ch):04x}" if ord(ch) < 32 or 127 <= ord(ch) < 160 else ch) for ch in str(text))


def _lean_comment(text: str) -> str:
    return text.replace("\r", "\\r").replace("\n", "\\n")


def _fmt_lean_expr(node: Mapping[str, Any], default_scale: str | None = None) -> str:
    scale = node.get("scale") or default_scale

    def fmt(child):
        return _fmt_lean_expr(child, default_scale=scale)

    op = str(node["op"])
    if op == "bool":
        return "_root_.True" if node["value"] else "_root_.False"
    if op == "ident":
        return str(node["name"])
    if op == "num":
        value = str(node["value"])
        if scale == "exactRational":
            numerator, slash, denominator = value.partition("/")
            literal = f"({numerator} : Rat)"
            return f"({literal} / {denominator})" if slash else literal
        if scale == "realPeriphery":
            return f"({value} : Real)"
        return f"({value})" if "/" in value else value
    if op == "enum":
        return f'"{_escape_lean_string(node["tag"])}"'
    if op == "zero":
        if scale == "exactRational":
            return "(0 : Rat)"
        if scale == "realPeriphery":
            return "(0 : Real)"
        return f"零[{scale}]" if scale else "0"
    if op == "field":
        return f"({fmt(node['target'])}).{node['field']}"
    if op == "call":
        args_s = " ".join(f"({fmt(a)})" for a in node.get("args", ()))
        return f"({node['name']} {args_s})" if args_s else str(node["name"])
    if op == "pair_compose":
        allow_s = fmt(node["allowed"])
        return f"({node['left']} ⊗[{allow_s}] {node['right']})"
    if op == "domain_op":
        cop = str(node["canon_op"])
        if "ir_fields" in node:
            raise ValueError(f"Named IR fields on {cop!r} require IR lowering")
        lean_head_map = {
            "agree": "同",
            "ctx_eq": "界同",
            "exact_summary": "拟确",
            "box": "□",
            "gfp": "核",
            "closed": "闭",
            "window_open": "几",
            "escapes": "解锁",
            "zero": "零",
            "param_indep": "独",
            "open_future": "返",
            "gap": "遗",
            "says": "言",
            "rel": "际",
        }
        head = lean_head_map.get(cop, CANON_OP_TO_WEN.get(cop, cop))
        idxs = ", ".join(str(x) for x in node.get("indices", ()))
        args = node.get("args", ())
        if not args:
            return f"{head}[{idxs}]"
        arg_parts: list[str] = []
        for a in args:
            s = fmt(a)
            if a.get("op") not in {"ident", "num", "enum", "field"}:
                s = f"({s})"
            arg_parts.append(s)
        return f"{head}[{idxs}] " + " ".join(arg_parts)
    if op == "not":
        inner = fmt(node["arg"])
        return f"(¬({inner}))"
    if op in {"forall", "exists"}:
        sym = "∀" if op == "forall" else "∃"
        types = node.get("var_types", {})
        vs = " ".join(f"({v} : {_validate_lean_type_fragment(types[v])})" if v in types else str(v)
                      for v in node.get("vars", ()))
        return f"({sym} {vs}, {fmt(node['body'])})"
    if op in {"add", "sub", "mul", "div", "le", "lt", "ge", "gt", "eq", "ne"}:
        sym_map = {
            "add": "+",
            "sub": "-",
            "mul": "*",
            "div": "/",
            "le": "≤",
            "lt": "<",
            "ge": "≥",
            "gt": ">",
            "eq": "=",
            "ne": "≠",
        }
        sym = sym_map[op]
        left, right = fmt(node["left"]), fmt(node["right"])
        if scale and scale not in {"exactRational", "realPeriphery"}:
            if op in {"le", "ge", "lt", "gt"}:
                if op in {"ge", "gt"}:
                    left, right = right, left
                le = f"({left} ≤[{scale}] {right})"
                return f"({le} ∧ ¬ ({right} ≤[{scale}] {left}))" if op in {"lt", "gt"} else le
            if op == "add":
                sym = f"+[{scale}]"
        return f"({left} {sym} {right})"
    if op in {"and", "or", "imp", "iff"}:
        sym = {"and": "∧", "or": "∨", "imp": "→", "iff": "↔"}[op]
        return f"({fmt(node['left'])} {sym} {fmt(node['right'])})"
    if op == "pre_imp":
        pres = "; ".join(fmt(p) for p in node.get("premises", ()))
        conc = fmt(node["conclusion"])
        return f"前[{pres}] ⊩ ({conc})"
    raise ValueError(f"Unsupported AST op for Lean printing: {op!r}")


def _with_lean_lets(term: str, decl: SurfaceDecl) -> str:
    for name, ref, _ in reversed(decl.let_aliases):
        term = f"let {name} := {ref}; ({term})"
    return term


# ---------------------------------------------------------------------------
# Theorem Specs, Manifest Resolution & Signature Rendering
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BinderSpec:
    binder: str
    role: str
    expected_type: str
    op_aliases: frozenset[str]


@dataclass(frozen=True)
class TheoremSpec:
    spec_id: str
    target_lib: str
    lean_thm: str
    en_thm: str
    allowed_axioms: frozenset[str]
    aliases: frozenset[str]
    binders: tuple[BinderSpec, ...]
    supports_finite_refutation: bool = False
    module: str = ""
    builtin_spec_id: str | None = None
    is_dynamic_manifest: bool = False
    manifest_entry: Mapping[str, Any] | None = None
    execution_class: str = "wasm_pure"


_THEOREM_SPEC_LIST: tuple[TheoremSpec, ...] = (
    TheoremSpec(
        spec_id="quotient_blindness",
        builtin_spec_id="quotient_blindness",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Daoli.Target.«同盲不可两全»",
        en_thm="Daoli.EN.Target.quotient_blindness_no_exact_cert",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "quotientblindness",
                "同盲不可两全",
                "daolitarget同盲不可两全",
                "daolientargetquotientblindnessnoexactcert",
                "agreerefutesclosedcert",
                "quotientblindnessnoexactcert",
            }
        ),
        binders=(
            BinderSpec(
                binder="hAgree",
                role="agree",
                expected_type="同[R] u₁ u₂",
                op_aliases=frozenset({"agree", "同", "r", "rel", "relat", "hagree"}),
            ),
            BinderSpec(
                binder="hYes",
                role="pred_yes",
                expected_type="P u₁",
                op_aliases=frozenset({"p", "pred", "predat", "at", "pat", "hyes", "yes"}),
            ),
            BinderSpec(
                binder="hNo",
                role="pred_no",
                expected_type="¬ P u₂",
                op_aliases=frozenset({"not", "notp", "hno", "no"}),
            ),
            BinderSpec(
                binder="hClosed",
                role="closed",
                expected_type="闭[R] C",
                op_aliases=frozenset({"closed", "modalclosed", "closedrp", "hclosed"}),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="competing_clocks_iff",
        builtin_spec_id="competing_clocks_iff",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Daoli.Target.«察转早于三限»",
        en_thm="Daoli.EN.Target.reflective_competing_clocks_iff",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "察转早于三限",
                "clocksiff",
                "competingclocks",
                "competingclocksiff",
                "reflectivecompetingclocksiff",
                "daolitarget察转早于三限",
                "daolientargetreflectivecompetingclocksiff",
            }
        ),
        binders=(),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="coupled_pair_scale",
        builtin_spec_id="coupled_pair_scale",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Daoli.Target.«偶环中和守核_泛»",
        en_thm="Daoli.EN.Target.cyclic_pair_scale_invariant",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "偶环中和守核泛",
                "cyclicpairscaleinvariant",
                "coupledpairscale",
                "coupledpair",
                "weightedcoupledpair",
                "daolitarget偶环中和守核泛",
                "daolientargetcyclicpairscaleinvariant",
            }
        ),
        binders=(
            BinderSpec(
                binder="hI",
                role="interchange",
                expected_type="Interchange M",
                op_aliases=frozenset({"interchange", "hinterchange", "hi"}),
            ),
            BinderSpec(
                binder="hRC",
                role="right_cancellative",
                expected_type="RightCancellative M",
                op_aliases=frozenset({"rightcancellative", "hrightcancellative", "hrc", "rc"}),
            ),
            BinderSpec(
                binder="hCyclicNeutral",
                role="cyclic_neutral",
                expected_type="∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) → draw₁ +[M] draw₂ ≤[M] supply₁ +[M] supply₂",
                op_aliases=frozenset(
                    {
                        "cyclicneutral",
                        "hcyclicneutral",
                        "weightedcyclicneutral",
                        "hweightedcyclicneutral",
                        "neutral",
                        "drawlesupply",
                        "allowedneutral",
                    }
                ),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="anti_ranking",
        builtin_spec_id="anti_ranking",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Daoli.Target.«错局无全序»",
        en_thm="Daoli.EN.Target.total_refutes_crossed_relations",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "错局无全序",
                "antiranking",
                "totalrefutescrossedrelations",
                "daolitarget错局无全序",
            }
        ),
        binders=(
            BinderSpec(
                binder="leTotal",
                role="total_preorder",
                expected_type="∀ x y, le x y ∨ le y x",
                op_aliases=frozenset({"letotal", "total", "totalpreorder"}),
            ),
            BinderSpec(
                binder="hCross1",
                role="crossed_1",
                expected_type="live c a ∧ ¬ live c b",
                op_aliases=frozenset({"hcross1", "crossed1", "cross1"}),
            ),
            BinderSpec(
                binder="hCross2",
                role="crossed_2",
                expected_type="live d b ∧ ¬ live d a",
                op_aliases=frozenset({"hcross2", "crossed2", "cross2"}),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="diagonal_incomplete",
        builtin_spec_id="diagonal_incomplete",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Becoming.Kernel.Diagonal.Unfolds.incomplete",
        en_thm="Becoming.Kernel.Diagonal.Unfolds.incomplete",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "diagonal",
                "diagonalunfolds",
                "unfoldsincomplete",
                "becomingkerneldiagonalunfoldsincomplete",
                "incomplete",
            }
        ),
        binders=(
            BinderSpec(
                binder="hUnfolds",
                role="diagonal_unfolds",
                expected_type="Becoming.Kernel.Diagonal.Unfolds same f φ",
                op_aliases=frozenset({"diagonalunfolds", "unfolds", "hunfolds"}),
            ),
            BinderSpec(
                binder="hMoves",
                role="moves",
                expected_type="Becoming.Kernel.Diagonal.Moves same f",
                op_aliases=frozenset({"moves", "hmoves"}),
            ),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="diagonal_claims_incomplete",
        builtin_spec_id="diagonal_claims_incomplete",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Daoli.Target.«自指无全言»",
        en_thm="Daoli.EN.Target.diagonal_unfolds_incomplete",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "自指无全言",
                "claimsincomplete",
                "diagonalunfoldsincomplete",
                "daolitarget自指无全言",
                "daolientargetdiagonalunfoldsincomplete",
            }
        ),
        binders=(),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="param_indep",
        builtin_spec_id="param_indep",
        target_lib=ir.CORE_LIBRARY,
        lean_thm="Daoli.Target.«独不推义»",
        en_thm="Daoli.EN.Target.param_indep_cannot_entail_dep",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "独不推义",
                "paramindep",
                "paramindepcannotentail",
                "paramindepcannotentaildep",
                "daolitarget独不推义",
            }
        ),
        binders=(
            BinderSpec(
                binder="hInd",
                role="param_indep",
                expected_type="Becoming.Kernel.Modal.ParamIndep law",
                op_aliases=frozenset({"paramindep", "hind", "ind"}),
            ),
            BinderSpec(
                binder="hHold",
                role="law_holds",
                expected_type="law d v",
                op_aliases=frozenset({"lawholds", "hhold", "holds"}),
            ),
            BinderSpec(
                binder="hFail",
                role="target_fails",
                expected_type="¬ Target d v₀",
                op_aliases=frozenset({"targetfails", "hfail", "fails"}),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="cross_species_way",
        builtin_spec_id="cross_species_way",
        target_lib=ir.WAY_LIBRARY,
        lean_thm="Daoli.Target.Way.«跨种同道收敛»",
        en_thm="Daoli.EN.TargetWay.cross_species_way_converges",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "跨种同道收敛",
                "见道跨种同道收敛",
                "crossspecies",
                "crossspecieswayconverges",
                "standpoint",
                "daolitargetway跨种同道收敛",
                "daolientargetwaycrossspecieswayconverges",
            }
        ),
        binders=(
            BinderSpec("hInit", "hinit", "«见道».«道» F x₀", frozenset({"hinit", "init", "dao"})),
            BinderSpec("hPass", "hpass", "∀ i, «见道».«痛痒穿透» F (Z i) (M i)", frozenset({"hpass", "pass", "passthrough", "痛痒穿透"})),
            BinderSpec("hObsCompat", "hobscompat", "∀ i x y, Daoli.Target.Way.«同观» obs_rel i x y → (M i).«观» x = (M i).«观» y", frozenset({"hobscompat", "obscompat"})),
            BinderSpec("hRelEdge", "hreledge", "∀ x y, rel x y → F.«缘» x y", frozenset({"hreledge", "reledge"})),
            BinderSpec("hCov", "coverage", "∀ g, ∃ q, Becoming.WithinClosure rel (center q) g", frozenset({"hcov", "coverage", "cov"})),
            BinderSpec("hSub", "subtrue", "∀ p, Becoming.SubTrue (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)", frozenset({"hsub", "subtrue"})),
            BinderSpec("hNoSelfOther", "standpointinvariant", "Becoming.StandpointInvariant sig", frozenset({"hnoselfother", "standpointinvariant", "noselfother"})),
            BinderSpec("hPStep", "hpstep", "∀ s a t, P.step s a t → F.«缘» s t", frozenset({"hpstep", "pstep"})),
            BinderSpec("hProjInit", "hprojinit", "π c₀ = x₀", frozenset({"hprojinit", "projinit"})),
            BinderSpec("hQStep", "hqstep", "∀ c₁ b c₂, Q.step c₁ b c₂ → F.«缘» (π c₁) (π c₂)", frozenset({"hqstep", "qstep"})),
            BinderSpec("hOpen", "openfuture", "ConstructiveSynthesis.ReflectiveCapture.OpenFuture P targets x₀", frozenset({"hopen", "openfuture"})),
            BinderSpec("hRev", "revocable", "Daoli.Native.«可撤» P Q π x₀ c₀", frozenset({"hrev", "revocable", "可撤"})),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="dv_gap_eq_kl",
        builtin_spec_id="dv_gap_eq_kl",
        target_lib=ir.PERIPHERY_LIBRARY,
        lean_thm="ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl",
        en_thm="Daoli.EN.TargetPeriphery.dv_gap_eq_kl",
        allowed_axioms=ir.STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "险差即熵",
                "dvgapeqkl",
                "operationalspacedvgapeqkl",
                "operationalspacedonskervaradhandvgapeqkl",
                "probabilitycoredonskervaradhandvgapeqkl",
                "daolitargetperiphery险差即熵",
                "daolientargetperipherydvgapeqkl",
                "continuousperiphery",
            }
        ),
        binders=(
            BinderSpec("hπ", "is_full_support_prior", "ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π", frozenset({"isfullsupportprior", "fullsupport", "hpi", "hπ"})),
            BinderSpec("hq", "is_simplex_dist", "ProbabilityCore.DonskerVaradhan.IsSimplexDist S q", frozenset({"issimplexdist", "simplex", "hq"})),
            BinderSpec("hθ", "pos_theta", "0 < θ", frozenset({"lt", "gt", "postheta", "htheta", "hθ"})),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="umegaki_dpi_kraus",
        builtin_spec_id="umegaki_dpi_kraus",
        target_lib=ir.PERIPHERY_LIBRARY,
        lean_thm="UmegakiDPI.umegakiRelEnt_dpi_kraus",
        en_thm="Daoli.EN.TargetPeriphery.umegakiRelEnt_dpi_kraus",
        allowed_axioms=ir.STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "umegakirelentdpikraus",
                "umegakidpiumegakirelentdpikraus",
                "daolitargetperipheryumegakirelentdpikraus",
                "daolientargetperipheryumegakirelentdpikraus",
            }
        ),
        binders=(
            BinderSpec(
                "hsupp",
                "support_le",
                "UmegakiDPI.SupportLe ρ.mat σ.mat",
                frozenset({"supportle", "hsupp", "supp"}),
            ),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="residual_passthrough",
        builtin_spec_id="residual_passthrough",
        target_lib=ir.PERIPHERY_LIBRARY,
        lean_thm="SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground",
        en_thm="Daoli.EN.TargetPeriphery.residual_passthrough_contracts_and_tracks_moving_ground",
        allowed_axioms=ir.STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "residualpassthroughcontractsandtracksmovingground",
                "symbolicflowresidualpassthroughcontractsandtracksmovingground",
                "daolitargetperipheryresidualpassthroughcontractsandtracksmovingground",
                "daolientargetperipheryresidualpassthroughcontractsandtracksmovingground",
            }
        ),
        binders=(
            BinderSpec("hStepPos", "step_pos", "0 < η * (1 - lam)", frozenset({"hsteppos", "steppos"})),
            BinderSpec("hStepLeOne", "step_le_one", "η * (1 - lam) ≤ 1", frozenset({"hstepleone", "stepleone"})),
            BinderSpec("hDrift", "drift_bound", "∀ t : Nat, |target (t + 1) - target t| ≤ Δ", frozenset({"hdrift", "drift", "driftbound"})),
            BinderSpec("hRadius", "radius_bound", "Δ ≤ R_track * (η * (1 - lam))", frozenset({"hradius", "radius", "radiusbound"})),
            BinderSpec("hInit", "init_bound", "|θ₀ - target 0| ≤ R_track", frozenset({"hinit", "initbound", "init"})),
        ),
        supports_finite_refutation=False,
    ),
)

KNOWN_THEOREM_SPECS: dict[str, TheoremSpec] = {
    spec.spec_id: spec for spec in _THEOREM_SPEC_LIST
}

_ALIAS_INDEX: dict[str, TheoremSpec] = {
    alias: spec
    for spec in _THEOREM_SPEC_LIST
    for alias in (spec.aliases | {ir._norm_key(spec.spec_id)})
}


def _manifest_entry_aliases(entry: Mapping[str, Any], *, canonical: bool = False) -> frozenset[str]:
    vals: list[str] = []
    fields = ("id", "wen_name", "en_name")
    if canonical:
        fields += ("spec_id", "decl", "en_decl", "upstream_decl")
    for k in fields:
        v = entry.get(k)
        if v:
            vals.append(str(v))
    for a in entry.get("aliases", ()):
        if a:
            vals.append(str(a))
    return frozenset(ir._norm_key(v) for v in vals if ir._norm_key(v))


def _find_builtin_spec_for_entry(entry: Mapping[str, Any]) -> TheoremSpec | None:
    # Only canonical default registrations may select a specialized builtin emitter.
    # New entries, even for a known declaration, must check their own explicit type.
    canonical_rows = (ir.load_exact_json_file(DEFAULT_IMPORT_MANIFEST_PATH).get("entries", ())
                      if DEFAULT_IMPORT_MANIFEST_PATH.is_file() else ())
    normalized = _entry_from_dict(entry).to_dict()
    if not any(str(row.get("id")) == str(entry.get("id"))
               and ir.same_ir(_entry_from_dict(row).to_dict(), normalized) for row in canonical_rows):
        return None
    decl_norms = {
        ir._norm_key(entry.get("decl")),
        ir._norm_key(entry.get("en_decl")),
        ir._norm_key(entry.get("upstream_decl")),
    } - {""}
    for base in _THEOREM_SPEC_LIST:
        if ir._norm_key(base.lean_thm) in decl_norms or ir._norm_key(base.en_thm) in decl_norms:
            return base
    spec_key = str(entry.get("spec_id") or entry["id"])
    return KNOWN_THEOREM_SPECS.get(spec_key)


def _required_telescope_binder(entry: Mapping[str, Any], index: int, req: str) -> Mapping[str, Any] | None:
    telescope = entry.get("telescope", ())
    required_type = ir._type_key(req)
    accepted_types = {required_type}
    # The DV manifest uses these two registered, unqualified predicate heads.
    # Qualify only the head; all argument tokens must be identical.
    if required_type and required_type[0] in {"IsFullSupportPrior", "IsSimplexDist"}:
        accepted_types.add(("OperationalSpace", ".", "DonskerVaradhan", ".", *required_type))
        accepted_types.add(("ProbabilityCore", ".", "DonskerVaradhan", ".", *required_type))
    candidates = [t for t in telescope if ir._type_key(t["type"]) in accepted_types]
    if not candidates:
        # A proposition parameter P : Prop still requires a witness of P.
        candidates = [t for t in telescope if req == t["name"] and ir._type_key(t["type"]) != ("Prop",)]

    templates = entry.get("ir_premises", ())
    if index < len(templates):
        template = templates[index]
        hint_keys = ["binder", "id"]
        if template.get("op") != "call":
            hint_keys.append("name")
        # A required type with no telescope witness creates this explicit binder
        # in the rendered signature. A template may already name it.
        generated = f"hPremise{index + 1}"
        if not candidates and all(t["name"] != generated for t in telescope):
            if all(template[key] == generated for key in hint_keys if key in template):
                return None
        for key in hint_keys:
            if key in template:
                candidates = [t for t in candidates if t["name"] == template[key]]
                if not candidates:
                    raise ValueError(f"Manifest {key} {template[key]!r} conflicts with required premise {req!r}")
    if len(candidates) == 1:
        return candidates[0]
    if candidates:
        prior = entry.get("required_premises", ())[:index]
        occurrence = sum(ir._type_key(r) == required_type for r in prior)
        if occurrence < len(candidates):
            return candidates[occurrence]
    return None


def _manifest_entry_to_theorem_spec(entry: Mapping[str, Any]) -> TheoremSpec:
    ir._validate_repo_module(str(entry.get("module", ir.CORE_LIBRARY)))
    entry_id = str(entry["id"])
    base = _find_builtin_spec_for_entry(entry)
    extra_aliases = _manifest_entry_aliases(entry, canonical=base is not None)
    if base is not None:
        return replace(
            base,
            aliases=base.aliases | extra_aliases,
            module=str(entry.get("module") or base.module),
            manifest_entry=dict(entry),
            execution_class=str(
                entry.get("execution_class")
                or ("host_lean_only" if base.allowed_axioms else "wasm_pure")
            ),
        )

    mod = str(entry.get("module", ir.CORE_LIBRARY))
    is_std3 = (
        mod == ir.PERIPHERY_LIBRARY
        or str(entry.get("stratum", "")) == "S1/Std3"
        or str(entry.get("axiom_profile", "")) == "standard"
        or bool(entry.get("noncomputable", False))
    )
    if mod in {ir.CORE_LIBRARY, ir.WAY_LIBRARY, ir.PERIPHERY_LIBRARY}:
        target_lib = mod
    else:
        target_lib = ir.PERIPHERY_LIBRARY if is_std3 else ir.CORE_LIBRARY
    allowed_axioms = ir.STANDARD_AXIOMS if (is_std3 or target_lib == ir.PERIPHERY_LIBRARY) else frozenset()
    lean_thm = str(entry.get("upstream_decl") or entry["decl"])
    en_thm = str(entry.get("en_decl") or lean_thm)

    req_premises = [str(p) for p in entry.get("required_premises", ())]

    binders: list[BinderSpec] = []
    for idx, req in enumerate(req_premises):
        row = _required_telescope_binder(entry, idx, req)
        binder_name = str(row["name"]) if row is not None else f"hPremise{idx + 1}"
        if any(b.binder == binder_name for b in binders):
            raise ValueError(f"Duplicate required manifest binder: {binder_name!r}")
        binders.append(BinderSpec(binder_name, "manifest_premise",
                                  str(row["type"]) if row is not None and req == binder_name else req,
                                  frozenset({ir._norm_key(binder_name)})))

    exec_cls = str(
        entry.get("execution_class")
        or ("host_lean_only" if allowed_axioms else "wasm_pure")
    )
    return TheoremSpec(
        spec_id=entry_id,
        target_lib=target_lib,
        lean_thm=lean_thm,
        en_thm=en_thm,
        allowed_axioms=allowed_axioms,
        aliases=extra_aliases | {ir._norm_key(entry_id)},
        binders=tuple(binders),
        supports_finite_refutation=("target_b" in entry.get("supported_backends", ())),
        module=mod,
        is_dynamic_manifest=True,
        manifest_entry=dict(entry),
        execution_class=exec_cls,
    )


def _load_manifest_entries(
    manifest: Any = None,
    bundle: ir.PrcBundle | None = None,
) -> list[dict[str, Any]]:
    data_default = (ir.load_exact_json_file(DEFAULT_IMPORT_MANIFEST_PATH).get("entries", ())
                    if DEFAULT_IMPORT_MANIFEST_PATH.is_file() else ())
    canonical_ids = {row["id"] for row in data_default}
    entries = [dict(row) for row in data_default]

    if manifest is not None:
        if isinstance(manifest, (str, Path)):
            p = Path(manifest)
            if p.is_file():
                data = ir.load_exact_json_file(p)
                entries.extend(dict(row) for row in data.get("entries", ()))
        elif isinstance(manifest, Mapping):
            entries.extend(dict(row) for row in manifest.get("entries", ()))
        elif hasattr(manifest, "entries") and callable(manifest.entries):
            entries.extend(e.to_dict() if hasattr(e, "to_dict") else dict(e) for e in manifest.entries())
        elif isinstance(manifest, Sequence) and not isinstance(manifest, (str, bytes)):
            entries.extend(dict(row) for row in manifest)

    reserved = set(_ALIAS_INDEX) | {ir._norm_key(key) for key in KNOWN_THEOREM_SPECS}
    canonical_count = len(data_default)
    deduped: dict[str, dict[str, Any]] = {}
    for i, row in enumerate(entries):
        row = _entry_from_dict(row).to_dict()
        rid = row["id"]
        if rid in deduped:
            if not ir.same_ir(row, deduped[rid]) or rid not in canonical_ids:
                raise ValueError(f"Conflicting manifest entry: {rid}")
            continue
        keys = _manifest_entry_aliases(row, canonical=i < canonical_count)
        if i >= canonical_count and (keys & reserved or not ir._norm_key(rid)):
            raise ValueError(f"Manifest routing collision or invalid id: {rid!r}")
        reserved.update(keys)
        deduped[rid] = row

    if bundle is not None and bundle.metadata.get("manifest_entry") is not None:
        meta_entry = bundle.metadata["manifest_entry"]
        if not isinstance(meta_entry, Mapping) or "id" not in meta_entry:
            raise ValueError("metadata.manifest_entry must be a registered manifest entry")
        row = _entry_from_dict(meta_entry).to_dict()
        rid = str(row["id"])
        if rid not in deduped or not ir.same_ir(row, deduped[rid]):
            raise ValueError(f"Untrusted or unregistered metadata manifest_entry: {rid!r}")
    return list(deduped.values())


def load_manifest_theorem_specs(
    manifest: Any = None,
    bundle: ir.PrcBundle | None = None,
) -> tuple[dict[str, TheoremSpec], dict[str, TheoremSpec]]:
    """Dynamically load manifest entries alongside built-in `KNOWN_THEOREM_SPECS`."""
    specs_by_id: dict[str, TheoremSpec] = dict(KNOWN_THEOREM_SPECS)
    alias_index: dict[str, TheoremSpec] = dict(_ALIAS_INDEX)

    for entry in _load_manifest_entries(manifest=manifest, bundle=bundle):
        spec = _manifest_entry_to_theorem_spec(entry)
        specs_by_id[spec.spec_id] = spec
        for alias in spec.aliases:
            previous = alias_index.get(alias)
            if previous is None or previous.spec_id == spec.spec_id:
                alias_index[alias] = spec
            elif spec.is_dynamic_manifest:
                raise ValueError(f"Manifest alias collision: {alias!r}")
    return specs_by_id, alias_index


def _selected_context(bundle: ir.PrcBundle, kind: type, selector: str, *, carrier: str | None = None):
    keys = ("system_id", "sys_id") if selector in {"system_id", "sys_id"} else (selector,)
    selectors = ir.validate_bundle_selectors(bundle)
    selected = next((selectors[k] for k in keys if k in selectors), None)
    candidates = [selected] if selected is not None else [d for d in bundle.declarations if isinstance(d, kind)]
    if carrier is not None:
        candidates = [d for d in candidates if d.carrier.get("kind") == carrier]
    return candidates[0] if len(candidates) == 1 else None


def _check_theorem_stratum(stratum: str, spec: TheoremSpec) -> None:
    entry = spec.manifest_entry or {}
    if stratum == "S1/0ax" and (
        spec.allowed_axioms or spec.target_lib == ir.PERIPHERY_LIBRARY
        or entry.get("stratum") == "S1/Std3" or entry.get("noncomputable")
    ):
        raise ir.PrcCompileError(ir.COMPILE_ERR_STRATUM, "The selected theorem exceeds the declared S1/0ax profile")


def _render_manifest_signature(entry: Mapping[str, Any]) -> tuple[str, str]:
    """Render the manifest's independent type claim and an ordered theorem application."""
    ident = f"(?:{ir._QUALIFIED_PART_RE.pattern})"
    decl = str(entry.get("upstream_decl") or entry.get("decl", ""))

    def safe_fragment(value: Any) -> str:
        if not isinstance(value, str) or any(ord(c) < 32 or ord(c) in range(127, 160)
                                             or c in "\u2028\u2029" for c in value):
            raise ValueError(f"Invalid manifest Lean fragment: {value!r}")
        text = value.strip()
        if (not text or any(x in text for x in ("#", "/-", "-/", "--"))
                or ir._FORBIDDEN_TARGET_A_CORE.search(text)
                or ir._FORBIDDEN_TARGET_A_SYNTAX.search(text)
                or re.search(r"\b(?:import|namespace|section|end|set_option|command|example|theorem|lemma|def|abbrev|opaque|structure|inductive|class|instance|run_meta|run_elab)\b", text)):
            raise ValueError(f"Invalid manifest Lean fragment: {text!r}")
        return text

    for field_name in ("decl", "upstream_decl", "en_decl"):
        if entry.get(field_name) is not None:
            qualified = safe_fragment(entry[field_name])
            if re.fullmatch(ident + r"(?:\." + ident + r")*", qualified) is None:
                raise ValueError(f"Invalid manifest theorem identifier: {qualified!r}")
    if not decl:
        raise ValueError("Missing manifest theorem identifier")
    conclusion = safe_fragment(entry.get("conclusion_template", ""))
    rows: list[dict[str, str]] = []
    names: set[str] = set()

    def valid_binder(name: str) -> None:
        safe_fragment(name)
        if re.fullmatch(ident, name) is None or name in ir._LEAN_RESERVED_ATOMS:
            raise ValueError(f"Invalid manifest binder: {name!r}")

    def add(name: str, typ: str, kind: str) -> None:
        valid_binder(name)
        if name in names:
            raise ValueError(f"Invalid or duplicate manifest binder: {name!r}")
        if kind not in {"explicit", "implicit", "instance"}:
            raise ValueError(f"Invalid manifest binder kind: {kind!r}")
        names.add(name)
        rows.append({"name": name, "type": safe_fragment(typ), "kind": kind})

    for t in entry.get("telescope", ()):
        add(t.get("name", ""), t.get("type", ""), t.get("kind", "explicit"))
    for i, instance in enumerate(entry.get("instances", ())):
        if isinstance(instance, Mapping):
            typ = safe_fragment(instance.get("type", ""))
            name = instance.get("name", f"inst{i}")
        else:
            typ = safe_fragment(instance)
            name = f"inst{i}"
        valid_binder(name)
        if typ in names or any(ir._type_key(typ) == ir._type_key(t["type"]) for t in rows):
            continue
        head = typ.split()[0].split(".")[-1] if typ.split() else ""
        if not head or not head[0].isupper() or " " not in typ:
            continue
        add(name, typ, "instance")
    for i, req in enumerate(entry.get("required_premises", ())):
        req = safe_fragment(req)
        if _required_telescope_binder(entry, i, req) is not None:
            continue
        add(f"hPremise{i + 1}", req, "explicit")
    lets = []
    for binding in entry.get("let_bindings", ()):
        binding = safe_fragment(binding).rstrip(";").strip()
        if re.fullmatch(r"let\s+" + ident + r"(?:\s*:[^;]+)?\s*:=\s*[^;]+", binding) is None:
            raise ValueError(f"Invalid manifest let binding: {binding!r}")
        lets.append(binding + "; ")
    brackets = {"explicit": ("(", ")"), "implicit": ("{", "}"), "instance": ("[", "]")}
    binders = []
    fun_binders = []
    for t in rows:
        left, right = brackets[t["kind"]]
        binders.append(f"{left}{t['name']} : {t['type']}{right}")
        fun_binders.append("{" + t["name"] + "}" if t["kind"] == "implicit" else t["name"])
    sig = "".join(lets) + conclusion
    decl_lean = ".".join(
        f"«{seg}»" if not seg.startswith("«") and any(ord(ch) >= 0x2E80 for ch in seg) else seg
        for seg in ir.split_qualified_parts(decl)
    )
    proof = "@" + decl_lean
    if rows:
        ident_tok_re = ir._QUALIFIED_PART_RE
        used_in_tail = set(ident_tok_re.findall(sig))
        pending_binders: list[str] = []
        for t in reversed(rows):
            name = t["name"]
            typ = t["type"]
            kind = t["kind"]
            if kind == "explicit" and name not in used_in_tail:
                if pending_binders:
                    sig = f"∀ {' '.join(pending_binders)}, {sig}"
                    pending_binders = []
                needs_parens = any(tok in typ for tok in ("∀", "→", "↔", "->", "<->", "∃", "let "))
                sig = f"({typ}) → {sig}" if needs_parens else f"{typ} → {sig}"
            else:
                left, right = brackets[kind]
                pending_binders.insert(0, f"{left}{name} : {typ}{right}")
            used_in_tail.update(ident_tok_re.findall(typ))
        if pending_binders:
            sig = f"∀ {' '.join(pending_binders)}, {sig}"
        proof = f"fun {' '.join(fun_binders)} => {proof} {' '.join(t['name'] for t in rows)}"
    return sig, proof


_QUOTIENT_BINDER_NAMES = {"hR": "hAgree", "hP1": "hYes", "hP2": "hNo", "hC": "hClosed"}
_STRUCTURED_PREMISES = frozenset({
    "bool", "not", "and", "or", "imp", "iff", "forall", "exists",
    "lt", "le", "gt", "ge", "eq", "ne", "call",
})


def _match_premise_binder(premise: Mapping[str, Any], spec: TheoremSpec,
                          used_binders: set[str], shadowed: Collection[str] = ()) -> str | None:
    """Return the unique unused binder whose registered premise matches this node."""
    op = premise.get("op")
    if not isinstance(op, str):
        return None
    keys = set(premise)
    shadowed = {ir._name_key(name) for name in shadowed}
    names = {b.binder for b in spec.binders}
    aliases = (_QUOTIENT_BINDER_NAMES if not spec.is_dynamic_manifest
               and spec.builtin_spec_id == "quotient_blindness" else {})
    if op == "atom" and keys == {"op", "name"}:
        name = premise["name"]
    elif keys == {"op"}:
        name = op
    else:
        name = None
    if name is not None:
        if not isinstance(name, str):
            return None
        name = ir._name_key(name)
        if name in shadowed:
            return None
        binder = aliases.get(name, name)
        return binder if binder in names and binder not in used_binders and binder not in shadowed else None

    raw = op == "raw_premise"
    if raw:
        if not {"op", "text"} <= keys <= {"op", "text", "id", "binder"}:
            return None
        if not isinstance(premise["text"], str):
            return None
        if ir._name_key(premise["text"]) in shadowed:
            return None
        text = ir._type_key(premise["text"])
    elif op not in _STRUCTURED_PREMISES and keys != {"op", "args"}:
        return None

    entry = spec.manifest_entry or {}
    required = entry.get("required_premises", ())
    templates = entry.get("ir_premises", ())
    candidates = []
    for index, binder in enumerate(spec.binders):
        types = {binder.expected_type}
        if index < len(required):
            req = required[index]
            types.add(req)
            row = _required_telescope_binder(entry, index, req)
            if row:
                types.add(row["type"])
        if binder.binder in shadowed:
            continue
        if raw:
            if any(premise[k] != binder.binder for k in ("id", "binder") if k in premise):
                continue
            matches = (aliases.get(ir._name_key(premise["text"]), ir._name_key(premise["text"])) == binder.binder
                       or any(text == ir._type_key(t) for t in types))
        else:
            matches = index < len(templates) and ir.same_ir(premise, templates[index])
            if not matches and op in _STRUCTURED_PREMISES:
                matches = any(ir.same_ir(premise, _template_ir(t)) for t in types)
            if not matches and keys == {"op", "args"}:
                for typ in types:
                    words = typ.split()
                    if (len(words) > 1 and re.fullmatch(r"[^\W\d]\w*(?:\.[^\W\d]\w*)*", op)
                            and (words[0] == op or words[0].endswith("." + op))
                            and ir.same_ir(words[1:], premise["args"])):
                        matches = True
                        break
        if matches and binder.binder not in used_binders:
            candidates.append(binder.binder)
    return candidates[0] if len(candidates) == 1 else None


def _theorem_signature_and_proof(spec: TheoremSpec, bundle: ir.PrcBundle | None = None) -> tuple[str, str]:
    """Render the registered theorem's independent type and its proof term."""
    if spec.is_dynamic_manifest:
        return _render_manifest_signature(spec.manifest_entry or {})

    if spec.builtin_spec_id == "competing_clocks_iff":
        sys_decl = (_selected_context(bundle, ir.SysDecl, "system_id", carrier="CompetingClocks")
                    if bundle else None)
        if sys_decl is not None and isinstance(sys_decl.raw.get("clocks"), Sequence):
            times = [str(ir.to_exact_int(v, "clock")) for v in sys_decl.raw["clocks"]]
            inner_sig = (
                "∀ C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks, "
                "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, "
                "Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C"
            )
            inner_proof = "fun C => Daoli.Target.«察转早于三限» C"
            if times and len(times) == 5:
                vals = [int(t) for t in times]
                if vals[0] + vals[1] < min(vals[2:]):
                    c_term = "⟨" + ", ".join(times) + "⟩"
                    inner_sig = (
                        f"let C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks := {c_term}; "
                        "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, "
                        "Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C"
                    )
                    inner_proof = f"Daoli.Target.«察转早于三限» {c_term}"
        else:
            inner_sig = (
                "∀ C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks, "
                "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, "
                "Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C"
            )
            inner_proof = "fun C => Daoli.Target.«察转早于三限» C"

    elif spec.builtin_spec_id == "quotient_blindness":
        inner_sig = (
            "∀ {U : Type} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U}, "
            "同[R] u₁ u₂ → P u₁ → ¬ P u₂ → 闭[R] C → ¬ (∀ u, C u ↔ P u)"
        )
        inner_proof = (
            "fun hAgree hYes hNo hClosed => "
            "Daoli.Target.«同盲不可两全» hAgree hYes hNo hClosed"
        )

    elif spec.builtin_spec_id == "coupled_pair_scale":
        inner_sig = (
            "∀ {V : Type} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) "
            "(hI : Becoming.Kernel.DissipativeOpen.Interchange M), "
            "Becoming.Kernel.DissipativeOpen.RightCancellative M → "
            "∀ {X₁ U₁ Y₁ X₂ U₂ Y₂ : Type} "
            "(D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁) "
            "(D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂) "
            "(R : V) (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop), "
            "(∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) → "
            "D₁.inRate u₁ (D₁.out x₁ u₁) +[M] D₂.inRate u₂ (D₂.out x₂ u₂) ≤[M] "
            "D₁.outRate u₁ (D₁.out x₁ u₁) +[M] D₂.outRate u₂ (D₂.out x₂ u₂)) → "
            "闭[Becoming.Kernel.Modal.procStepRel ((Daoli.Target.coupledPairScale M hI D₁ D₂).toProcess Allow)] "
            "(fun p => D₁.storage p.1 +[M] D₂.storage p.2 ≤[M] R)"
        )
        inner_proof = (
            "fun {V} M hI hRC {X₁} {U₁} {Y₁} {X₂} {U₂} {Y₂} D₁ D₂ R Allow hNeutral => "
            "(@Daoli.Target.«偶环中和守核_泛» V M hI hRC X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ R Allow hNeutral).1"
        )

    elif spec.builtin_spec_id == "anti_ranking":
        inner_sig = (
            "∀ {C S : Type} (live : C → S → Prop) (le : S → S → Prop), "
            "(∀ x y, le x y ∨ le y x) → ∀ {c d : C} {a b : S}, "
            "live c a → ¬ live c b → live d b → ¬ live d a → "
            "¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)"
        )
        inner_proof = (
            "fun {C} {S} live le leTotal {c} {d} {a} {b} hca hcb hdb hda => "
            "@Becoming.Kernel.Enriched.total_refutes_crossed_relations C S live le leTotal c d a b hca hcb hdb hda"
        )

    elif spec.builtin_spec_id == "diagonal_incomplete":
        inner_sig = (
            "∀ {A B : Type} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}, "
            "Becoming.Kernel.Diagonal.Unfolds same f φ → "
            "Becoming.Kernel.Diagonal.Moves same f → "
            "∀ n : Nat, ¬ Becoming.Kernel.Diagonal.Says same (φ n) (Becoming.Kernel.Diagonal.gap f (φ n))"
        )
        inner_proof = (
            "fun hUnfolds hMoves n => "
            "Becoming.Kernel.Diagonal.Unfolds.incomplete hUnfolds hMoves n"
        )

    elif spec.builtin_spec_id == "diagonal_claims_incomplete":
        inner_sig = (
            "∀ {A : Type} (ψ : A → A → Prop), "
            "¬ ∀ g : A → Prop, Becoming.Kernel.Diagonal.Says Iff ψ g"
        )
        inner_proof = "fun ψ => Daoli.Target.«自指无全言» ψ"

    elif spec.builtin_spec_id == "param_indep":
        inner_sig = (
            "∀ {D V : Type} {law : D → V → Prop}, "
            "Becoming.Kernel.Modal.ParamIndep law → ∀ {Target : D → V → Prop} "
            "{d : D} {v : V}, law d v → ∀ {v₀ : V}, ¬ Target d v₀ → "
            "¬ (∀ d' v', law d' v' → Target d' v')"
        )
        inner_proof = (
            "fun {D} {V} {law} ind {Target} {d} {v} holds {v₀} fails => "
            "@Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep D V law ind Target d v holds v₀ fails"
        )

    elif spec.builtin_spec_id == "cross_species_way":
        inner_sig = (
            "∀ {World Context Agent A C B : Type 0} {Obs View : Agent → Type 0} "
            "(F : «见道».«道场» World Context) "
            "(Z : ∀ i : Agent, «见道».«择压» World (View i)) "
            "(M : ∀ i : Agent, «见道».«心智» World (Obs i)) "
            "(obs_rel : Agent → World → World → Prop) "
            "(x₀ : World), «见道».«道» F x₀ → "
            "(∀ i : Agent, «见道».«痛痒穿透» F (Z i) (M i)) → "
            "(∀ i x y, Daoli.Target.Way.«同观» obs_rel i x y → (M i).«观» x = (M i).«观» y) → "
            "∀ (rel : World → World → Prop) (center : Agent → World) (sig : Agent → Nat → World → Prop), "
            "(∀ x y, rel x y → F.«缘» x y) → "
            "(∀ g : World, ∃ q : Agent, Becoming.WithinClosure rel (center q) g) → "
            "(∀ p : Agent, Becoming.SubTrue (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)) → "
            "Becoming.StandpointInvariant sig → "
            "∀ (P : Generative.Process World A) (Q : Generative.Process C B) "
            "(π : C → World) (targets : (World → Prop) → Prop) (c₀ : C), "
            "(∀ s a t, P.step s a t → F.«缘» s t) → "
            "π c₀ = x₀ → "
            "(∀ c₁ b c₂, Q.step c₁ b c₂ → F.«缘» (π c₁) (π c₂)) → "
            "ConstructiveSynthesis.ReflectiveCapture.OpenFuture P targets x₀ → "
            "Daoli.Native.«可撤» P Q π x₀ c₀ → "
            "Daoli.Target.Way.«十合见道结论» F Z M obs_rel x₀ rel center sig P Q π targets c₀"
        )
        inner_proof = (
            "fun F Z M obs_rel x₀ hInit hPass hObsCompat rel center sig "
            "hRelEdge hCov hSub hNoSelfOther P Q π targets c₀ hPStep hProjInit hQStep hOpen hRev => "
            "Daoli.Target.Way.«跨种同道收敛» F Z M obs_rel x₀ hInit hPass hObsCompat rel center sig "
            "hRelEdge hCov hSub hNoSelfOther P Q π targets c₀ hPStep hProjInit hQStep hOpen hRev"
        )

    elif spec.builtin_spec_id == "dv_gap_eq_kl":
        inner_sig = (
            "∀ {U : Type} (S : Finset U) (π ℓ q : U → ℝ) (θ : ℝ), "
            "ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π → "
            "ProbabilityCore.DonskerVaradhan.IsSimplexDist S q → "
            "0 < θ → "
            "ProbabilityCore.DonskerVaradhan.riskSensitiveValue S π ℓ θ - "
            "ProbabilityCore.DonskerVaradhan.dvObjective S π ℓ θ q = "
            "(1 / θ) * Becoming.FreeEnergy.divergence S q (ProbabilityCore.DonskerVaradhan.tiltedLaw S π ℓ θ)"
        )
        inner_proof = (
            "fun S π ℓ q θ hπ hq hθ => "
            "ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl S π ℓ q (θ := θ) hπ hq hθ"
        )

    elif spec.builtin_spec_id == "umegaki_dpi_kraus":
        inner_sig = (
            "∀ {ι m n : Type} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] "
            "(Φ : QuantumOperatorLayer.KrausChannel ι m n) "
            "(ρ σ : QuantumOperatorLayer.DensityState m), "
            "UmegakiDPI.SupportLe ρ.mat σ.mat → "
            "UmegakiDPI.umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ "
            "UmegakiDPI.umegakiRelEnt ρ σ"
        )
        inner_proof = (
            "fun Φ ρ σ hsupp => UmegakiDPI.umegakiRelEnt_dpi_kraus Φ ρ σ hsupp"
        )

    elif spec.builtin_spec_id == "residual_passthrough":
        inner_sig = (
            "∀ (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ), "
            "0 < η * (1 - lam) → "
            "η * (1 - lam) ≤ 1 → "
            "(∀ t : Nat, |target (t + 1) - target t| ≤ Δ) → "
            "Δ ≤ R_track * (η * (1 - lam)) → "
            "|θ₀ - target 0| ≤ R_track → "
            "let ρ := 1 - η * (1 - lam); "
            "(0 ≤ ρ ∧ ρ < 1) ∧ "
            "(∀ t : Nat, |SymbolicFlow.judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star|) ∧ "
            "(∀ t : Nat, |SymbolicFlow.judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track)"
        )
        inner_proof = (
            "fun η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit => "
            "SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground "
            "η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit"
        )

    else:
        raise ValueError(f"Unsupported Target A theorem spec {spec.spec_id!r}")

    return inner_sig, inner_proof


def to_lean(
    ast: SurfaceModule,
    *,
    use_dsl: bool = False,
    manifest: OpenIdentifierManifest | None = None,
) -> str:
    """Emit Lean 4 targeting `CompilerTarget*` (and `DaoliDSL` concrete syntax when `use_dsl=True`)."""
    mf = manifest if manifest is not None else load_import_manifest()

    for d in ast.declarations:
        for _, typ in d.params:
            _validate_lean_type_fragment(typ, span=d.span)
        for endpoint in (d.map_source, d.map_target):
            if endpoint is not None:
                _validate_lean_type_fragment(endpoint, span=d.span)
        for key in {"型", "type"} & (d.ir_slot_ext or {}).keys():
            _validate_lean_type_fragment(d.ir_slot_ext[key], span=d.span)
        for expr in (*d.premises, d.conclusion, d.allowed_expr, d.ir_slot_ext, d.revocable_proof, d.right_cancellative_proof):
            for node in _walk_expr(expr):
                for typ in node.get("var_types", {}).values():
                    _validate_lean_type_fragment(typ, span=d.span)
    if manifest is not None:
        _load_manifest_entries(manifest=mf)
    resolved = resolve_surface(ast, mf)
    modules = {entry["module"] for rd in resolved["declarations"] for entry in rd["manifest_bindings"]}
    needs_periphery = ir.PERIPHERY_LIBRARY in modules or any(
        d.stratum == "S1/Std3" or d.scale_sort == "realPeriphery" or
        any(node.get("scale") == "realPeriphery" for expr in (*d.premises, d.conclusion, d.allowed_expr)
            for node in _walk_expr(expr)) for d in ast.declarations
    )
    needs_way = ir.WAY_LIBRARY in modules

    lines: list[str] = ["import CompilerTarget"]
    if needs_way:
        lines.append("import CompilerTarget.Way")
    if needs_periphery:
        lines.append("import CompilerTarget.Periphery")
    if use_dsl:
        lines.append("import DaoliDSL")

    for rd in resolved["declarations"]:
        for entry in rd["manifest_bindings"]:
            imp = f"import {ir._validate_repo_module(entry['module'])}"
            if imp not in lines:
                lines.append(imp)
    lines.append("open scoped Daoli.Target")
    if needs_way:
        lines.append("open scoped Daoli.Target.Way")
    if needs_periphery:
        lines.append("open scoped Daoli.Target.Periphery")
    if use_dsl:
        lines.append("open scoped Daoli.DSL")
    lines.append("")

    for d, rd in zip(ast.declarations, resolved["declarations"], strict=True):
        binders = " ".join(f"({n} : {t})" for n, t in d.params)
        binder_pfx = f"{binders} " if binders else ""

        if d.kind == "sys":
            if use_dsl and d.params:
                lines.append(f"系 {binders}")
            else:
                lines.append(f"-- 系 {d.id} [{d.stratum}] scale={d.scale_sort or 'natOrderedScale'}")
                if d.params:
                    lines.append(f"variable {binders}")
        elif d.kind == "pair":
            if d.conclusion and d.conclusion.get("op") == "pair_compose":
                pc = d.conclusion
                allow_s = _fmt_lean_expr(pc["allowed"], default_scale=d.scale_sort)
                scale_s = pc.get("scale") or d.scale_sort or "natOrderedScale"
                hi_s = pc.get("interchange") or ("natOrderedScale_interchange" if scale_s == "natOrderedScale" else None)
                if hi_s is None:
                    raise SurfaceParseError(ir.COMPILE_ERR_MISSING_PREMISE, "Pair requires an interchange proof", span=d.span)
                if use_dsl:
                    lines.append(
                        f"耦 {d.id} := {pc['left']} ⊗[{allow_s}] {pc['right']} using {scale_s}, {hi_s}"
                    )
                else:
                    lines.append(
                        f"abbrev {d.id}_sys := Daoli.Target.coupledPairScale {scale_s} {hi_s} {pc['left']} {pc['right']}"
                    )
                    lines.append(f"abbrev {d.id} := ({d.id}_sys).toProcess {allow_s}")
                    lines.append(
                        f"abbrev {d.id}_stepRel := Becoming.Kernel.Modal.procStepRel {d.id}"
                    )
            else:
                lines.append(f"-- 耦 {d.id} [{d.stratum}]")
        elif d.kind in {"map", "policy"}:
            ext = d.ir_slot_ext or {}
            if d.kind == "map":
                src_t = d.map_source or (d.params[0][1] if d.params else "S")
                tgt_t = d.map_target or "Obs"
                signature = ext.get("型") or ext.get("type") or (tgt_t if d.params else f"{src_t} → {tgt_t}")
            else:
                signature = ext.get("型") or ext.get("type") or "ConstructiveSynthesis.ReflectiveCapture.CausalPolicy"
            signature = _validate_lean_type_fragment(signature, span=d.span)
            body = d.conclusion
            # An escapes clause specifies a policy's property, rather than a policy implementation.
            policy_spec = (d.kind == "policy" and body is not None
                           and body.get("canon_op") == "escapes")
            if body is None or policy_spec:
                full_type = f"∀ {binders}, {signature}" if binders else signature
                lines.append(f"variable ({d.id} : {full_type})")
            else:
                lines.append(f"def {d.id} {binder_pfx}: {signature} := {_with_lean_lets(_fmt_lean_expr(body, default_scale=d.scale_sort), d)}")
            if policy_spec:
                lines.append(f"def {d.id}_spec {binder_pfx}: Prop := {_with_lean_lets(_fmt_lean_expr(body, default_scale=d.scale_sort), d)}")
        elif d.kind == "offer":
            txt = _escape_lean_string(d.normative_text or "")
            if use_dsl:
                lines.append(f'愿 {d.id} {{ text := "{txt}" }}')
            else:
                lines.append(f'-- [S3] 愿 {d.id} : "{txt}"')
        elif d.kind == "reading":
            src_sp = _escape_lean_string(d.reading_src_span or "")
            dps = ", ".join(f'"{_escape_lean_string(x)}"' for x in d.reading_delta_premise)
            if use_dsl:
                lines.append(
                    f'读 {d.id} {{ src_span := "{src_sp}", Δ_premise := [{dps}], 正读 := "{_escape_lean_string(d.reading_role or "orthodox")}", 竞读 := "rival" }}'
                )
            else:
                lines.append(f'-- [U] 读 {d.id} {{ src_span := "{src_sp}", Δ_premise := [{dps}] }}')
        elif d.kind in {"law", "claim", "run_monitor"}:
            me = _resolve_shorthand_entry(rd, mf)
            if me is not None:
                spec = _manifest_entry_to_theorem_spec(me.to_dict())
                _check_theorem_stratum(d.stratum, spec)
                signature, proof = _theorem_signature_and_proof(spec)
                signature, proof = ir._wrap_commitments(rd["v_set"], signature, proof)
                lines.append(f"theorem {d.id} : {signature} := {proof}")
                continue
            bound = frozenset(dict(d.params)) | {a for a, _, _ in d.let_aliases}
            ir_body = _surface_expr_to_ir(d.conclusion, bound)
            ir_premises = [_surface_expr_to_ir(p, bound) for p in d.premises]
            is_prop = ir.is_prop_ast(ir_body, bound=bound) and all(ir.is_prop_ast(p, bound=bound) for p in ir_premises)
            if is_prop:
                authored = {"op": "pre_imp", "premises": ir_premises, "conclusion": ir_body} if ir_premises else ir_body
                declaration_map = {rd["id"]: rd for rd in resolved["declarations"]}
                try:
                    expanded, names = ir._elaborate_prop_aliases(authored, d.let_aliases, dict(d.params), declaration_map)
                except ValueError as exc:
                    raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, str(exc), span=d.span) from exc
                prop_s = ir._emit_prop_ast_lean(expanded)
                binder_pfx = " ".join(f"({name} : Prop)" for name in names) + " " if names else ""
            elif d.premises and d.conclusion is not None:
                pres = " → ".join(f"({_fmt_lean_expr(p, default_scale=d.scale_sort)})" for p in d.premises)
                prop_s = f"{pres} → ({_fmt_lean_expr(d.conclusion, default_scale=d.scale_sort)})"
            elif d.conclusion is not None:
                prop_s = _fmt_lean_expr(d.conclusion, default_scale=d.scale_sort)
            else:
                raise SurfaceParseError(ir.COMPILE_ERR_MISSING_PREMISE, f"Missing proposition for {d.id}", span=d.span)
            if not is_prop:
                prop_s = _with_lean_lets(prop_s, d)
            if d.v_set:
                for v in reversed(sorted(d.v_set)):
                    v_name = ir._safe_ident(v)
                    prop_s = f"∀ ({v_name} : Prop), {v_name} → ({prop_s})"
            suffix = "spec" if d.kind == "run_monitor" else "prop"
            lines.append(f"def {d.id}_{suffix} {binder_pfx}: Prop := {prop_s}")
            if d.kind == "run_monitor" and d.horizon_T is not None:
                lines.append(f"def {d.id}_horizon : Nat := {d.horizon_T}")
    if any(re.search(r"\b(?:natOrderedScale|natEqScale)\b", line) for line in lines if not line.startswith("--")):
        lines.insert(lines.index("open scoped Daoli.Target"), "open Becoming.Kernel.DissipativeOpen")
    return "\n".join(_lean_comment(line) if line.startswith("--") else line for line in lines).rstrip() + "\n"


def print_lean(
    ast: SurfaceModule,
    *,
    use_dsl: bool = False,
    manifest: OpenIdentifierManifest | None = None,
) -> str:
    return to_lean(ast, use_dsl=use_dsl, manifest=manifest)


# ---------------------------------------------------------------------------
# General AST <-> PrcBundle Bidirectional Conversion (All 9 Constructs)
# ---------------------------------------------------------------------------


def _surface_expr_to_ir(node: Mapping[str, Any] | None, bound=frozenset()) -> Any:
    """Convert a surface expression AST node into a serializable IR expression dict."""
    def child(value):
        return _surface_expr_to_ir(value, bound)

    if not isinstance(node, Mapping):
        return node
    op = str(node.get("op", ""))
    if op == "ident":
        nm = str(node["name"])
        if nm not in bound and nm in {"True", "true", "⊤"}:
            return {"op": "bool", "value": True}
        if nm not in bound and nm in {"False", "false", "⊥"}:
            return {"op": "bool", "value": False}
        return {"op": "atom", "name": nm}
    if op == "num":
        return {"op": "const", "value": node["value"]}
    if op == "enum":
        return {"op": "enum", "tag": node["tag"]}
    if op == "zero":
        out: dict[str, Any] = {"op": "zero"}
        if node.get("scale"):
            out["scale_sort"] = node["scale"]
        return out
    if op == "not":
        return {"op": "not", "arg": child(node["arg"])}
    if op in {"and", "or", "imp", "iff"}:
        return {
            "op": op,
            "left": child(node["left"]),
            "right": child(node["right"]),
        }
    if op in {"le", "lt", "ge", "gt", "eq", "ne", "add", "sub", "mul", "div"}:
        out = {
            "op": op,
            "left": child(node["left"]),
            "right": child(node["right"]),
        }
        if node.get("scale"):
            out["scale_sort"] = node["scale"]
        return out
    if op == "pre_imp":
        return {
            "op": "pre_imp",
            "premises": [child(p) for p in node.get("premises", ())],
            "conclusion": child(node["conclusion"]),
        }
    if op in {"forall", "exists"}:
        return {
            "op": op,
            "vars": ir.quantifier_vars(node),
            "var_types": dict(node.get("var_types", {})),
            "body": _surface_expr_to_ir(node["body"], bound.union(ir.quantifier_vars(node))),
        }
    if op == "domain_op":
        if "ir_fields" in node:
            result = {"op": node["canon_op"], **node["ir_fields"]}
            if node.get("indices"):
                result["indices"] = list(node["indices"])
            if node.get("args"):
                result["args"] = [child(a) for a in node["args"]]
            return result
        return {
            "op": str(node["canon_op"]),
            "canon_op": str(node["canon_op"]),
            "indices": list(node.get("indices", ())),
            "args": [child(a) for a in node.get("args", ())],
        }
    if op == "call":
        call_name = node.get("name")
        if call_name is None:
            call_name = node.get("fn")
        if call_name is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Call node requires 'name' or 'fn'")
        return {
            "op": "call",
            "name": str(call_name),
            "args": [child(a) for a in node.get("args", ())],
        }
    if op == "pred_at":
        pred_name = node.get("predicate")
        if pred_name is None:
            pred_name = node.get("pred")
        if pred_name is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "pred_at node requires 'predicate' or 'pred'")
        out_pred: dict[str, Any] = {"op": "pred_at", "predicate": str(pred_name)}
        if "state" in node:
            out_pred["state"] = child(node["state"])
        return out_pred
    if op == "field":
        return {
            "op": "field",
            "target": child(node["target"]),
            "field": str(node["field"]),
        }
    if op == "pair_compose":
        return {
            "op": "pair_compose",
            "left": node["left"],
            "right": node["right"],
            "allowed": child(node["allowed"]),
            "scale": node.get("scale"),
            "interchange": node.get("interchange"),
            **({"right_cancellative_proof": node["right_cancellative_proof"]} if node.get("right_cancellative_proof") else {}),
        }
    return _strip_spans(node)


def _parse_expression_text(text: str):
    parser = _SurfaceParser(tokenize_surface(text), source=text)
    expr = parser.parse_expr()
    parser._skip_newlines()
    if parser.peek() is not None:
        raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Trailing expression tokens", span=parser.peek().span)
    return expr


def _ir_expr_to_surface(node: Any, bound=frozenset()) -> dict[str, Any] | None:
    """Convert an IR expression dict back into a surface AST expression node."""
    def child(value):
        return _ir_expr_to_surface(value, bound)

    if node is None:
        return None
    if isinstance(node, bool):
        name = "True" if node else "False"
        return {"op": "bool", "value": node} if name in bound else {"op": "ident", "name": name}
    if isinstance(node, str):
        return _strip_spans(_parse_expression_text(node))
    if not isinstance(node, Mapping):
        return {"op": "num", "value": str(node)}
    ir.validate_expr_wrapper(node)
    node = ir.normalize_prop_ast(node, bound=bound)
    op = str(node.get("op", ""))
    if op == "bool":
        return child(ir.require_bool(node, "value"))
    if op in {"atom", "ident"}:
        return {"op": "ident", "name": str(node["name"])}
    if op in {"const", "num"}:
        if node.keys() - {"op", "value"}:
            raise ValueError("Additional numeric literal fields cannot be printed losslessly")
        return {"op": "num", "value": str(node["value"])}
    if op == "enum":
        return {"op": "enum", "tag": str(node["tag"])}
    if op == "zero":
        out: dict[str, Any] = {"op": "zero"}
        if node.get("scale_sort") or node.get("scale"):
            out["scale"] = str(node.get("scale_sort") or node.get("scale"))
        return out
    if op == "not":
        return {"op": "not", "arg": child(node["arg"])}
    if op in {"and", "or", "imp", "iff"}:
        return {
            "op": op,
            "left": child(node["left"]),
            "right": child(node["right"]),
        }
    if op in {"le", "lt", "ge", "gt", "eq", "ne", "add", "sub", "mul", "div"}:
        out = {
            "op": op,
            "left": child(node["left"]),
            "right": child(node["right"]),
        }
        if node.get("scale_sort") or node.get("scale"):
            out["scale"] = str(node.get("scale_sort") or node.get("scale"))
        return out
    if op == "pre_imp":
        return {
            "op": "pre_imp",
            "premises": [child(p) for p in node.get("premises", ())],
            "conclusion": child(node["conclusion"]),
        }
    if op in {"forall", "exists"}:
        return {
            "op": op,
            "vars": ir.quantifier_vars(node),
            "var_types": dict(node.get("var_types", {})),
            "body": _ir_expr_to_surface(node["body"], bound.union(ir.quantifier_vars(node))),
        }
    if op == "domain_op" or "canon_op" in node or op in CANON_OP_TO_WEN:
        cop = str(node.get("canon_op") or op)
        fields = {k: v for k, v in node.items() if k not in {"op", "canon_op", "indices", "args"}}
        return {
            **({"ir_fields": fields} if fields else {}),
            "op": "domain_op",
            "canon_op": cop,
            "indices": [str(x) for x in node.get("indices", ())],
            "args": [child(a) for a in node.get("args", ())],
        }
    if op == "call":
        call_name = node.get("name")
        if call_name is None:
            call_name = node.get("fn")
        if call_name is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "Call node requires 'name' or 'fn'")
        return {
            "op": "call",
            "name": str(call_name),
            "args": [child(a) for a in node.get("args", ())],
        }
    if op == "pred_at":
        pred_name = node.get("predicate")
        if pred_name is None:
            pred_name = node.get("pred")
        if pred_name is None:
            raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, "pred_at node requires 'predicate' or 'pred'")
        out_pred: dict[str, Any] = {"op": "pred_at", "predicate": str(pred_name)}
        if "state" in node:
            out_pred["state"] = child(node["state"])
        return out_pred
    if op == "field":
        return {
            "op": "field",
            "target": child(node["target"]),
            "field": str(node["field"]),
        }
    if op == "pair_compose":
        return {
            "op": "pair_compose",
            "left": str(node["left"]),
            "right": str(node["right"]),
            "allowed": child(node["allowed"]),
            "scale": node.get("scale"),
            "interchange": node.get("interchange"),
            **({"right_cancellative_proof": node["right_cancellative_proof"]} if node.get("right_cancellative_proof") else {}),
        }
    if op == "raw_premise" and "text" in node:
        return {"op": "ident", "name": str(node["text"])}
    if op == "raw_conclusion" and "text" in node:
        return {"op": "ident", "name": str(node["text"])}
    raise SurfaceParseError(ir.COMPILE_ERR_PRECEDENCE, f"Unsupported IR expression op: {op!r}")


def _legacy_aliases(rd: Mapping[str, Any]) -> dict[str, Any]:
    """Project lexical bindings into the legacy distinct-name representation."""
    aliases = rd["let_aliases"]
    last = {name: i for i, (name, _, _) in enumerate(aliases)}
    occupied = set(last) | {name for name, _ in rd["params"]} | set(rd["dependencies"])
    renaming: dict[str, str] = {}
    result = {}
    for i, (name, ref, values) in enumerate(aliases):
        output_name = name
        if i != last[name]:
            output_name = f"__let_{i}_{name}"
            while output_name in occupied:
                output_name += "_"
            occupied.add(output_name)
        result[output_name] = {"ref": _rename_type(ref, renaming), "V_set": list(values)}
        renaming[name] = output_name
    return result


_SELECTOR_GROUPS = (
    ({"law", "claim"}, ("law_id", "claim_id", "target_claim_id")),
    ({"run_monitor"}, ("monitor_id", "run_id")),
    ({"pair"}, ("pair_id",)),
    ({"sys"}, ("system_id", "sys_id")),
)


def _query_target(query, selected_id, kinds):
    sources = [query or {}]
    sources.extend(sources[0].get(key, {}) for key in ("model", "problem"))
    # A system may supply context for a pair, monitor or law in the same query.
    for group, keys in _SELECTOR_GROUPS:
        if not group & kinds:
            continue
        names = {src[key] for src in sources if isinstance(src, Mapping) for key in keys if key in src}
        if names:
            if len(names) != 1 or selected_id is not None and selected_id not in names:
                raise ValueError("Conflicting surface obligation selectors")
            return names.pop()
    return selected_id


def _module_target(module, selected_id):
    kinds = {d.kind for d in module.declarations if selected_id is None or d.id == selected_id}
    return _query_target(module.query, selected_id, kinds)


def ast_to_bundle(
    ast: SurfaceModule,
    *,
    manifest: OpenIdentifierManifest | None = None,
    stage: str = "compile",
    selected_id: str | None = None,
) -> dict[str, Any]:
    """Convert any 9-construct SurfaceModule AST into a canonical PrcBundle dict."""
    mf = manifest if manifest is not None else load_import_manifest()
    if manifest is not None:
        _load_manifest_entries(manifest=mf)
    resolved = resolve_surface(ast, mf, _enforce_ir_metadata=False)
    primary = _select_target(resolved, _module_target(ast, selected_id), _LOWERABLE_TARGETS)
    ir_decls: list[dict[str, Any]] = []
    policies: list[dict[str, Any]] = []
    for rd in resolved["declarations"]:
        kind = rd["kind"]
        params_dict = {str(k): str(t) for k, t in rd.get("params", ())}

        bound = frozenset(params_dict) | {name for name, _, _ in rd["let_aliases"]}

        def lower(node):
            return _surface_expr_to_ir(node, bound)

        if kind == "policy":
            policies.append(
                {
                    "kind": "policy",
                    **({"resolved_ref": rd["resolved_ref"]} if rd.get("resolved_ref") is not None else {}),
                    "id": rd["id"],
                    "stratum": rd["stratum"],
                    "params": list(rd.get("params", ())),
                    "imports": list(rd.get("imports", ())),
                    "V_set": list(rd.get("v_set", ())),
                    "ir_slot_ext": rd.get("ir_slot_ext"),
                    "let_aliases": list(rd.get("let_aliases", ())),
                    "premises": [lower(p) for p in rd.get("premises", ())],
                    "scale_sort": rd.get("scale_sort"),
                    "extra_scales": list(rd.get("extra_scales", ())),
                    "obs_map_id": rd.get("obs_map_id"),
                    "conclusion": lower(rd["conclusion"]) if rd["conclusion"] is not None else None,
                    "execution_class": rd.get("execution_class"),
                }
            )
            continue

        if kind == "sys":
            is_periph = rd.get("scale_sort") == "realPeriphery" or rd["stratum"] == "S1/Std3"
            decl_dict: dict[str, Any] = {
                "kind": "sys",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "carrier": {"kind": "Real" if is_periph else "Nat"},
                "scale_sort_explicit": bool(rd.get("scale_sort")),
                "scale_sort": rd.get("scale_sort") or ("realPeriphery" if is_periph else "natOrderedScale"),
                "extra_scales": list(rd.get("extra_scales", ())),
                "enums": list(rd.get("enums", ())),
                "bindings": params_dict,
                "imports": list(rd.get("imports", ())),
                "is_continuous_periphery": is_periph,
            }
        elif kind == "pair":
            pc = rd.get("conclusion") if isinstance(rd.get("conclusion"), Mapping) and rd["conclusion"].get("op") == "pair_compose" else None
            left_sys = pc["left"] if pc else ""
            right_sys = pc["right"] if pc else ""
            allowed_val = lower(pc["allowed"]) if pc else lower(rd.get("allowed_expr"))
            decl_dict = {
                "kind": "pair",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "left_sys": left_sys,
                "right_sys": right_sys,
                "scale_sort": (pc.get("scale") if pc else None) or rd.get("scale_sort"),
                "interchange_proof": pc.get("interchange") if pc else None,
                "right_cancellative_proof": rd.get("right_cancellative_proof"),
                "allowed": {"expr": allowed_val} if allowed_val is not None else {},
                "imports": list(rd.get("imports", ())),
                "params": params_dict,
            }
        elif kind == "map":
            decl_dict = {
                "kind": "map",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "map_kind": rd.get("map_kind") or "obs",
                "source": rd.get("map_source") or "",
                "target": rd.get("map_target") or "",
                "revocable_proof": rd.get("revocable_proof"),
                "conclusion": lower(rd.get("conclusion")),
                "imports": list(rd.get("imports", ())),
                "params": params_dict,
            }
        elif kind == "law":
            decl_dict = {
                "kind": "law",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "params": params_dict,
                "premises": [lower(p) for p in rd.get("premises", ())],
                "conclusion": lower(rd["conclusion"]) if rd["conclusion"] is not None else {},
                "imports": list(rd.get("imports", ())),
                "V_set": list(rd.get("v_set", ())),
            }
        elif kind == "claim":
            decl_dict = {
                "kind": "claim",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "V_set": list(rd.get("v_set", ())),
                "obs_map_id": rd.get("obs_map_id"),
                "premises": [lower(p) for p in rd.get("premises", ())],
                "conclusion": lower(rd["conclusion"]) if rd["conclusion"] is not None else {},
                "imports": list(rd.get("imports", ())),
                "params": params_dict,
            }
        elif kind == "offer":
            decl_dict = {
                "kind": "offer",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "normative_text": rd.get("normative_text") or "",
                "imports": list(rd.get("imports", ())),
            }
        elif kind == "run_monitor":
            decl_dict = {
                "kind": "run_monitor",
                "id": rd["id"],
                "system_id": rd.get("system_id"),
                "stratum": rd["stratum"],
                "V_set": list(rd.get("v_set", ())),
                "obs_map_id": rd.get("obs_map_id"),
                "horizon_T": rd.get("horizon_T") if rd.get("horizon_T") is not None else 0,
                "imports": list(rd.get("imports", ())),
                "monitor_spec": {"conclusion": lower(rd["conclusion"])} if rd.get("conclusion") is not None else {},
            }
        elif kind == "reading":
            decl_dict = {
                "kind": "reading",
                "id": rd["id"],
                "stratum": rd["stratum"],
                "src_span": rd.get("reading_src_span") or "",
                "delta_premise": list(rd.get("reading_delta_premise", ())),
                "reading_role": rd.get("reading_role") or "orthodox",
                "payload": {"conclusion": lower(rd["conclusion"])} if rd.get("conclusion") is not None else {},
                "imports": list(rd.get("imports", ())),
            }
        else:
            raise ValueError(f"Unsupported surface declaration kind {kind!r}")

        if kind in {"sys", "pair", "map", "run_monitor", "law", "claim"}:
            decl_dict["extra_scales"] = list(rd["extra_scales"])
            decl_dict["V_set"] = list(rd["v_set"])
            decl_dict["params"] = params_dict
            decl_dict["dependencies"] = list(rd.get("dependencies", ()))
            decl_dict["let_aliases"] = list(rd["let_aliases"])
            decl_dict["aliases"] = _legacy_aliases(rd)
        if rd.get("resolved_ref") is not None or kind in {"law", "claim"}:
            decl_dict["resolved_ref"] = rd.get("resolved_ref")
        if kind in {"sys", "pair"} and rd.get("conclusion") is not None:
            decl_dict["conclusion"] = lower(rd["conclusion"])
        if rd.get("scale_sort"):
            decl_dict["scale_sort"] = rd["scale_sort"]
        if rd.get("premises"):
            decl_dict["premises"] = [lower(p) for p in rd["premises"]]
        if rd.get("execution_class"):
            decl_dict["execution_class"] = rd["execution_class"]
        if rd.get("ir_slot_ext") is not None:
            decl_dict["ir_slot_ext"] = dict(rd["ir_slot_ext"])
            for key in ("aliases", "expr"):
                if key in decl_dict["ir_slot_ext"]:
                    decl_dict[key] = decl_dict["ir_slot_ext"][key]
        if "lean_anchors" in rd:
            decl_dict["lean_anchors"] = rd["lean_anchors"]
        metadata = rd["ir_metadata"]
        for key in _IR_METADATA_KEYS & metadata.keys():
            if key == "premises" and rd.get("premises"):
                if not ir.same_ir(metadata[key], decl_dict["premises"], proposition=True):
                    raise ValueError("Conflicting native and metadata premises")
            elif key == "conclusion" and kind not in {"run_monitor", "reading", "offer"}:
                raise ValueError("This declaration has a native conclusion")
            elif key == "flat_tables":
                tables = metadata[key]
                if not isinstance(tables, Mapping) or set(tables) != set(ir._flat_table_keys(
                        tables, ir._DECL_FIELDS | _IR_METADATA_KEYS)):
                    raise ValueError("Invalid flat table metadata")
                decl_dict.update(tables)
            elif key == "dependencies":
                deps = metadata[key]
                if not isinstance(deps, (list, tuple)) or not all(isinstance(v, str) for v in deps):
                    raise ValueError("Metadata dependencies must be a sequence of names")
                decl_dict[key] = sorted(set(decl_dict.get(key, ())) | set(deps))
            elif key in {"payload", "monitor_spec"}:
                if not isinstance(metadata[key], Mapping):
                    raise ValueError(f"Metadata {key} must be a mapping")
                decl_dict[key] = {**metadata[key], **decl_dict.get(key, {})}
            else:
                decl_dict[key] = metadata[key]
        ir_decls.append(decl_dict)

    target_ids = ({primary["id"], *primary["dependencies"]} if primary else
                  {d["id"] for d in resolved["declarations"]})
    systems = [d["id"] for d in resolved["declarations"] if d["kind"] == "sys"]
    related_systems = [name for name in systems if name in target_ids]
    primary_sys_id = related_systems[0] if len(related_systems) == 1 else None
    if primary and primary["kind"] == "sys":
        primary_sys_id = primary["id"]
    elif primary and primary["kind"] == "run_monitor" and primary.get("system_id"):
        primary_sys_id = primary["system_id"]
    elif not related_systems and len(systems) == 1:
        primary_sys_id = systems[0]
    if primary_sys_id:
        target_ids.add(primary_sys_id)
    has_periphery = any(
        rd["id"] in target_ids and (rd["stratum"] == "S1/Std3" or rd.get("scale_sort") == "realPeriphery"
                                     or rd.get("execution_class") == "host_lean_only")
        for rd in resolved["declarations"]
    )
    query: dict[str, Any] = {"kind": "continuous_periphery" if has_periphery else stage}
    if primary_sys_id:
        query["system_id"] = primary_sys_id
    if primary and primary["kind"] == "pair":
        query["pair_id"] = primary["id"]
    elif primary and primary["kind"] == "run_monitor":
        query["monitor_id"] = query["run_id"] = primary["id"]
    law = primary if primary and primary["kind"] in {"law", "claim"} else None
    top_entry = None
    authored_body_preserved = bool(law and law["conclusion"])
    if law:
        query["claim_id" if law["kind"] == "claim" else "law_id"] = law["id"]
        shorthand = _resolve_shorthand_entry(law, mf)
        if shorthand:
            top_entry = shorthand.to_dict()
            primary_ir = next(d for d in ir_decls if d["id"] == law["id"])
            primary_ir["conclusion"] = {"op": "raw_conclusion", "text": top_entry["conclusion_template"]}
            primary_ir["premises"] = (list(top_entry["ir_premises"]) or
                                      [{"op": "raw_premise", "text": p} for p in top_entry["required_premises"]])
            authored_body_preserved = False
        else:
            # An explicit authored obligation can use a library theorem only when the entire body matches.
            top_entry = next((e for e in law["manifest_bindings"] if _manifest_body_matches(
                [_surface_expr_to_ir(p) for p in law["premises"]], _surface_expr_to_ir(law["conclusion"]), e
            )), None)
        if top_entry:
            query["manifest_entry_id"] = top_entry["id"]
            query["theorem"] = top_entry.get("upstream_decl") or top_entry["decl"]

    exec_classes = {rd.get("execution_class") for rd in resolved["declarations"] if rd["id"] in target_ids}
    bundle_exec_class = "host_lean_only" if "host_lean_only" in exec_classes or has_periphery else "wasm_pure"
    metadata: dict[str, Any] = {
        "authored_body_preserved": authored_body_preserved,
        "surface_style": ast.source_style,
        "declaration_order": [d.id for d in ast.declarations],
        "surface_scale_sorts": {d.id: d.scale_sort for d in ast.declarations},
        "execution_class": bundle_exec_class,
        "ir_schema_slots": {"adt_type": "型", "pure_fn": "函"},
    }
    if policies:
        metadata["policies"] = policies
    if top_entry:
        metadata["manifest_entry"] = top_entry
        metadata["manifest_entry_id"] = top_entry["id"]

    if ast.query is not None:
        authored_query = dict(ast.query)
        if selected_id is not None and primary:
            selector = {"law": "law_id", "claim": "claim_id", "run_monitor": "monitor_id",
                        "sys": "system_id", "pair": "pair_id"}[primary["kind"]]
            authored_query[selector] = selected_id
        query = authored_query

    target_id = primary["id"] if primary else None
    return {
        "case_id": f"SURFACE_{target_id or (ir_decls[0]['id'] if ir_decls else 'MODULE')}",
        "sub_id": f"SURFACE_{target_id or 'MODULE'}.{stage}",
        "title": "Surface AST lowered PRC bundle",
        "stage": stage,
        "declarations": ir_decls,
        "query": query,
        "metadata": metadata,
    }


to_bundle = ast_to_bundle


def bundle_to_ast(bundle: Mapping[str, Any] | ir.PrcBundle) -> SurfaceModule:
    """Reconstruct a typed SurfaceModule AST from a PrcBundle or bundle dict (all 9 constructs)."""
    raw = bundle.raw if isinstance(bundle, ir.PrcBundle) else dict(bundle)
    decls: list[SurfaceDecl] = []
    dummy_span = SourceSpan(1, 1, 1, end_line=1, channel="channel_1", offending_token="")

    for item in raw.get("declarations", ()):
        kind = str(item["kind"])
        decl_id = str(item["id"])
        default = {"offer": "S3", "reading": "U", "run_monitor": "S2", "claim": "S2", "law": "S1/0ax"}.get(kind, "S1")
        stratum = item.get("stratum", default)
        v_set = ir._commitments(item.get("V_set", ()))
        imports = ir._str_tuple(item.get("imports"))
        exec_cls = item.get("execution_class")
        surface_scale = raw.get("metadata", {}).get("surface_scale_sorts", {}).get(decl_id, item.get("scale_sort"))
        if item.get("scale_sort_explicit") is False and decl_id not in raw.get("metadata", {}).get("surface_scale_sorts", {}):
            surface_scale = None
        ir_ext = dict(item["ir_slot_ext"]) if isinstance(item.get("ir_slot_ext"), Mapping) else None

        raw_params = item.get("params") or item.get("bindings") or {}
        if isinstance(raw_params, Mapping):
            params = tuple((str(k), _validate_lean_type_fragment(v, span=dummy_span)) for k, v in raw_params.items())
        else:
            params = tuple((str(p[0]), _validate_lean_type_fragment(p[1], span=dummy_span)) for p in raw_params)

        aliases_list: list[tuple[str, str, tuple[str, ...]]] = []
        raw_aliases = item.get("aliases", {})
        if item.get("let_aliases"):
            aliases_list = [(a, ref, tuple(vs)) for a, ref, vs in item["let_aliases"]]
        elif isinstance(raw_aliases, Mapping):
            for a_name, a_val in raw_aliases.items():
                rhs = a_val.get("ref", a_val) if isinstance(a_val, Mapping) else a_val
                bound = frozenset(dict(params)) | {a for a, _, _ in aliases_list}
                ref = rhs if isinstance(rhs, str) else _fmt_expr(_ir_expr_to_surface(rhs, bound), "ascii")
                commitments = a_val.get("V_set", ()) if isinstance(a_val, Mapping) else ()
                aliases_list.append((str(a_name), ref, tuple(commitments)))
        preserved = {key: value for key, value in item.items() if key in _IR_METADATA_KEYS and key not in {"let_aliases", "V_set", "premises", "conclusion"}}
        extra_tables = ir._flat_table_keys(item, ir._DECL_FIELDS | _IR_METADATA_KEYS)
        if extra_tables:
            preserved["flat_tables"] = {name: item[name] for name in extra_tables}
        printable = all(ir._QUALIFIED_IDENT_RE.fullmatch(name) for name in v_set)
        if (stratum == "S2@V") != bool(v_set) or not printable or list(v_set) != sorted(set(v_set)):
            preserved["V_set"] = list(v_set)
            v_set = v_set if stratum == "S2@V" else ()
        if kind in {"reading", "run_monitor", "offer"} and "conclusion" in item:
            preserved["conclusion"] = item["conclusion"]
        if raw_aliases and not item.get("let_aliases"):
            # Legacy alias projections carry their own taint-export obligations.
            preserved["let_aliases"] = []
        # The body of a monitor/reading already has a surface representation.
        for owner, key in (("run_monitor", "monitor_spec"), ("reading", "payload")):
            if kind == owner and key in preserved:
                if not isinstance(preserved[key], Mapping):
                    raise ValueError(f"{key} must be a mapping")
                preserved[key] = {k: v for k, v in preserved[key].items() if k != "conclusion"}
        bound = frozenset(dict(params)) | {a for a, _, _ in aliases_list}

        def lift(node):
            return _ir_expr_to_surface(node, bound)

        if kind == "sys":
            decls.append(
                SurfaceDecl(
                    kind="sys",
                    id=decl_id,
                    stratum=stratum,
                    v_set=v_set,
                    scale_sort=surface_scale,
                    extra_scales=tuple(str(x) for x in item.get("extra_scales", ())),
                    map_kind=None,
                    params=params,
                    imports=imports,
                    let_aliases=tuple(aliases_list),
                    premises=tuple(lift(p) for p in item.get("premises", ())),
                    conclusion=lift(item.get("conclusion")),
                    allowed_expr=None,
                    reading_src_span=None,
                    reading_delta_premise=(),
                    reading_role=None,
                    normative_text=None,
                    lean_anchors_forbidden_attempt=tuple(item.get("lean_anchors", ())),
                    enums=tuple(str(x) for x in item.get("enums", ())),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                )
            )
        elif kind == "pair":
            allowed_raw = item.get("allowed", {})
            allowed_body = allowed_raw.get("expr", allowed_raw if "op" in allowed_raw else None)
            allow_expr = lift(allowed_body)
            pair_conc = {
                "op": "pair_compose",
                "left": str(item.get("left_sys", "")),
                "right": str(item.get("right_sys", "")),
                "allowed": allow_expr,
                "scale": item.get("scale_sort"),
                "interchange": item.get("interchange_proof"),
            }
            decls.append(
                SurfaceDecl(
                    kind="pair",
                    right_cancellative_proof=item.get("right_cancellative_proof"),
                    id=decl_id,
                    stratum=stratum,
                    v_set=v_set,
                    scale_sort=surface_scale,
                    extra_scales=tuple(item.get("extra_scales", ())),
                    map_kind=None,
                    params=params,
                    imports=imports,
                    let_aliases=tuple(aliases_list),
                    premises=tuple(lift(p) for p in item.get("premises", ())),
                    conclusion=(lift(item["conclusion"]) if item.get("conclusion") is not None else
                                pair_conc if allow_expr is not None and item.get("left_sys") and item.get("right_sys") else None),
                    allowed_expr=allow_expr,
                    reading_src_span=None,
                    reading_delta_premise=(),
                    reading_role=None,
                    normative_text=None,
                    lean_anchors_forbidden_attempt=tuple(item.get("lean_anchors", ())),
                    enums=(),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                )
            )
        elif kind == "map":
            decls.append(
                SurfaceDecl(
                    kind="map",
                    id=decl_id,
                    stratum=stratum,
                    v_set=v_set,
                    scale_sort=surface_scale,
                    extra_scales=tuple(item.get("extra_scales", ())),
                    map_kind=str(item.get("map_kind", "obs")),
                    params=params,
                    imports=imports,
                    let_aliases=tuple(aliases_list),
                    premises=tuple(lift(p) for p in item.get("premises", ())),
                    conclusion=lift(item.get("conclusion")),
                    allowed_expr=None,
                    reading_src_span=None,
                    reading_delta_premise=(),
                    reading_role=None,
                    normative_text=None,
                    lean_anchors_forbidden_attempt=tuple(item.get("lean_anchors", ())),
                    enums=(),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    revocable_proof=item.get("revocable_proof"),
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                    map_source=item.get("source") or None,
                    map_target=item.get("target") or None,
                )
            )
        elif kind in {"law", "claim"}:
            prems = tuple(lift(p) for p in item.get("premises", ()) if p is not None)
            conc = lift(item["conclusion"]) if item.get("conclusion") not in (None, {}) else None
            if conc is None and item.get("expr") is not None:
                conc = lift(item["expr"])
            decls.append(
                SurfaceDecl(
                    kind=kind,
                    id=decl_id,
                    stratum=stratum,
                    v_set=v_set,
                    scale_sort=surface_scale,
                    extra_scales=tuple(str(x) for x in item.get("extra_scales", ())),
                    map_kind=None,
                    params=params,
                    imports=imports,
                    let_aliases=tuple(aliases_list),
                    premises=prems,
                    conclusion=conc,
                    allowed_expr=None,
                    reading_src_span=None,
                    reading_delta_premise=(),
                    reading_role=None,
                    normative_text=None,
                    lean_anchors_forbidden_attempt=tuple(item.get("lean_anchors", ())),
                    enums=(),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                )
            )
        elif kind == "offer":
            decls.append(
                SurfaceDecl(
                    kind="offer",
                    id=decl_id,
                    stratum=stratum,
                    v_set=(),
                    scale_sort=surface_scale,
                    extra_scales=tuple(item.get("extra_scales", ())),
                    map_kind=None,
                    params=(),
                    imports=imports,
                    let_aliases=(),
                    premises=tuple(lift(p) for p in item.get("premises", ())),
                    conclusion=None,
                    allowed_expr=None,
                    reading_src_span=None,
                    reading_delta_premise=(),
                    reading_role=None,
                    normative_text=str(item.get("normative_text", "")),
                    lean_anchors_forbidden_attempt=tuple(str(x) for x in item.get("lean_anchors", ())),
                    enums=(),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                )
            )
        elif kind == "run_monitor":
            mon_spec = item.get("monitor_spec", {})
            conc = lift(mon_spec.get("conclusion")) if isinstance(mon_spec, Mapping) and "conclusion" in mon_spec else None
            decls.append(
                SurfaceDecl(
                    kind="run_monitor",
                    id=decl_id,
                    stratum=stratum,
                    v_set=v_set,
                    scale_sort=surface_scale,
                    extra_scales=tuple(item.get("extra_scales", ())),
                    map_kind=None,
                    params=params,
                    imports=imports,
                    let_aliases=tuple(aliases_list),
                    premises=tuple(lift(p) for p in item.get("premises", ())),
                    conclusion=conc,
                    allowed_expr=None,
                    reading_src_span=None,
                    reading_delta_premise=(),
                    reading_role=None,
                    normative_text=None,
                    lean_anchors_forbidden_attempt=tuple(item.get("lean_anchors", ())),
                    enums=(),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                    horizon_T=item.get("horizon_T"),
                )
            )
        elif kind == "reading":
            payload = item.get("payload", {})
            conc = lift(payload.get("conclusion")) if isinstance(payload, Mapping) and "conclusion" in payload else None
            decls.append(
                SurfaceDecl(
                    kind="reading",
                    id=decl_id,
                    stratum=stratum,
                    v_set=(),
                    scale_sort=surface_scale,
                    extra_scales=tuple(item.get("extra_scales", ())),
                    map_kind=None,
                    params=(),
                    imports=imports,
                    let_aliases=(),
                    premises=tuple(lift(p) for p in item.get("premises", ())),
                    conclusion=conc,
                    allowed_expr=None,
                    reading_src_span=str(item.get("src_span") or ""),
                    reading_delta_premise=ir._str_tuple(item.get("delta_premise")),
                    reading_role=str(item.get("reading_role", "orthodox")),
                    normative_text=None,
                    lean_anchors_forbidden_attempt=tuple(item.get("lean_anchors", ())),
                    enums=(),
                    resolved_ref=item.get("resolved_ref"),
                    span=dummy_span,
                    lean_anchors_present="lean_anchors" in item,
                    execution_class=exec_cls,
                    ir_slot_ext=ir_ext, ir_metadata=preserved,
                    obs_map_id=item.get("obs_map_id"),
                )
            )

        # With no native body there is no sequent on which to print premises.
        if item.get("premises") and decls[-1].conclusion is None:
            preserved["premises"] = item["premises"]

    for pol in raw.get("metadata", {}).get("policies", ()):
        policy_params = tuple(dict(pol.get("params", ())).items())
        policy_bound = frozenset(dict(policy_params)) | {name for name, _, _ in pol.get("let_aliases", ())}
        decls.append(
            SurfaceDecl(
                kind="policy",
                id=str(pol["id"]),
                stratum=str(pol.get("stratum", "S1/0ax")),
                v_set=ir._commitments(pol.get("V_set", ())),
                scale_sort=pol.get("scale_sort"),
                extra_scales=tuple(pol.get("extra_scales", ())),
                map_kind=None,
                params=policy_params,
                imports=ir._str_tuple(pol.get("imports")),
                let_aliases=tuple((a, r, tuple(vs)) for a, r, vs in pol.get("let_aliases", ())),
                premises=tuple(_ir_expr_to_surface(p, policy_bound) for p in pol.get("premises", ())),
                conclusion=_ir_expr_to_surface(pol.get("conclusion"), policy_bound),
                allowed_expr=None,
                reading_src_span=None,
                reading_delta_premise=(),
                reading_role=None,
                normative_text=None,
                lean_anchors_forbidden_attempt=(),
                enums=(),
                resolved_ref=pol.get("resolved_ref"),
                span=dummy_span,
                execution_class=pol.get("execution_class"),
                ir_slot_ext=pol.get("ir_slot_ext"),
                obs_map_id=pol.get("obs_map_id"),
            )
        )

    order = {name: i for i, name in enumerate(raw.get("metadata", {}).get("declaration_order", ()))}
    if order:
        decls.sort(key=lambda d: order.get(d.id, len(order)))
    module = SurfaceModule(declarations=tuple(decls), source_style="wen")
    query = raw.get("query", {})
    if "query" in raw:
        derived_keys = {"kind", "system_id", "pair_id", "law_id", "claim_id", "monitor_id", "run_id",
                        "manifest_entry_id", "theorem"}
        if query.keys() <= derived_keys:
            try:
                derived = ast_to_bundle(module, stage=raw.get("stage", "compile"))["query"]
            except ValueError:
                derived = None
            if ir.same_ir(derived, query):
                return module
        module = replace(module, query=dict(query))
    return module


from_bundle = bundle_to_ast


# ---------------------------------------------------------------------------
# Primer v1 Sync Checker (`check_primer_sync`)
# ---------------------------------------------------------------------------


def check_primer_sync(primer_path: Path | str | None = None) -> dict[str, Any]:
    """Validate `PR1-PR5` and canonical symbols against `_process/PREMISE-REFUTATION-COMPILER-PLAN.md` (`Primer v1`)."""
    p_path = Path(primer_path) if primer_path is not None else DEFAULT_PRIMER_PATH
    if not p_path.is_file():
        return {
            "synced": False,
            "primer_path": str(p_path),
            "mismatches": [f"Primer document not found at {p_path}"],
            "pr_checks": {},
        }
    text = p_path.read_text(encoding="utf-8")
    sec_match = re.search(r"## 四、启蒙字表 Primer v1.*?(?=\n## 五、|\Z)", text, flags=re.DOTALL)
    if not sec_match:
        return {
            "synced": False,
            "primer_path": str(p_path),
            "mismatches": ["Section `## 四、启蒙字表 Primer v1` not found"],
            "pr_checks": {},
        }
    primer_text = sec_match.group(0)
    mismatches: list[str] = []

    required_keywords = ("系", "耦", "映", "律", "测", "愿", "行", "监", "读", "策")
    for kw in required_keywords:
        if kw not in primer_text:
            mismatches.append(f"Missing construct keyword {kw!r} in Primer v1")
        if kw not in KEYWORD_WEN_TO_KIND:
            mismatches.append(f"Keyword {kw!r} missing from KEYWORD_WEN_TO_KIND")

    required_ops = ("同", "界同", "拟确", "□", "闭", "核", "零", "前", "几", "解锁", "独", "返", "⊗")
    for op in required_ops:
        if op not in primer_text:
            mismatches.append(f"Missing canonical operator {op!r} in Primer v1")

    for tag in ("[S1/0ax]", "[S1/Std3]", "[S2]", "[S2@V]", "[S3]", "[U]"):
        if tag not in primer_text:
            mismatches.append(f"Missing stratum tag {tag!r} in Primer v1")

    # Executable PR1-PR5 checks
    pr_checks: dict[str, bool] = {}

    # PR1: precedence `前[False] ⊩ True ↔ False` -> `False -> (True <-> False)`
    try:
        m1 = parse_surface("律 pr1 [S1/0ax] := 前[False] ⊩ True ↔ False")
        pr1_ok = (
            m1.declarations[0].conclusion is not None
            and m1.declarations[0].conclusion.get("op") == "iff"
            and "⊩ (True ↔ False)" in to_wen(m1)
        )
    except SurfaceParseError:
        pr1_ok = False
    pr_checks["PR1"] = pr1_ok
    if not pr1_ok:
        mismatches.append("PR1 precedence check failed")

    # PR2: `同[L]` homograph rejected vs `界同[L]` accepted
    pr2_ok = False
    try:
        resolve_surface(parse_surface("律 pr2 [S1/0ax] (L : ContextFamily) := 同[L] s t"))
    except SurfaceParseError as exc:
        if exc.code == ir.COMPILE_ERR_HOMOGRAPH:
            try:
                resolve_surface(parse_surface("律 pr2_ok [S1/0ax] (L : ContextFamily) := 界同[L] s t"))
                pr2_ok = True
            except SurfaceParseError:
                pr2_ok = False
    pr_checks["PR2"] = pr2_ok
    if not pr2_ok:
        mismatches.append("PR2 homograph check failed")

    # PR3: multi-scale bare `≤` rejected, annotated accepted
    pr3_ok = False
    try:
        resolve_surface(
            parse_surface(
                "系 S [S1/0ax] { scale = natOrderedScale; extra_scales = [natEqScale] }\n"
                "律 pr3 [S1/0ax] := 0 ≤ 1"
            )
        )
    except SurfaceParseError as exc:
        if exc.code == ir.COMPILE_ERR_SCALE_AMBIGUITY:
            try:
                resolve_surface(
                    parse_surface(
                        "系 S [S1/0ax] { scale = natOrderedScale; extra_scales = [natEqScale] }\n"
                        "律 pr3_ok [S1/0ax] := 零[natOrderedScale] ≤[natOrderedScale] 1"
                    )
                )
                pr3_ok = True
            except SurfaceParseError:
                pr3_ok = False
    pr_checks["PR3"] = pr3_ok
    if not pr3_ok:
        mismatches.append("PR3 scale ambiguity check failed")

    # PR4: un-proved `映[撤]` rejected + scope collision rejected
    pr4_ok = False
    try:
        resolve_surface(parse_surface("映[撤] pi [S1/0ax] (c : C)"))
    except SurfaceParseError as exc:
        if exc.code == ir.COMPILE_ERR_REVOCABLE:
            try:
                resolve_surface(parse_surface("映[撤] pi [S1/0ax] (c : C) { revocable = hRev }"))
                pr4_ok = True
            except SurfaceParseError:
                pr4_ok = False
    pr_checks["PR4"] = pr4_ok
    if not pr4_ok:
        mismatches.append("PR4 revocable handoff check failed")

    # PR5: smuggling rejected, `.«映»`/`.«行»` & `映[obs] obs` accepted
    pr5_ok = False
    try:
        resolve_surface(parse_surface("律 pr5_bad [S1/0ax] := 善"))
    except SurfaceParseError as exc:
        if exc.code == ir.COMPILE_ERR_SMUGGLE:
            try:
                resolve_surface(
                    parse_surface(
                        "映[obs] obs [S1/0ax] (x : S)\n"
                        "律 pr5_ok [S1/0ax] (x : Sys) := x.«映» = x.«行»"
                    )
                )
                pr5_ok = True
            except SurfaceParseError:
                pr5_ok = False
    pr_checks["PR5"] = pr5_ok
    if not pr5_ok:
        mismatches.append("PR5 smuggling/field-disambiguation check failed")

    return {
        "synced": len(mismatches) == 0,
        "primer_path": str(p_path),
        "primer_line_count": len(primer_text.splitlines()),
        "checked_keywords": list(required_keywords),
        "checked_operators": list(required_ops),
        "pr_checks": pr_checks,
        "mismatches": mismatches,
    }


# ---------------------------------------------------------------------------
# Lowering Open-Manifest Surface Declarations to PrcBundle (Target A / B)
# ---------------------------------------------------------------------------


def _template_ir(text: str) -> dict[str, Any] | None:
    """Parse only fully representable templates; unsupported Lean syntax never matches."""
    if not text:
        return None
    try:
        mod = parse_surface("law template [S1/0ax] := " + text)
        if len(mod.declarations) == 1:
            return _surface_expr_to_ir(mod.declarations[0].conclusion)
    except (SurfaceParseError, ValueError):
        pass
    return None


def _manifest_conclusion_matches(conclusion: Mapping[str, Any], entry: Mapping[str, Any]) -> bool:
    template = str(entry.get("conclusion_template", ""))
    if not template:
        return False
    if ir.same_ir(conclusion, {"op": "raw_conclusion", "text": template}):
        return True
    parsed = _template_ir(template)
    if parsed is None:
        return False
    return ir.same_ir(_alpha_normalize_expr(conclusion, {}, [0]), _alpha_normalize_expr(parsed, {}, [0]))


def _manifest_body_matches(premises: Sequence[Mapping[str, Any]], conclusion: Mapping[str, Any],
                           entry: Mapping[str, Any]) -> bool:
    if not _manifest_conclusion_matches(conclusion, entry):
        return False
    spec = _manifest_entry_to_theorem_spec(entry)
    used: set[str] = set()
    for premise in premises:
        binder = _match_premise_binder(premise, spec, used)
        if binder is None:
            return False
        used.add(binder)
    return len(used) == len(spec.binders)


def _resolve_shorthand_entry(decl_or_rd: SurfaceDecl | Mapping[str, Any],
                             mf: OpenIdentifierManifest) -> ManifestEntry | None:
    rd = vars(decl_or_rd) if isinstance(decl_or_rd, SurfaceDecl) else decl_or_rd
    if rd.get("premises") or (rd.get("ir_metadata") or {}).get("premises"):
        return None
    conclusion = rd.get("conclusion")
    if conclusion is None:
        name = rd.get("resolved_ref") or rd["id"]
    elif conclusion.get("op") == "ident":
        name = conclusion["name"]
    else:
        return None
    local = {p[0] for p in rd.get("params", ())} | {a for a, _, _ in rd.get("let_aliases", ())}
    return None if name in local or name.partition(".")[0] in local else mf.lookup(name)


def _select_target(resolved: Mapping[str, Any], selected_id: str | None, kinds: set[str]) -> dict[str, Any] | None:
    declarations = resolved["declarations"]
    if selected_id is None:
        return next((rd for rd in reversed(declarations) if rd["kind"] in {"law", "claim"}), None)
    for rd in declarations:
        if selected_id and rd["id"] == selected_id and rd["kind"] in kinds:
            return rd
    raise ir.PrcCompileError("INVALID_INPUT", f"Unknown or invalid target declaration {selected_id!r}")


_LOWERABLE_TARGETS = {"law", "claim", "pair", "run_monitor", "sys"}


def lower_surface(
    source_or_ast: str | SurfaceModule,
    *,
    manifest: OpenIdentifierManifest | None = None,
    stage: str = "compile",
    selected_id: str | None = None,
) -> dict[str, Any]:
    """Lower a SurfaceModule or surface source string to a PrcBundle dict, faithfully preserving authored bodies."""
    mf = manifest if manifest is not None else load_import_manifest()
    mod = parse_surface(source_or_ast) if isinstance(source_or_ast, str) else source_or_ast
    resolved = resolve_surface(mod, mf)
    sel = _select_target(resolved, _module_target(mod, selected_id), _LOWERABLE_TARGETS)
    if sel and sel["kind"] in {"law", "claim"} and sel["manifest_bindings"]:
        return build_manifest_bundle_from_surface(mod, manifest=mf, stage=stage, selected_id=selected_id)
    bundle_dict = ast_to_bundle(mod, manifest=mf, stage=stage, selected_id=selected_id)
    return {
        "verdict": "LOWERED_OK",
        "exit_code": 0,
        "bundle_dict": bundle_dict,
        "resolved": resolved,
    }


def build_manifest_bundle_from_surface(
    source_or_ast: str | SurfaceModule,
    *,
    manifest: OpenIdentifierManifest | None = None,
    stage: str = "compile",
    selected_id: str | None = None,
) -> dict[str, Any]:
    """Parse four-channel surface source, resolve via manifest, and lower faithfully to a PrcBundle dict."""
    mf = manifest if manifest is not None else load_import_manifest()
    mod = parse_surface(source_or_ast) if isinstance(source_or_ast, str) else source_or_ast
    resolved = resolve_surface(mod, mf)
    target = _select_target(resolved, _module_target(mod, selected_id), {"law", "claim"})
    if target is None:
        raise SurfaceParseError(
            ir.COMPILE_ERR_MISSING_PREMISE,
            "No law or claim declaration found in surface module",
        )
    base_bundle = ast_to_bundle(mod, manifest=mf, stage=stage, selected_id=selected_id)
    entry = base_bundle["metadata"].get("manifest_entry")
    if entry is None:
        return {"verdict": "LOWERED_OK", "exit_code": 0,
                "bundle_dict": base_bundle, "resolved": resolved}
    is_periph = (
        entry["module"] == "CompilerTarget.Periphery"
        or entry["stratum"] == "S1/Std3"
        or bool(entry.get("noncomputable"))
    )
    shorthand = _resolve_shorthand_entry(target, mf) is not None
    exec_cls = target["execution_class"]
    declarations = base_bundle["declarations"]
    law = next(d for d in declarations if d["id"] == target["id"])
    if shorthand:
        if not law["params"]:
            law["params"] = {t["name"]: t["type"] for t in entry["telescope"]}
    sys_id = "parameters"
    existing_system = next((d for d in declarations if d["id"] == base_bundle["query"].get("system_id")), None)
    if existing_system:
        sys_id = existing_system["id"]
    else:
        while any(d["id"] == sys_id for d in declarations):
            sys_id += "_"
        declarations.insert(0, {
            "kind": "sys", "id": sys_id,
            "carrier": {"kind": "Real" if is_periph else "Nat"},
            "scale_sort": "realPeriphery" if is_periph else "natOrderedScale",
            "is_continuous_periphery": is_periph, "execution_class": exec_cls,
        })
    bundle_dict = base_bundle
    bundle_dict["query"]["system_id"] = sys_id
    bundle_dict["metadata"].update({"noncomputable": entry["noncomputable"], "zero_parser_edit": True})
    bundle_dict["title"] = f"Surface open-manifest obligation for {entry['wen_name']} ({entry['en_name']})"
    _validate_backend_reasons(entry)
    if stage == "refute" and "target_b" not in entry["supported_backends"]:
        checked = ir.compile_check_bundle(ir.parse_prc_bundle(bundle_dict))
        if not checked.ok:
            return checked.to_dict()
        reason = entry.get("unsupported_backend_reasons", {}).get(
            "target_b", ir.VERDICT_UNBOUNDED_DELEGATE
        )
        return {
            "verdict": reason,
            "exit_code": ir.verdict_exit_code(reason),
            "manifest_entry": entry,
            "noncomputable": entry["noncomputable"],
            "supported_backends": entry["supported_backends"],
            "resolved": resolved,
        }
    return {
        "verdict": "LOWERED_OK",
        "exit_code": 0,
        "manifest_entry": entry,
        "bundle_dict": bundle_dict,
        "resolved": resolved,
    }

def zh_grammar_request(text: str, grammar: str, scope_path: Path | None) -> dict | None:
    """Select a scoped expression request while preserving PRC1 bundle dispatch."""
    if grammar == "prc1":
        if scope_path is not None:
            raise ValueError("--scope applies to zh_grammar")
        return None
    explicit = grammar == "zh_grammar" or scope_path is not None
    if text.lstrip().startswith("{"):
        raw = ir.loads_exact_json(text)
        matches = ({"scope", "source"} <= raw.keys() or
                   raw.get("schema_id") == "prc-zh-grammar-v1")
        if not explicit and ("declarations" in raw or not matches):
            return None
        request = zh_grammar.load_golden_json(text)
    elif explicit:
        request = {"source": text}
    else:
        return None
    if scope_path is not None:
        if "scope" in request:
            raise ValueError("Provide the scope in the request or with --scope")
        request["scope"] = zh_grammar.load_golden_json(scope_path.read_text(encoding="utf-8"))
    return request


def _grammar_error(diag: zh_grammar.GrammarDiagnostic) -> dict:
    return {"ok": False, "verdict": "COMPILE_ERROR", "exit_code": 4,
            "diagnostic": zh_grammar.diagnostic_to_dict(diag)}


def run_zh_grammar(command: str, request: dict) -> dict:
    g = zh_grammar
    try:
        scope = g.scope_from_dict(request["scope"])
        source = request["source"]
        if not isinstance(source, str):
            raise ValueError("source must be text")
        host = request.get("host_lean_only", False)
        if type(host) is not bool:
            raise ValueError("host_lean_only must be boolean")
        entry = request.get("entry", "expr")
        if command == "compile" and entry == "lower":
            options = request.get("input", {})
            if not isinstance(options, dict):
                raise ValueError("lowering input must be an object")
            options = dict(options)
            if options.get("target_obligation") is not None:
                options["target_obligation"] = g.expr_from_dict(options["target_obligation"])
            ast, diag = g.lower_obligation(source, scope, **options)
            if diag:
                return _grammar_error(diag)
            report = {"ast": g.expr_to_dict(ast), "verdict": "LOWERED_OK"}
        else:
            expected = request.get("expected_type")
            ty = None if expected is None else g.ty_from_dict(expected)
            result, diag = g.elaborate(source, scope, expected_type=ty, entry=entry)
            if diag:
                return _grammar_error(diag)
            surfaces = ("math", "zh", "ascii")
            report = {style: getattr(result, style) for style in surfaces}
            report.update(ast=g.expr_to_dict(result.ast), type=g.ty_to_dict(result.ty),
                          advisories=[asdict(a) for a in result.advisories],
                          token_disambiguation=[asdict(t) for t in CANONICAL_TOKEN_DISAMBIGUATION],
                          verdict="PASSED_TYPECHECK")
            if command == "roundtrip":
                for style in surfaces:
                    again, diag = g.elaborate(report[style], scope)
                    if diag:
                        return _grammar_error(diag)
                    report["alpha_" + style] = g.alpha_equiv(result.ast, again.ast)
                    if not report["alpha_" + style] or any(getattr(again, s) != report[s] for s in surfaces):
                        return {**report, "ok": False, "verdict": "COMPILE_ERROR", "exit_code": 4,
                                "reason": f"{style} failed canonical roundtrip"}
        if command == "compile" and host:
            report["verdict"] = ir.VERDICT_UNBOUNDED_DELEGATE
        return {**report, "ok": True, "exit_code": 0}
    except (TypeError, ValueError, KeyError) as exc:
        diag = g.GrammarDiagnostic(g.ErrorCode.MANIFEST, g.Span(0, 0), (), (), (str(exc),))
        return _grammar_error(diag)


WALL3_SURFACE_HEADS_18: tuple[str, ...] = tuple("形关称构类型函系尺监锚令配施前链理公")
WALL3_CP1_CONFLICT_GLYPHS: frozenset[str] = frozenset({"用", "读", "引", "假"})
WALL3_IDIOM_DRIFT_LEXICON: dict[str, tuple[str, ...]] = dict(ir.WALL3_IDIOM_DRIFT)
WALL3_UNMAPPED_YET_GLYPHS: frozenset[str] = ir.WALL3_UNMAPPED_YET
WALL3_DANG_THREE_WAY_SPLIT: dict[str, str] = dict(ir.WALL3_DANG_SPLIT)


def classify_wall3_surface_token(token: str) -> dict[str, Any]:
    """Rule-2 safe surface token classifier for `prc_surface` (preserves `unmapped_yet` & `idiom_drift`)."""
    if token in WALL3_IDIOM_DRIFT_LEXICON:
        return {
            "token": token,
            "status": "idiom_drift",
            "criteria": list(WALL3_IDIOM_DRIFT_LEXICON[token]),
        }
    if token in WALL3_UNMAPPED_YET_GLYPHS:
        return {"token": token, "status": "unmapped_yet"}
    if token == "当":
        return {
            "token": token,
            "status": "homograph_requires_split",
            "split": dict(WALL3_DANG_THREE_WAY_SPLIT),
        }
    if token == "否则":
        return {
            "token": token,
            "status": "classical_reduction",
            "target": list(ir.WALL3_FOUZE_REDUCTION),
        }
    if token in WALL3_CP1_CONFLICT_GLYPHS:
        return {"token": token, "status": "cp1_fiber_disambiguated"}
    if token in WALL3_SURFACE_HEADS_18:
        return {"token": token, "status": "syntactic_or_register_head"}
    return {"token": token, "status": "surface_token"}

