"""Native V5 surface syntax (.wenv5) compiler, decompiler, and round-trip verifier.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass, fields, replace
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
from typing import Any

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parent.parent.parent.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from cost_counter import audit_ast_hygiene, count_python_m_loc  # noqa: E402
from d_ledger import is_nonempty_str, is_strict_int  # noqa: E402
from d_phi import (  # noqa: E402
    ALLOWED_EXPR_KINDS,
    ALLOWED_OBLIGS_TOP,
    FORBIDDEN_AST_KINDS,
    FORBIDDEN_LEAN_TOKENS,
    TAINT_EFF,
    TAINT_S2,
    VALID_TAGS,
    AdmittedDomain,
    CheckerRecord,
    Obligs,
    OpenSlot,
    UseDecl,
    _verify_anchor_str,
    eval_use,
    extract_obligs_from_lean,
    parse_restricted_obligs,
)

SURFACE_VERSION = 1
ALLOWED_RULE_OPS = frozenset({"eq", "gt", "ge", "in"})
ALLOWED_LEAN_DECL_KINDS = frozenset({
    "theorem", "def", "structure", "abbrev", "inductive", "lemma",
})
UNSAFE_META_KEYWORDS = FORBIDDEN_LEAN_TOKENS | frozenset({
    "import", "open", "macro", "syntax", "elab", "eval", "local", "scoped",
    "namespace", "section", "variable", "attribute", "instance",
})
BARE_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
SCI_OR_FLOAT_RE = re.compile(r"^-?\d+(?:\.\d+|\d*[eE][+-]?\d+)")

USE_DECL_FIELDS = frozenset({
    "use_id", "target_ref", "stage_epoch", "scope", "unit", "source",
    "target_claim", "admitted_domain", "open_slots", "dep_edges",
    "obligs", "checker", "actual_in_d_slot_id", "default_tag",
    "m4_risk_authorized",
})
DOMAIN_FIELDS = frozenset({
    "domain_id", "init_pred_name", "non_empty_witness",
    "domain_rules", "init_cover_ok", "invariant_w_ok",
    "init_cover_anchor", "invariant_w_anchor",
})
SLOT_FIELDS = frozenset({
    "slot_id", "role", "slot_ty", "override_target_ref", "override_epoch",
    "override_scope", "override_unit", "override_source", "override_tag",
    "taint_flags", "eff_termination_proved",
})
OBLIGS_FIELDS = frozenset({
    "kind", "binders", "proof_used", "carrier_req", "claim_fields", "expr_kinds",
})
CHECKER_FIELDS = frozenset({
    "checker_id", "soundness_anchor", "residual_assumptions",
})


class SurfaceSyntaxError(ValueError):
    """Fail-closed syntax or grammar violation in `.wenv5` surface text."""


class SurfaceDuplicateError(SurfaceSyntaxError):
    """Fail-closed duplicate key, duplicate block, or duplicate identifier."""


class UnsafeMetaDirectiveError(SurfaceSyntaxError):
    """Fail-closed rejection of unsafe Lean/meta directives or forbidden tokens."""


class SurfaceValidationError(SurfaceSyntaxError):
    """Fail-closed semantic, type, or Lean-extraction validation failure."""


@dataclass(frozen=True)
class Token:
    kind: str
    value: Any
    line: int
    col: int


@dataclass(frozen=True)
class ParsedDomainAst:
    domain_id: str
    init_pred_name: str
    non_empty_witness: dict[str, Any] | None
    domain_rules: dict[str, tuple[str, Any]]
    init_cover_ok: bool | None
    invariant_w_ok: bool | None
    init_cover_anchor: str
    invariant_w_anchor: str


@dataclass(frozen=True)
class ParsedSlotAst:
    slot_id: str
    role: str
    slot_ty: str
    overrides: dict[str, Any]


@dataclass(frozen=True)
class ParsedLeanAst:
    kind: str
    refs: tuple[str, ...]
    claim_fields: tuple[str, ...]
    carrier_req: tuple[str, ...] | None
    aliases: dict[str, str] | None
    branch_index: int | None = None


@dataclass(frozen=True)
class ParsedObligsAst:
    kind: str
    binders: tuple[str, ...]
    proof_used: tuple[str, ...]
    carrier_req: tuple[str, ...]
    claim_fields: tuple[str, ...]
    expr_kinds: tuple[str, ...] | None


@dataclass(frozen=True)
class ParsedCheckerAst:
    checker_id: str
    soundness_anchor: str | None
    residual_assumptions: tuple[str, ...]


@dataclass(frozen=True)
class ParsedUseAst:
    use_id: str
    scalars: dict[str, Any]
    domain: ParsedDomainAst
    slots: tuple[ParsedSlotAst, ...]
    edges: tuple[tuple[str, str], ...] | None
    lean: ParsedLeanAst | None
    obligs: ParsedObligsAst | None
    checker: ParsedCheckerAst


def _scan_string(src: str, pos: int, line: int, col: int) -> tuple[str, int, int, int]:
    n = len(src)
    i = pos + 1
    c = col + 1
    chars: list[str] = []
    while i < n:
        ch = src[i]
        if ch == "\n":
            raise SurfaceSyntaxError(f"unterminated_string at {line}:{col}")
        if ch == '"':
            return ("".join(chars), i + 1, line, c + 1)
        if ch == "\\":
            if i + 1 >= n:
                raise SurfaceSyntaxError(f"unterminated_escape at {line}:{c}")
            esc = src[i + 1]
            esc_map = {'"': '"', "\\": "\\", "n": "\n", "t": "\t", "r": "\r"}
            if esc not in esc_map:
                raise SurfaceSyntaxError(f"invalid_escape:\\{esc} at {line}:{c}")
            chars.append(esc_map[esc])
            i += 2
            c += 2
            continue
        chars.append(ch)
        i += 1
        c += 1
    raise SurfaceSyntaxError(f"unterminated_string at {line}:{col}")


def _scan_number_or_frac(
    src: str, pos: int, line: int, col: int,
) -> tuple[Token, int, int]:
    m_bad = SCI_OR_FLOAT_RE.match(src, pos)
    if m_bad is not None:
        raise SurfaceSyntaxError(
            f"float_literal_forbidden:{m_bad.group(0)} at {line}:{col}",
        )
    m_frac = re.match(r"(-?\d+)/(\d+)", src[pos:])
    if m_frac is not None:
        end = pos + len(m_frac.group(0))
        if end < len(src) and (src[end].isalnum() or src[end] in "._"):
            raise SurfaceSyntaxError(
                f"malformed_fraction_token at {line}:{col}",
            )
        num = int(m_frac.group(1))
        den = int(m_frac.group(2))
        if den <= 0:
            raise SurfaceValidationError(f"zero_denominator at {line}:{col}")
        tok = Token("FRAC", Fraction(num, den), line, col)
        return (tok, end, col + len(m_frac.group(0)))
    m_int = re.match(r"-?\d+", src[pos:])
    if m_int is None:
        raise SurfaceSyntaxError(f"malformed_number at {line}:{col}")
    end = pos + len(m_int.group(0))
    if end < len(src) and (src[end].isalpha() or src[end] == "_"):
        raise SurfaceSyntaxError(f"malformed_number_suffix at {line}:{col}")
    return (Token("INT", int(m_int.group(0)), line, col), end, col + len(m_int.group(0)))


def tokenize_wenv5(src: str) -> list[Token]:
    tokens: list[Token] = []
    i, n, line, col = 0, len(src), 1, 1
    while i < n:
        ch = src[i]
        if ch in (" ", "\t", "\r"):
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "#" or src[i : i + 2] == "@[":
            raise UnsafeMetaDirectiveError(
                f"unsafe_meta_directive:{src[i : i + 12].strip()} at {line}:{col}",
            )
        if ch == '"':
            val, i, line, col = _scan_string(src, i, line, col)
            tokens.append(Token("STR", val, line, col))
            continue
        if src[i : i + 2] == "->":
            tokens.append(Token("ARROW", "->", line, col))
            i += 2
            col += 2
            continue
        if ch in "{}[]=," :
            tokens.append(Token(ch, ch, line, col))
            i += 1
            col += 1
            continue
        if ch.isdigit() or (ch == "-" and i + 1 < n and src[i + 1].isdigit()):
            tok, i, col = _scan_number_or_frac(src, i, line, col)
            tokens.append(tok)
            continue
        if ch.isalpha() or ch == "_":
            m_id = re.match(r"[A-Za-z_][A-Za-z0-9_]*", src[i:])
            if m_id is None:
                raise SurfaceSyntaxError(f"invalid_identifier at {line}:{col}")
            word = m_id.group(0)
            if word in UNSAFE_META_KEYWORDS:
                raise UnsafeMetaDirectiveError(
                    f"unsafe_meta_keyword:{word} at {line}:{col}",
                )
            if word == "true":
                tokens.append(Token("BOOL", True, line, col))
            elif word == "false":
                tokens.append(Token("BOOL", False, line, col))
            elif word == "none":
                tokens.append(Token("NONE", None, line, col))
            else:
                tokens.append(Token("IDENT", word, line, col))
            i += len(word)
            col += len(word)
            continue
        raise SurfaceSyntaxError(f"unexpected_char:{ch!r} at {line}:{col}")
    tokens.append(Token("EOF", None, line, col))
    return tokens


def _check_safe_text_token(text: str, ctx: str) -> None:
    parts = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", text)
    for part in parts:
        if part in FORBIDDEN_LEAN_TOKENS:
            raise UnsafeMetaDirectiveError(f"forbidden_meta_token:{part} in {ctx}")


class _Parser:
    def __init__(self, tokens: list[Token]) -> None:
        self.tokens = tokens
        self.pos = 0

    def peek(self) -> Token:
        return self.tokens[self.pos]

    def advance(self) -> Token:
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def expect(self, kind: str, value: Any = None) -> Token:
        tok = self.peek()
        if tok.kind != kind or (value is not None and tok.value != value):
            raise SurfaceSyntaxError(
                f"expected {kind}"
                + (f"({value})" if value is not None else "")
                + f", got {tok.kind}({tok.value!r}) at {tok.line}:{tok.col}",
            )
        return self.advance()

    def expect_str(self, ctx: str) -> str:
        tok = self.expect("STR")
        if not is_nonempty_str(tok.value):
            raise SurfaceValidationError(
                f"empty_string:{ctx} at {tok.line}:{tok.col}",
            )
        return str(tok.value)

    def expect_key(self) -> str:
        tok = self.peek()
        if tok.kind in ("IDENT", "STR"):
            self.advance()
            val = str(tok.value)
            if not is_nonempty_str(val):
                raise SurfaceValidationError(f"empty_key at {tok.line}:{tok.col}")
            return val
        raise SurfaceSyntaxError(
            f"expected key at {tok.line}:{tok.col}, got {tok.kind}",
        )

    def parse_value(self) -> Any:
        tok = self.peek()
        if tok.kind in ("STR", "INT", "BOOL", "FRAC", "NONE"):
            self.advance()
            return tok.value
        if tok.kind == "[":
            return self.parse_value_list()
        raise SurfaceSyntaxError(
            f"expected value at {tok.line}:{tok.col}, got {tok.kind}({tok.value!r})",
        )

    def parse_value_list(self) -> tuple[Any, ...]:
        self.expect("[")
        items: list[Any] = []
        while self.peek().kind != "]":
            if items and self.peek().kind == ",":
                self.advance()
                if self.peek().kind == "]":
                    break
            items.append(self.parse_value())
            if self.peek().kind == ",":
                self.advance()
        self.expect("]")
        return tuple(items)

    def parse_str_list(self, ctx: str, allow_empty: bool = True) -> tuple[str, ...]:
        self.expect("[")
        items: list[str] = []
        while self.peek().kind != "]":
            items.append(self.expect_str(ctx))
            if self.peek().kind == ",":
                self.advance()
            elif self.peek().kind != "]":
                tok = self.peek()
                raise SurfaceSyntaxError(
                    f"expected ',' or ']' in {ctx} at {tok.line}:{tok.col}",
                )
        self.expect("]")
        if not allow_empty and not items:
            tok = self.peek()
            raise SurfaceValidationError(f"empty_list:{ctx} at {tok.line}:{tok.col}")
        return tuple(items)

    def parse_kv_map(self, ctx: str) -> dict[str, Any]:
        self.expect("{")
        out: dict[str, Any] = {}
        while self.peek().kind != "}":
            k_tok = self.peek()
            key = self.expect_key()
            if key in out:
                raise SurfaceDuplicateError(
                    f"duplicate_key:{ctx}.{key} at {k_tok.line}:{k_tok.col}",
                )
            self.expect("=")
            out[key] = self.parse_value()
        self.expect("}")
        return out

    def parse_rules_block(self) -> dict[str, tuple[str, Any]]:
        self.expect("{")
        rules: dict[str, tuple[str, Any]] = {}
        while self.peek().kind != "}":
            k_tok = self.peek()
            field = self.expect_key()
            if field in rules:
                raise SurfaceDuplicateError(
                    f"duplicate_rule:{field} at {k_tok.line}:{k_tok.col}",
                )
            op_tok = self.expect("IDENT")
            op = str(op_tok.value)
            if op not in ALLOWED_RULE_OPS:
                raise SurfaceSyntaxError(
                    f"unknown_domain_op:{op} at {op_tok.line}:{op_tok.col}",
                )
            val = self.parse_value()
            if op in ("gt", "ge") and not is_strict_int(val):
                raise SurfaceValidationError(
                    f"rule_{op}_requires_int:{field} at {op_tok.line}:{op_tok.col}",
                )
            if op == "in" and (not isinstance(val, tuple) or len(val) == 0):
                raise SurfaceValidationError(
                    f"rule_in_requires_nonempty_list:{field} at {op_tok.line}:{op_tok.col}",
                )
            rules[field] = (op, val)
        self.expect("}")
        return rules

    def parse_domain(self) -> ParsedDomainAst:
        dom_id = self.expect_str("domain_id")
        self.expect("IDENT", "init")
        init_pred = self.expect_str("init_pred_name")
        self.expect("{")
        seen: set[str] = set()
        witness: dict[str, Any] | None = None
        has_witness = False
        rules: dict[str, tuple[str, Any]] | None = None
        init_cover_ok: bool | None = None
        invariant_w_ok: bool | None = None
        init_cover_anchor = ""
        invariant_w_anchor = ""
        while self.peek().kind != "}":
            kw_tok = self.expect("IDENT")
            kw = str(kw_tok.value)
            if kw in seen:
                raise SurfaceDuplicateError(
                    f"duplicate_domain_clause:{kw} at {kw_tok.line}:{kw_tok.col}",
                )
            seen.add(kw)
            if kw == "witness":
                has_witness = True
                if self.peek().kind == "=":
                    self.advance()
                    self.expect("NONE")
                    witness = None
                else:
                    witness = self.parse_kv_map("domain.witness")
            elif kw == "rules":
                rules = self.parse_rules_block()
            elif kw in ("init_cover_ok", "invariant_w_ok"):
                self.expect("=")
                b_tok = self.expect("BOOL")
                if kw == "init_cover_ok":
                    init_cover_ok = bool(b_tok.value)
                else:
                    invariant_w_ok = bool(b_tok.value)
            elif kw in ("init_cover_anchor", "invariant_w_anchor"):
                self.expect("=")
                s_tok = self.expect("STR")
                anc_str = str(s_tok.value)
                _check_safe_text_token(anc_str, f"domain.{kw}")
                if kw == "init_cover_anchor":
                    init_cover_anchor = anc_str
                else:
                    invariant_w_anchor = anc_str
            else:
                raise SurfaceSyntaxError(
                    f"unknown_domain_clause:{kw} at {kw_tok.line}:{kw_tok.col}",
                )
        self.expect("}")
        if not has_witness:
            raise SurfaceValidationError("missing_required:domain.witness")
        if rules is None:
            raise SurfaceValidationError("missing_required:domain.rules")
        return ParsedDomainAst(
            dom_id,
            init_pred,
            witness,
            rules,
            init_cover_ok,
            invariant_w_ok,
            init_cover_anchor,
            invariant_w_anchor,
        )

    def parse_slots(self) -> tuple[ParsedSlotAst, ...]:
        self.expect("{")
        slots: list[ParsedSlotAst] = []
        seen_ids: set[str] = set()
        allowed_ov = {
            "target_ref": "str", "epoch": "str", "scope": "str",
            "unit": "str", "source": "str", "tag": "str",
            "taint_flags": "int_or_none",
            "eff_termination_proved": "bool_or_none",
        }
        while self.peek().kind != "}":
            s_tok = self.expect("IDENT", "slot")
            slot_id = self.expect_str("slot_id")
            if slot_id in seen_ids:
                raise SurfaceDuplicateError(
                    f"duplicate_slot_id:{slot_id} at {s_tok.line}:{s_tok.col}",
                )
            seen_ids.add(slot_id)
            self.expect("IDENT", "role")
            role = self.expect_str("slot.role")
            self.expect("IDENT", "ty")
            slot_ty = self.expect_str("slot.ty")
            overrides: dict[str, Any] = {}
            if self.peek().kind == "{":
                self.advance()
                while self.peek().kind != "}":
                    ov_tok = self.expect("IDENT")
                    ov_k = str(ov_tok.value)
                    if ov_k not in allowed_ov:
                        raise SurfaceSyntaxError(
                            f"unknown_slot_override:{ov_k} at {ov_tok.line}:{ov_tok.col}",
                        )
                    if ov_k in overrides:
                        raise SurfaceDuplicateError(
                            f"duplicate_slot_override:{slot_id}.{ov_k}",
                        )
                    self.expect("=")
                    val = self.parse_value()
                    expected_t = allowed_ov[ov_k]
                    if expected_t == "str":
                        if not is_nonempty_str(val):
                            raise SurfaceValidationError(
                                f"malformed_slot_override:{slot_id}.{ov_k}",
                            )
                        if ov_k == "tag" and val not in VALID_TAGS:
                            raise SurfaceValidationError(
                                f"invalid_slot_tag:{slot_id}:{val}",
                            )
                    elif expected_t == "int_or_none":
                        if val is not None and (not is_strict_int(val) or val < 0):
                            raise SurfaceValidationError(
                                f"invalid_taint_flags:{slot_id}:{val!r}",
                            )
                    elif expected_t == "bool_or_none":
                        if val is not None and not isinstance(val, bool):
                            raise SurfaceValidationError(
                                f"invalid_eff_termination:{slot_id}:{val!r}",
                            )
                    overrides[ov_k] = val
                self.expect("}")
            slots.append(ParsedSlotAst(slot_id, role, slot_ty, overrides))
        self.expect("}")
        if not slots:
            raise SurfaceValidationError("empty_slots_block")
        return tuple(slots)

    def parse_edges(self) -> tuple[tuple[str, str], ...]:
        self.expect("=")
        self.expect("[")
        edges: list[tuple[str, str]] = []
        while self.peek().kind != "]":
            src = self.expect_str("edge.src")
            self.expect("ARROW")
            dst = self.expect_str("edge.dst")
            edges.append((src, dst))
            if self.peek().kind == ",":
                self.advance()
            elif self.peek().kind != "]":
                tok = self.peek()
                raise SurfaceSyntaxError(
                    f"expected ',' or ']' in edges at {tok.line}:{tok.col}",
                )
        self.expect("]")
        return tuple(edges)

    def parse_lean(self) -> ParsedLeanAst:
        self.expect("{")
        fields_map: dict[str, Any] = {}
        while self.peek().kind != "}":
            k_tok = self.expect("IDENT")
            k = str(k_tok.value)
            if k in fields_map:
                raise SurfaceDuplicateError(
                    f"duplicate_lean_key:{k} at {k_tok.line}:{k_tok.col}",
                )
            if k == "kind":
                self.expect("=")
                kind_s = self.expect_str("lean.kind")
                _check_safe_text_token(kind_s, "lean.kind")
                fields_map[k] = kind_s
            elif k == "refs":
                self.expect("=")
                refs = self.parse_str_list("lean.refs", allow_empty=False)
                for ref in refs:
                    _check_safe_text_token(ref, "lean.refs")
                fields_map[k] = refs
            elif k in ("claim_fields", "carrier_req"):
                self.expect("=")
                fields_map[k] = self.parse_str_list(f"lean.{k}", allow_empty=True)
            elif k == "aliases":
                self.expect("=")
                raw_al = self.parse_kv_map("lean.aliases")
                aliases: dict[str, str] = {}
                for ak, av in raw_al.items():
                    if not is_nonempty_str(av):
                        raise SurfaceValidationError(f"invalid_alias_target:{ak}")
                    aliases[ak] = str(av)
                fields_map[k] = aliases
            elif k == "branch_index":
                self.expect("=")
                if self.peek().kind == "NONE":
                    self.advance()
                    fields_map[k] = None
                else:
                    b_tok = self.expect("INT")
                    b_val = int(b_tok.value)
                    if b_val < 1:
                        raise SurfaceValidationError(f"invalid_branch_index:{b_val}")
                    fields_map[k] = b_val
            else:
                raise SurfaceSyntaxError(
                    f"unknown_lean_clause:{k} at {k_tok.line}:{k_tok.col}",
                )
        self.expect("}")
        for req in ("kind", "refs", "claim_fields"):
            if req not in fields_map:
                raise SurfaceValidationError(f"missing_required:lean.{req}")
        return ParsedLeanAst(
            kind=fields_map["kind"],
            refs=fields_map["refs"],
            claim_fields=fields_map["claim_fields"],
            carrier_req=fields_map.get("carrier_req"),
            aliases=fields_map.get("aliases"),
            branch_index=fields_map.get("branch_index"),
        )

    def parse_obligs(self) -> ParsedObligsAst:
        self.expect("{")
        fields_map: dict[str, Any] = {}
        list_keys = ("binders", "proof_used", "carrier_req", "claim_fields")
        while self.peek().kind != "}":
            k_tok = self.expect("IDENT")
            k = str(k_tok.value)
            if k in fields_map:
                raise SurfaceDuplicateError(
                    f"duplicate_obligs_key:{k} at {k_tok.line}:{k_tok.col}",
                )
            self.expect("=")
            if k == "kind":
                kind_s = self.expect_str("obligs.kind")
                _check_safe_text_token(kind_s, "obligs.kind")
                fields_map[k] = kind_s
            elif k in list_keys:
                vals = self.parse_str_list(f"obligs.{k}", allow_empty=True)
                for v in vals:
                    _check_safe_text_token(v, f"obligs.{k}")
                fields_map[k] = vals
            elif k == "expr_kinds":
                if self.peek().kind == "NONE":
                    self.advance()
                    fields_map[k] = None
                else:
                    eks = self.parse_str_list("obligs.expr_kinds", allow_empty=True)
                    for ek in eks:
                        _check_safe_text_token(ek, "obligs.expr_kinds")
                    fields_map[k] = eks
            else:
                raise SurfaceSyntaxError(
                    f"unknown_obligs_clause:{k} at {k_tok.line}:{k_tok.col}",
                )
        self.expect("}")
        for req in ("kind", *list_keys):
            if req not in fields_map:
                raise SurfaceValidationError(f"missing_required:obligs.{req}")
        return ParsedObligsAst(
            kind=fields_map["kind"],
            binders=fields_map["binders"],
            proof_used=fields_map["proof_used"],
            carrier_req=fields_map["carrier_req"],
            claim_fields=fields_map["claim_fields"],
            expr_kinds=fields_map.get("expr_kinds"),
        )

    def parse_checker(self) -> ParsedCheckerAst:
        checker_id = self.expect_str("checker_id")
        self.expect("{")
        anchor: str | None = None
        has_anchor = False
        residual: tuple[str, ...] | None = None
        while self.peek().kind != "}":
            k_tok = self.expect("IDENT")
            k = str(k_tok.value)
            if k == "anchor":
                if has_anchor:
                    raise SurfaceDuplicateError("duplicate_checker_key:anchor")
                has_anchor = True
                self.expect("=")
                if self.peek().kind == "NONE":
                    self.advance()
                    anchor = None
                else:
                    anchor = self.expect_str("checker.anchor")
            elif k == "residual":
                if residual is not None:
                    raise SurfaceDuplicateError("duplicate_checker_key:residual")
                self.expect("=")
                residual = self.parse_str_list("checker.residual", allow_empty=True)
            else:
                raise SurfaceSyntaxError(
                    f"unknown_checker_clause:{k} at {k_tok.line}:{k_tok.col}",
                )
        self.expect("}")
        if not has_anchor:
            raise SurfaceValidationError("missing_required:checker.anchor")
        if residual is None:
            raise SurfaceValidationError("missing_required:checker.residual")
        return ParsedCheckerAst(checker_id, anchor, residual)

    def parse_use_block(self) -> ParsedUseAst:
        self.expect("IDENT", "use")
        use_id = self.expect_str("use_id")
        self.expect("{")
        scalar_types = {
            "target_ref": "str", "stage_epoch": "str", "scope": "str",
            "unit": "str", "source": "str", "target_claim": "str",
            "default_tag": "str", "actual_in_d": "str",
            "m4_risk_authorized": "bool_or_none",
        }
        scalars: dict[str, Any] = {}
        domain: ParsedDomainAst | None = None
        slots: tuple[ParsedSlotAst, ...] | None = None
        edges: tuple[tuple[str, str], ...] | None = None
        has_edges = False
        lean: ParsedLeanAst | None = None
        obligs: ParsedObligsAst | None = None
        checker: ParsedCheckerAst | None = None

        while self.peek().kind != "}":
            kw_tok = self.expect("IDENT")
            kw = str(kw_tok.value)
            if kw in scalar_types:
                if kw in scalars:
                    raise SurfaceDuplicateError(
                        f"duplicate_use_field:{use_id}.{kw}",
                    )
                self.expect("=")
                val = self.parse_value()
                if scalar_types[kw] == "str":
                    if not is_nonempty_str(val):
                        raise SurfaceValidationError(
                            f"invalid_str_field:{use_id}.{kw}",
                        )
                elif val is not None and not isinstance(val, bool):
                    raise SurfaceValidationError(
                        f"invalid_bool_field:{use_id}.{kw}",
                    )
                scalars[kw] = val
            elif kw == "domain":
                if domain is not None:
                    raise SurfaceDuplicateError(f"duplicate_block:{use_id}.domain")
                domain = self.parse_domain()
            elif kw == "slots":
                if slots is not None:
                    raise SurfaceDuplicateError(f"duplicate_block:{use_id}.slots")
                slots = self.parse_slots()
            elif kw == "edges":
                if has_edges:
                    raise SurfaceDuplicateError(f"duplicate_block:{use_id}.edges")
                has_edges = True
                edges = self.parse_edges()
            elif kw == "lean":
                if lean is not None:
                    raise SurfaceDuplicateError(f"duplicate_block:{use_id}.lean")
                if obligs is not None:
                    raise SurfaceDuplicateError(
                        f"conflicting_lean_and_obligs:{use_id}",
                    )
                lean = self.parse_lean()
            elif kw == "obligs":
                if obligs is not None:
                    raise SurfaceDuplicateError(f"duplicate_block:{use_id}.obligs")
                if lean is not None:
                    raise SurfaceDuplicateError(
                        f"conflicting_lean_and_obligs:{use_id}",
                    )
                obligs = self.parse_obligs()
            elif kw == "checker":
                if checker is not None:
                    raise SurfaceDuplicateError(f"duplicate_block:{use_id}.checker")
                checker = self.parse_checker()
            else:
                raise SurfaceSyntaxError(
                    f"unknown_use_clause:{kw} at {kw_tok.line}:{kw_tok.col}",
                )
        self.expect("}")

        for req in (
            "target_ref", "stage_epoch", "scope", "unit", "source", "target_claim",
        ):
            if req not in scalars:
                raise SurfaceValidationError(f"missing_required:{use_id}.{req}")
        if domain is None:
            raise SurfaceValidationError(f"missing_required:{use_id}.domain")
        if slots is None:
            raise SurfaceValidationError(f"missing_required:{use_id}.slots")
        if lean is None and obligs is None:
            raise SurfaceValidationError(f"missing_required:{use_id}.lean_or_obligs")
        if checker is None:
            raise SurfaceValidationError(f"missing_required:{use_id}.checker")
        return ParsedUseAst(
            use_id=use_id,
            scalars=scalars,
            domain=domain,
            slots=slots,
            edges=edges,
            lean=lean,
            obligs=obligs,
            checker=checker,
        )

    def parse_program(self) -> tuple[ParsedUseAst, ...]:
        if self.peek().kind != "IDENT" or self.peek().value != "wenv5":
            tok = self.peek()
            raise SurfaceValidationError(
                f"missing_wenv5_header at {tok.line}:{tok.col}",
            )
        self.advance()
        ver_tok = self.expect("INT")
        if ver_tok.value != SURFACE_VERSION:
            raise SurfaceValidationError(
                f"unsupported_wenv5_version:{ver_tok.value}",
            )
        uses: list[ParsedUseAst] = []
        seen_ids: set[str] = set()
        while self.peek().kind != "EOF":
            if self.peek().kind == "IDENT" and self.peek().value == "wenv5":
                raise SurfaceDuplicateError("duplicate_wenv5_header")
            u = self.parse_use_block()
            if u.use_id in seen_ids:
                raise SurfaceDuplicateError(f"duplicate_use_id:{u.use_id}")
            seen_ids.add(u.use_id)
            uses.append(u)
        if not uses:
            raise SurfaceValidationError("empty_wenv5_program")
        return tuple(uses)


def parse_wenv5(src: str) -> tuple[ParsedUseAst, ...]:
    tokens = tokenize_wenv5(src)
    return _Parser(tokens).parse_program()


def _validate_lean_ref_str(ref: str) -> None:
    parts = ref.split(":")
    if len(parts) != 3 or any(not is_nonempty_str(p) for p in parts):
        raise SurfaceValidationError(f"malformed_lean_ref:{ref}")
    _, _, sk_raw = parts
    sk, has_hash, br_s = sk_raw.partition("#")
    if sk not in ALLOWED_LEAN_DECL_KINDS:
        raise SurfaceValidationError(f"unsupported_lean_symbol_kind:{sk}")
    if has_hash and (not br_s.isdigit() or int(br_s) < 1):
        raise SurfaceValidationError(f"malformed_lean_branch:{ref}")


def compile_use_ast(ast_node: ParsedUseAst, repo_root: Path = REPO_ROOT) -> UseDecl:
    sc = ast_node.scalars
    default_tag = sc.get("default_tag", "验")
    if default_tag not in VALID_TAGS:
        raise SurfaceValidationError(f"invalid_default_tag:{default_tag}")

    open_slots = tuple(
        OpenSlot(
            slot_id=s.slot_id,
            role=s.role,
            slot_ty=s.slot_ty,
            override_target_ref=s.overrides.get("target_ref"),
            override_epoch=s.overrides.get("epoch"),
            override_scope=s.overrides.get("scope"),
            override_unit=s.overrides.get("unit"),
            override_source=s.overrides.get("source"),
            override_tag=s.overrides.get("tag"),
            taint_flags=s.overrides.get("taint_flags"),
            eff_termination_proved=s.overrides.get("eff_termination_proved"),
        )
        for s in ast_node.slots
    )
    slot_ids = {s.slot_id for s in open_slots}
    act_id = sc.get("actual_in_d") or next(
        (s.slot_id for s in open_slots if s.role == "actual_in_d"), "",
    )
    if not is_nonempty_str(act_id) or act_id not in slot_ids:
        raise SurfaceValidationError(
            f"invalid_actual_in_d:{ast_node.use_id}:{act_id!r}",
        )

    if ast_node.edges is None:
        dep_edges = tuple((act_id, s.slot_id) for s in open_slots if s.slot_id != act_id)
    else:
        for src_id, dst_id in ast_node.edges:
            if src_id not in slot_ids or dst_id not in slot_ids:
                raise SurfaceValidationError(
                    f"dangling_dep_edge:{ast_node.use_id}:{src_id}->{dst_id}",
                )
        dep_edges = ast_node.edges

    if ast_node.lean is not None:
        ln = ast_node.lean
        if ln.kind not in ALLOWED_OBLIGS_TOP:
            raise SurfaceValidationError(f"unsupported_obligs_kind:{ln.kind}")
        for ref in ln.refs:
            _validate_lean_ref_str(ref)
        obligs = extract_obligs_from_lean(
            repo_root=repo_root,
            lean_refs=ln.refs,
            kind=ln.kind,
            slot_roles=tuple(s.role for s in open_slots),
            carrier_req=ln.carrier_req,
            claim_fields=ln.claim_fields,
            role_aliases=ln.aliases,
            branch_index=ln.branch_index,
        )
        if obligs.expr_kinds is not None:
            raise SurfaceValidationError(
                f"lean_extraction_failed:{ast_node.use_id}:{obligs.expr_kinds}",
            )
    else:
        ob = ast_node.obligs
        if ob is None:
            raise SurfaceValidationError(f"missing_obligs:{ast_node.use_id}")
        if ob.kind in FORBIDDEN_AST_KINDS or ob.kind not in ALLOWED_OBLIGS_TOP:
            raise SurfaceValidationError(f"invalid_obligs_kind:{ob.kind}")
        if ob.expr_kinds is not None:
            for ek in ob.expr_kinds:
                if ek in FORBIDDEN_AST_KINDS or ek not in ALLOWED_EXPR_KINDS:
                    raise SurfaceValidationError(f"invalid_expr_kind:{ek}")
        obligs = Obligs(
            kind=ob.kind,
            binders=ob.binders,
            proof_used=frozenset(ob.proof_used),
            carrier_req=frozenset(ob.carrier_req),
            claim_fields=frozenset(ob.claim_fields),
            expr_kinds=ob.expr_kinds,
        )

    dom_ast = ast_node.domain
    init_cover_ok = (
        dom_ast.init_cover_ok
        if dom_ast.init_cover_ok is not None
        else bool(dom_ast.init_cover_anchor)
        and _verify_anchor_str(repo_root, dom_ast.init_cover_anchor)
    )
    invariant_w_ok = (
        dom_ast.invariant_w_ok
        if dom_ast.invariant_w_ok is not None
        else bool(dom_ast.invariant_w_anchor)
        and _verify_anchor_str(repo_root, dom_ast.invariant_w_anchor)
    )
    dom = AdmittedDomain(
        domain_id=dom_ast.domain_id,
        init_pred_name=dom_ast.init_pred_name,
        non_empty_witness=dom_ast.non_empty_witness,
        domain_rules=dom_ast.domain_rules,
        init_cover_ok=init_cover_ok,
        invariant_w_ok=invariant_w_ok,
        init_cover_anchor=dom_ast.init_cover_anchor,
        invariant_w_anchor=dom_ast.invariant_w_anchor,
    )
    chk = CheckerRecord(
        checker_id=ast_node.checker.checker_id,
        soundness_anchor=ast_node.checker.soundness_anchor,
        residual_assumptions=ast_node.checker.residual_assumptions,
    )
    decl = UseDecl(
        use_id=ast_node.use_id,
        target_ref=sc["target_ref"],
        stage_epoch=sc["stage_epoch"],
        scope=sc["scope"],
        unit=sc["unit"],
        source=sc["source"],
        target_claim=sc["target_claim"],
        admitted_domain=dom,
        open_slots=open_slots,
        dep_edges=dep_edges,
        obligs=obligs,
        checker=chk,
        actual_in_d_slot_id=act_id,
        default_tag=default_tag,
        m4_risk_authorized=sc.get("m4_risk_authorized"),
    )
    ok, errs, _ = parse_restricted_obligs(decl)
    if not ok:
        raise SurfaceValidationError(
            f"restricted_obligs_rejected:{ast_node.use_id}:{';'.join(errs)}",
        )
    return decl


def compile_wenv5(src: str, repo_root: Path = REPO_ROOT) -> dict[str, UseDecl]:
    parsed = parse_wenv5(src)
    return {ast_node.use_id: compile_use_ast(ast_node, repo_root) for ast_node in parsed}


def compile_wenv5_file(path: Path, repo_root: Path = REPO_ROOT) -> dict[str, UseDecl]:
    return compile_wenv5(path.read_text(encoding="utf-8"), repo_root)


def _check_dc_schema(obj: Any, expected: frozenset[str], name: str) -> None:
    actual = frozenset(f.name for f in fields(obj))
    if actual != expected:
        raise SurfaceValidationError(
            f"schema_mismatch:{name}:extra={sorted(actual - expected)}"
            f":missing={sorted(expected - actual)}",
        )


def _fmt_str(val: str) -> str:
    if not isinstance(val, str):
        raise SurfaceValidationError(f"expected_str_got:{type(val).__name__}")
    return json.dumps(val, ensure_ascii=False)


def _fmt_key(key: str) -> str:
    if not is_nonempty_str(key):
        raise SurfaceValidationError(f"invalid_key:{key!r}")
    if BARE_IDENT_RE.match(key) and key not in UNSAFE_META_KEYWORDS and key not in {
        "true", "false", "none",
    }:
        return key
    return _fmt_str(key)


def _fmt_val(val: Any) -> str:
    if val is None:
        return "none"
    if isinstance(val, bool):
        return "true" if val else "false"
    if is_strict_int(val):
        return str(val)
    if isinstance(val, Fraction):
        return f"{val.numerator}/{val.denominator}"
    if isinstance(val, str):
        return _fmt_str(val)
    if isinstance(val, (tuple, list)):
        inner = ", ".join(_fmt_val(x) for x in val)
        return f"[{inner}]"
    raise SurfaceValidationError(f"unhandled_value_type:{type(val).__name__}")


def _fmt_str_list(items: tuple[str, ...] | list[str]) -> str:
    return "[" + ", ".join(_fmt_str(x) for x in items) + "]"


def _decompile_domain(dom: AdmittedDomain) -> list[str]:
    _check_dc_schema(dom, DOMAIN_FIELDS, "AdmittedDomain")
    if not is_nonempty_str(dom.domain_id) or not is_nonempty_str(dom.init_pred_name):
        raise SurfaceValidationError("empty_domain_header_field")
    if not isinstance(dom.init_cover_ok, bool) or not isinstance(dom.invariant_w_ok, bool):
        raise SurfaceValidationError("non_bool_domain_flags")
    if not isinstance(dom.init_cover_anchor, str) or not isinstance(dom.invariant_w_anchor, str):
        raise SurfaceValidationError("non_str_domain_anchors")
    _check_safe_text_token(dom.init_cover_anchor, "domain.init_cover_anchor")
    _check_safe_text_token(dom.invariant_w_anchor, "domain.invariant_w_anchor")
    out = [
        f"  domain {_fmt_str(dom.domain_id)} init {_fmt_str(dom.init_pred_name)} {{",
        f"    init_cover_ok      = {_fmt_val(dom.init_cover_ok)}",
        f"    invariant_w_ok     = {_fmt_val(dom.invariant_w_ok)}",
        f"    init_cover_anchor  = {_fmt_str(dom.init_cover_anchor)}",
        f"    invariant_w_anchor = {_fmt_str(dom.invariant_w_anchor)}",
    ]
    if dom.non_empty_witness is None:
        out.append("    witness = none")
    else:
        if not isinstance(dom.non_empty_witness, dict):
            raise SurfaceValidationError("invalid_non_empty_witness_type")
        out.append("    witness {")
        for k in sorted(dom.non_empty_witness):
            out.append(f"      {_fmt_key(k)} = {_fmt_val(dom.non_empty_witness[k])}")
        out.append("    }")
    if not isinstance(dom.domain_rules, dict):
        raise SurfaceValidationError("invalid_domain_rules_type")
    out.append("    rules {")
    for k in sorted(dom.domain_rules):
        rule = dom.domain_rules[k]
        if not isinstance(rule, tuple) or len(rule) != 2:
            raise SurfaceValidationError(f"malformed_domain_rule:{k}")
        op, target = rule
        if op not in ALLOWED_RULE_OPS:
            raise SurfaceValidationError(f"unknown_domain_rule_op:{op}")
        if op in ("gt", "ge") and not is_strict_int(target):
            raise SurfaceValidationError(f"non_int_bound:{k}:{op}")
        if op == "in" and (not isinstance(target, (tuple, list)) or len(target) == 0):
            raise SurfaceValidationError(f"invalid_in_target:{k}")
        out.append(f"      {_fmt_key(k)} {op} {_fmt_val(target)}")
    out.append("    }")
    out.append("  }")
    return out


def _decompile_slots(slots: tuple[OpenSlot, ...]) -> list[str]:
    if not slots:
        raise SurfaceValidationError("empty_open_slots")
    out = ["  slots {"]
    ov_pairs = (
        ("target_ref", "override_target_ref", "str"),
        ("epoch", "override_epoch", "str"),
        ("scope", "override_scope", "str"),
        ("unit", "override_unit", "str"),
        ("source", "override_source", "str"),
        ("tag", "override_tag", "tag"),
        ("taint_flags", "taint_flags", "int"),
        ("eff_termination_proved", "eff_termination_proved", "bool"),
    )
    for slot in slots:
        _check_dc_schema(slot, SLOT_FIELDS, "OpenSlot")
        if (
            not is_nonempty_str(slot.slot_id)
            or not is_nonempty_str(slot.role)
            or not is_nonempty_str(slot.slot_ty)
        ):
            raise SurfaceValidationError(f"empty_slot_required_field:{slot.slot_id!r}")
        hdr = (
            f"    slot {_fmt_str(slot.slot_id)} role {_fmt_str(slot.role)} "
            f"ty {_fmt_str(slot.slot_ty)}"
        )
        ov_lines: list[str] = []
        for s_key, attr, kind in ov_pairs:
            val = getattr(slot, attr)
            if val is None:
                continue
            if kind == "str" and not is_nonempty_str(val):
                raise SurfaceValidationError(f"empty_override:{slot.slot_id}.{s_key}")
            if kind == "tag" and val not in VALID_TAGS:
                raise SurfaceValidationError(f"invalid_override_tag:{slot.slot_id}:{val!r}")
            if kind == "int" and (not is_strict_int(val) or val < 0):
                raise SurfaceValidationError(f"invalid_taint_flags:{slot.slot_id}:{val!r}")
            if kind == "bool" and not isinstance(val, bool):
                raise SurfaceValidationError(f"invalid_eff_term:{slot.slot_id}:{val!r}")
            ov_lines.append(f"      {s_key} = {_fmt_val(val)}")
        if ov_lines:
            out.append(f"{hdr} {{")
            out.extend(ov_lines)
            out.append("    }")
        else:
            out.append(hdr)
    out.append("  }")
    return out


def _decompile_obligs(ob: Obligs) -> list[str]:
    _check_dc_schema(ob, OBLIGS_FIELDS, "Obligs")
    if ob.kind in FORBIDDEN_AST_KINDS or ob.kind not in ALLOWED_OBLIGS_TOP:
        raise SurfaceValidationError(f"invalid_obligs_kind:{ob.kind}")
    if ob.expr_kinds is not None:
        for ek in ob.expr_kinds:
            if ek in FORBIDDEN_AST_KINDS or ek not in ALLOWED_EXPR_KINDS:
                raise SurfaceValidationError(f"invalid_expr_kind:{ek}")
    out = [
        "  obligs {",
        f"    kind         = {_fmt_str(ob.kind)}",
        f"    binders      = {_fmt_str_list(ob.binders)}",
        f"    proof_used   = {_fmt_str_list(sorted(ob.proof_used))}",
        f"    carrier_req  = {_fmt_str_list(sorted(ob.carrier_req))}",
        f"    claim_fields = {_fmt_str_list(sorted(ob.claim_fields))}",
    ]
    if ob.expr_kinds is None:
        out.append("    expr_kinds   = none")
    else:
        out.append(f"    expr_kinds   = {_fmt_str_list(ob.expr_kinds)}")
    out.append("  }")
    return out


def _decompile_use_body(decl: UseDecl) -> list[str]:
    _check_dc_schema(decl, USE_DECL_FIELDS, "UseDecl")
    _check_dc_schema(decl.checker, CHECKER_FIELDS, "CheckerRecord")
    for fname in (
        "use_id", "target_ref", "stage_epoch", "scope",
        "unit", "source", "target_claim",
    ):
        if not is_nonempty_str(getattr(decl, fname)):
            raise SurfaceValidationError(f"empty_use_field:{fname}")
    if not is_nonempty_str(decl.checker.checker_id):
        raise SurfaceValidationError("empty_checker_id")
    if decl.default_tag not in VALID_TAGS:
        raise SurfaceValidationError(f"invalid_default_tag:{decl.default_tag!r}")
    if decl.m4_risk_authorized is not None and not isinstance(decl.m4_risk_authorized, bool):
        raise SurfaceValidationError("invalid_m4_risk_authorized")
    slot_ids = {s.slot_id for s in decl.open_slots}
    if not is_nonempty_str(decl.actual_in_d_slot_id) or decl.actual_in_d_slot_id not in slot_ids:
        raise SurfaceValidationError(
            f"invalid_actual_in_d_slot_id:{decl.actual_in_d_slot_id!r}",
        )
    for src_id, dst_id in decl.dep_edges:
        if src_id not in slot_ids or dst_id not in slot_ids:
            raise SurfaceValidationError(f"dangling_edge:{src_id}->{dst_id}")

    lines = [
        f"use {_fmt_str(decl.use_id)} {{",
        f"  target_ref         = {_fmt_str(decl.target_ref)}",
        f"  stage_epoch        = {_fmt_str(decl.stage_epoch)}",
        f"  scope              = {_fmt_str(decl.scope)}",
        f"  unit               = {_fmt_str(decl.unit)}",
        f"  source             = {_fmt_str(decl.source)}",
        f"  target_claim       = {_fmt_str(decl.target_claim)}",
        f"  default_tag        = {_fmt_str(decl.default_tag)}",
        f"  actual_in_d        = {_fmt_str(decl.actual_in_d_slot_id)}",
        f"  m4_risk_authorized = {_fmt_val(decl.m4_risk_authorized)}",
    ]
    lines.extend(_decompile_domain(decl.admitted_domain))
    lines.extend(_decompile_slots(decl.open_slots))
    if not decl.dep_edges:
        lines.append("  edges = []")
    else:
        lines.append("  edges = [")
        for idx, (src_id, dst_id) in enumerate(decl.dep_edges):
            comma = "," if idx + 1 < len(decl.dep_edges) else ""
            lines.append(f"    {_fmt_str(src_id)} -> {_fmt_str(dst_id)}{comma}")
        lines.append("  ]")
    lines.extend(_decompile_obligs(decl.obligs))
    chk = decl.checker
    lines.append(f"  checker {_fmt_str(chk.checker_id)} {{")
    lines.append(f"    anchor   = {_fmt_val(chk.soundness_anchor)}")
    lines.append(f"    residual = {_fmt_str_list(chk.residual_assumptions)}")
    lines.append("  }")
    lines.append("}")
    return lines


def decompile_use_decl(decl: UseDecl) -> str:
    return "\n".join([f"wenv5 {SURFACE_VERSION}", "", *_decompile_use_body(decl), ""])


def decompile_wenv5(decls: tuple[UseDecl, ...] | list[UseDecl]) -> str:
    if not decls:
        raise SurfaceValidationError("empty_decompile_list")
    lines: list[str] = [f"wenv5 {SURFACE_VERSION}"]
    for decl in decls:
        lines.append("")
        lines.extend(_decompile_use_body(decl))
    lines.append("")
    return "\n".join(lines)


def _run_roundtrip_checks() -> tuple[int, int, list[str]]:
    from targets import (  # local import avoids unused cycle during library use
        build_phi_tb1,
        build_phi_tb2,
        build_phi_tb3,
        build_target_cases,
    )

    examples_path = EXP_DIR / "tb1_tb3_examples.wenv5"
    compiled = compile_wenv5_file(examples_path, REPO_ROOT)
    expected = {
        "use:T-B1": build_phi_tb1(REPO_ROOT),
        "use:T-B2": build_phi_tb2(REPO_ROOT),
        "use:T-B3": build_phi_tb3(REPO_ROOT),
    }
    passed = 0
    total = 0
    notes: list[str] = []

    for uid, exp_decl in expected.items():
        total += 1
        got_decl = compiled.get(uid)
        if got_decl != exp_decl:
            notes.append(f"FAIL compile_eq:{uid}")
            continue
        passed += 1

        total += 1
        dec_src = decompile_use_decl(got_decl)
        reparsed = compile_wenv5(dec_src, REPO_ROOT).get(uid)
        if reparsed != got_decl:
            notes.append(f"FAIL roundtrip_eq:{uid}")
            continue
        passed += 1

        total += 1
        re_dec = decompile_use_decl(reparsed)
        if re_dec != dec_src:
            notes.append(f"FAIL canonical_idempotence:{uid}")
            continue
        passed += 1

    total += 1
    bundle_src = decompile_wenv5([compiled["use:T-B1"], compiled["use:T-B2"], compiled["use:T-B3"]])
    bundle_reparsed = compile_wenv5(bundle_src, REPO_ROOT)
    if bundle_reparsed == expected:
        passed += 1
    else:
        notes.append("FAIL multi_use_bundle_roundtrip")

    # Live eval_use verification on T-B1-pos, T-B2-pos, T-B3-pos with round-tripped UseDecls
    cases = {c.case_id: c for c in build_target_cases()}
    for cid, uid in (
        ("T-B1-pos", "use:T-B1"),
        ("T-B2-pos", "use:T-B2"),
        ("T-B3-pos", "use:T-B3"),
    ):
        total += 1
        c = cases[cid]
        dec_src = decompile_use_decl(compiled[uid])
        rt_decl = compile_wenv5(dec_src, REPO_ROOT)[uid]
        verdict = eval_use(
            REPO_ROOT, c.ledger_spec, rt_decl, c.receipts, c.req,
            c.norms, c.brakes, c.seq_now, c.actual_state, c.eval_data_isolated,
        )
        if verdict.passed and verdict.fence_allowed and verdict.use_state == "Valid":
            passed += 1
        else:
            notes.append(f"FAIL live_eval_use:{cid}:{verdict.use_state}:{verdict.reasons}")

    # Live eval_use Inconsistent distinction on T-B3-neg-empty-image
    total += 1
    c_inc = cases["T-B3-neg-empty-image"]
    rt_tb3 = compile_wenv5(decompile_use_decl(compiled["use:T-B3"]), REPO_ROOT)["use:T-B3"]
    v_inc = eval_use(
        REPO_ROOT, c_inc.ledger_spec, rt_tb3, c_inc.receipts, c_inc.req,
        c_inc.norms, c_inc.brakes, c_inc.seq_now, c_inc.actual_state, c_inc.eval_data_isolated,
    )
    if (not v_inc.passed) and (not v_inc.fence_allowed) and v_inc.use_state == "Inconsistent":
        passed += 1
    else:
        notes.append(f"FAIL live_inconsistent:{v_inc.use_state}:{v_inc.reasons}")

    # Extended sparse/optional feature round-trip
    total += 1
    base_tb1 = expected["use:T-B1"]
    rich_slots = (
        replace(
            base_tb1.open_slots[0],
            override_target_ref="alt_ref",
            override_epoch="stage_2",
            override_scope="ALT-SCOPE",
            override_unit="alt_unit",
            override_source="Alt.lean",
            override_tag="愿",
            taint_flags=TAINT_S2 | TAINT_EFF,
            eff_termination_proved=True,
        ),
        *base_tb1.open_slots[1:],
    )
    rich_dom = AdmittedDomain(
        domain_id="D-RICH",
        init_pred_name="RichInit",
        non_empty_witness=None,
        domain_rules={
            "ratio": ("eq", Fraction(28000, 2477)),
            "mode": ("in", ("alpha", "beta")),
            "count": ("ge", 3),
        },
        init_cover_ok=False,
        invariant_w_ok=True,
        init_cover_anchor="formal/Dao/Core/Observation.lean:agreeRefutesClosedCert:theorem",
        invariant_w_anchor="",
    )
    rich_decl = replace(
        base_tb1,
        admitted_domain=rich_dom,
        open_slots=rich_slots,
        dep_edges=(),
        obligs=replace(base_tb1.obligs, expr_kinds=("App", "Arrow")),
        checker=CheckerRecord("chk_rich", None, ()),
        default_tag="闻",
        m4_risk_authorized=True,
    )
    rich_rt = compile_wenv5(decompile_use_decl(rich_decl), REPO_ROOT)[rich_decl.use_id]
    if rich_rt == rich_decl:
        passed += 1
    else:
        notes.append("FAIL rich_optional_roundtrip")

    # Default fail-closed domain flags when anchors/flags are omitted
    total += 1
    base_src = examples_path.read_text(encoding="utf-8")
    tb1_only = base_src.split('\nuse "use:T-B2"', 1)[0] + "\n"
    tb1_no_anc = tb1_only.replace(
        '    init_cover_anchor  = '
        '"formal/Dao/Core/Observation.lean:agreeRefutesClosedCert:theorem"\n',
        "",
    ).replace(
        '    invariant_w_anchor = '
        '"formal/Dao/Core/Observation.lean:wideningPreservesClosed:theorem"\n',
        "",
    )
    no_anc_decl = compile_wenv5(tb1_no_anc, REPO_ROOT)["use:T-B1"]
    c1 = cases["T-B1-pos"]
    v_no_anc = eval_use(
        REPO_ROOT, c1.ledger_spec, no_anc_decl, c1.receipts, c1.req,
        c1.norms, c1.brakes, c1.seq_now, c1.actual_state, c1.eval_data_isolated,
    )
    if (
        not no_anc_decl.admitted_domain.init_cover_ok
        and not no_anc_decl.admitted_domain.invariant_w_ok
        and not v_no_anc.passed
        and not v_no_anc.pre_gates["universalInitCover"]
        and v_no_anc.use_state == "Incomplete"
    ):
        passed += 1
    else:
        notes.append("FAIL default_domain_fail_closed")

    return (passed, total, notes)


def _run_negative_tests() -> tuple[int, int, list[str]]:
    base_src = (EXP_DIR / "tb1_tb3_examples.wenv5").read_text(encoding="utf-8")
    tb1_only = base_src.split('\nuse "use:T-B2"', 1)[0] + "\n"

    bad_compile_cases: tuple[tuple[str, str, type[Exception]], ...] = (
        (
            "unknown_use_clause",
            tb1_only.replace(
                '  default_tag  = "验"',
                '  default_tag  = "验"\n  bogus_clause = "x"',
            ),
            SurfaceSyntaxError,
        ),
        (
            "unknown_domain_clause",
            tb1_only.replace(
                "    witness {",
                '    extra_dom = "bad"\n    witness {',
            ),
            SurfaceSyntaxError,
        ),
        (
            "unknown_slot_override",
            tb1_only.replace(
                'slot "tb1_agree" role "hAgree" ty "Agree u1 u2"',
                'slot "tb1_agree" role "hAgree" ty "Agree u1 u2" { foo = "bar" }',
            ),
            SurfaceSyntaxError,
        ),
        (
            "duplicate_use_field",
            tb1_only.replace(
                '  scope        = "C2-HORIZON"',
                '  scope        = "C2-HORIZON"\n  scope        = "DUP"',
            ),
            SurfaceDuplicateError,
        ),
        (
            "duplicate_slot_id",
            tb1_only.replace(
                'slot "tb1_yes" role "hYes" ty "PropU u1"',
                'slot "tb1_agree" role "hYes" ty "PropU u1"',
            ),
            SurfaceDuplicateError,
        ),
        (
            "duplicate_binding_id",
            tb1_only.replace(
                'slot "tb1_yes" role "hYes" ty "PropU u1"',
                'slot "tb1_yes" role "hAgree" ty "Agree u1 u2"',
            ),
            SurfaceValidationError,
        ),
        (
            "malformed_slot_missing_role",
            tb1_only.replace(
                'slot "tb1_yes" role "hYes" ty "PropU u1"',
                'slot "tb1_yes" ty "PropU u1"',
            ),
            SurfaceSyntaxError,
        ),
        (
            "malformed_slot_bad_tag",
            tb1_only.replace(
                'slot "tb1_yes" role "hYes" ty "PropU u1"',
                'slot "tb1_yes" role "hYes" ty "PropU u1" { tag = "BAD" }',
            ),
            SurfaceValidationError,
        ),
        (
            "malformed_slot_negative_taint",
            tb1_only.replace(
                'slot "tb1_yes" role "hYes" ty "PropU u1"',
                'slot "tb1_yes" role "hYes" ty "PropU u1" { taint_flags = -1 }',
            ),
            SurfaceValidationError,
        ),
        (
            "missing_wenv5_header",
            tb1_only.replace("wenv5 1\n", ""),
            SurfaceValidationError,
        ),
        (
            "missing_required_target_claim",
            tb1_only.replace('  target_claim = "agree_refutes_closed_cert_conj"\n', ""),
            SurfaceValidationError,
        ),
        (
            "missing_required_checker",
            tb1_only.split("  checker ", 1)[0] + "}\n",
            SurfaceValidationError,
        ),
        (
            "dangling_edge_slot",
            tb1_only.replace(
                "  lean {",
                '  edges = ["tb1_agree" -> "nonexistent_slot"]\n  lean {',
            ),
            SurfaceValidationError,
        ),
        (
            "unsafe_hash_directive",
            "wenv5 1\n#eval 1 + 1\n",
            UnsafeMetaDirectiveError,
        ),
        (
            "unsafe_attribute_directive",
            "wenv5 1\n@[unsafe]\n",
            UnsafeMetaDirectiveError,
        ),
        (
            "unsafe_sorry_keyword",
            tb1_only.replace("  lean {", "  sorry\n  lean {"),
            UnsafeMetaDirectiveError,
        ),
        (
            "unsafe_higher_order_kind",
            tb1_only.replace('kind = "ForallTelescope"', 'kind = "HigherOrderCallback"'),
            UnsafeMetaDirectiveError,
        ),
        (
            "forbidden_float_literal",
            tb1_only.replace("agree_u1_u2 = true", "agree_u1_u2 = 1.5"),
            SurfaceSyntaxError,
        ),
        (
            "missing_lean_symbol_fail_closed",
            tb1_only.replace(
                "agreeRefutesClosedCert:theorem",
                "missingNonexistentSymbol:theorem",
            ),
            SurfaceValidationError,
        ),
        (
            "conflicting_lean_and_obligs",
            tb1_only.replace(
                "  checker ",
                '  obligs { kind = "ForallTelescope" binders = [] '
                'proof_used = [] carrier_req = [] claim_fields = [] }\n  checker ',
            ),
            SurfaceDuplicateError,
        ),
        (
            "unknown_lean_clause",
            tb1_only.replace(
                'kind = "ForallTelescope"',
                'kind = "ForallTelescope"\n    bogus_lean = "x"',
            ),
            SurfaceSyntaxError,
        ),
        (
            "unknown_checker_clause",
            tb1_only.replace(
                'anchor   = "Dao.Core.Observation.agreeRefutesClosedCert"',
                'anchor   = "Dao.Core.Observation.agreeRefutesClosedCert"\n'
                '    bogus_chk = "x"',
            ),
            SurfaceSyntaxError,
        ),
        (
            "lean_branch1_unused_hYes",
            tb1_only.replace(
                '    kind = "ForallTelescope"',
                '    kind = "ForallTelescope"\n    branch_index = 1',
            ),
            SurfaceValidationError,
        ),
        (
            "lean_ref_hash_branch1_unused_hYes",
            tb1_only.replace(
                "agreeRefutesClosedCert:theorem",
                "agreeRefutesClosedCert:theorem#1",
            ),
            SurfaceValidationError,
        ),
        (
            "malformed_lean_branch_zero",
            tb1_only.replace(
                "agreeRefutesClosedCert:theorem",
                "agreeRefutesClosedCert:theorem#0",
            ),
            SurfaceValidationError,
        ),
        (
            "unsafe_sorryAx_keyword",
            tb1_only.replace("  lean {", "  sorryAx\n  lean {"),
            UnsafeMetaDirectiveError,
        ),
    )

    passed = 0
    total = 0
    notes: list[str] = []
    for name, bad_src, expected_exc in bad_compile_cases:
        total += 1
        try:
            compile_wenv5(bad_src, REPO_ROOT)
        except expected_exc:
            passed += 1
        except Exception as exc:
            notes.append(
                f"FAIL neg:{name}:expected {expected_exc.__name__}, "
                f"got {type(exc).__name__}:{exc}",
            )
        else:
            notes.append(f"FAIL neg:{name}:accepted_invalid_input")

    # Decompile fail-closed checks
    valid_tb1 = compile_wenv5(tb1_only, REPO_ROOT)["use:T-B1"]
    bad_decompile_cases: tuple[tuple[str, UseDecl], ...] = (
        (
            "decompile_float_in_witness",
            replace(
                valid_tb1,
                admitted_domain=replace(
                    valid_tb1.admitted_domain,
                    non_empty_witness={"bad": float("1.5")},  # dynamic check without float literal
                ),
            ),
        ),
        (
            "decompile_invalid_tag",
            replace(valid_tb1, default_tag="BAD"),
        ),
        (
            "decompile_forbidden_obligs_kind",
            replace(
                valid_tb1,
                obligs=replace(valid_tb1.obligs, kind="RecursiveUnexpanded"),
            ),
        ),
        (
            "decompile_empty_target_ref",
            replace(valid_tb1, target_ref=""),
        ),
        (
            "decompile_unsafe_domain_anchor",
            replace(
                valid_tb1,
                admitted_domain=replace(
                    valid_tb1.admitted_domain,
                    init_cover_anchor="bad:sorry:theorem",
                ),
            ),
        ),
    )
    for name, bad_decl in bad_decompile_cases:
        total += 1
        try:
            decompile_use_decl(bad_decl)
        except SurfaceSyntaxError:
            passed += 1
        except Exception as exc:
            notes.append(f"FAIL neg:{name}:got {type(exc).__name__}:{exc}")
        else:
            notes.append(f"FAIL neg:{name}:decompile_accepted_invalid")

    # Runtime v4 fail-closed checks on compiled .wenv5 declarations
    from targets import build_target_cases  # local import avoids unused cycle
    c1 = next(c for c in build_target_cases() if c.case_id == "T-B1-pos")

    total += 1
    recs_no_act = tuple(r for r in c1.receipts if r.slot_ref != "tb1_actual_in_d")
    v_no_act = eval_use(
        REPO_ROOT, c1.ledger_spec, valid_tb1, recs_no_act, c1.req,
        c1.norms, c1.brakes, c1.seq_now, c1.actual_state, c1.eval_data_isolated,
    )
    if (
        not v_no_act.passed
        and not v_no_act.fence_allowed
        and "missing_slot_receipt:tb1_actual_in_d" in v_no_act.reasons
    ):
        passed += 1
    else:
        notes.append("FAIL neg:no_slot_broadcast_actual_in_d")

    total += 1
    tb1_eff_src = tb1_only.replace(
        'slot "tb1_agree" role "hAgree" ty "Agree u1 u2"',
        'slot "tb1_agree" role "hAgree" ty "Agree u1 u2" { taint_flags = 8 }',
    )
    tb1_eff = compile_wenv5(tb1_eff_src, REPO_ROOT)["use:T-B1"]
    v_eff = eval_use(
        REPO_ROOT, c1.ledger_spec, tb1_eff, c1.receipts, c1.req,
        c1.norms, c1.brakes, c1.seq_now, c1.actual_state, c1.eval_data_isolated,
    )
    if (
        not v_eff.passed
        and not v_eff.fence_allowed
        and "wall_taint_undischarged_eff" in v_eff.reasons
    ):
        passed += 1
    else:
        notes.append("FAIL neg:undischarged_eff_taint_none")

    return (passed, total, notes)


def main() -> int:
    rt_pass, rt_total, rt_notes = _run_roundtrip_checks()
    neg_pass, neg_total, neg_notes = _run_negative_tests()
    hyg = audit_ast_hygiene((Path(__file__).resolve(),))[0]
    loc = count_python_m_loc(Path(__file__).resolve())
    hyg_ok = (
        hyg.bare_asserts == 0
        and hyg.float_literals == 0
        and not hyg.forbidden_imports
        and not hyg.long_lines
    )

    print("=== V5 Native Surface (.wenv5) Round-Trip & Fail-Closed Suite ===")
    print(f"Round-trip & live eval_use checks: {rt_pass}/{rt_total}")
    print(f"Negative fail-closed checks:       {neg_pass}/{neg_total}")
    print(
        f"AST hygiene (surface_wen.py):      "
        f"asserts={hyg.bare_asserts}, floats={hyg.float_literals}, "
        f"bad_imports={len(hyg.forbidden_imports)}, long_lines={len(hyg.long_lines)}, "
        f"m_loc={loc.m_loc}",
    )
    for note in (*rt_notes, *neg_notes):
        print(f"  {note}")
    all_ok = (rt_pass == rt_total) and (neg_pass == neg_total) and hyg_ok
    print(f"VERDICT: {'PASS' if all_ok else 'FAIL'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
