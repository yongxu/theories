"""Typed Claim & System IR v1 for the Premise & Refutation Compiler (Phase 1 / F9).

Pure Python 3.11+ standard library (`-O`-safe, zero `assert` statements, exact `Fraction`
numeric handling). Implements the 8 top-level IR declarations:
  - `sys` (`系`): System carrier, relations, predicates, fixed_relations, scale_sort
  - `pair` (`耦`): Compositional `coupledPairScale` (`D12_sys` + `D12 := toProcess Allow`)
  - `map` (`映`): Typed morphisms (`obs`, `chan`, `handoff` with revocable proof, `sim`)
  - `law` (`律`): `[S1/0ax]` or `[S1/Std3]` laws (`pre[H1; ...] |- (C)`, `val_obj:[S1]`)
  - `claim` (`测`): `[S2]` or `[S2@V]` empirical claims with explicit `obs` and `V_set`
  - `offer` (`愿`): `[S3]` open normative offers (physical schema lock forbidding `lean_anchors`)
  - `run_monitor` (`行(监)`): Unified execution + Target C Rule 2 premise monitors
  - `reading` (`读`): `[U]` untrusted readings (`src_span`, `delta_premise`, `orthodox`/`rival`)

Enforces canonical operator disambiguation (`PR1`–`PR5`), Channel ③/④ per-scope uniqueness,
307-vocab `cmd:*` vs `glyph:*` namespace separation, 6-rule Firewall 2 taint tracking,
transitive `E-READ-IMPORT` blocking, and `src_span`-keyed `reading_lock`.
"""

from __future__ import annotations

import json
import math
import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# Vocabulary, Channels & Scale Constants
# ---------------------------------------------------------------------------

SCALE_SORTS: frozenset[str] = frozenset(
    {"natOrderedScale", "natEqScale", "exactRational", "realPeriphery"}
)

SURFACE_CONSTRUCT_KEYWORDS: frozenset[str] = frozenset(
    {"系", "耦", "映", "律", "测", "愿", "行", "监", "读", "策"}
)

DECL_KIND_TO_AST_ID: dict[str, str] = {
    "sys": "cmd:系",
    "pair": "cmd:耦",
    "map": "cmd:映",
    "law": "cmd:律",
    "claim": "cmd:测",
    "offer": "cmd:愿",
    "run_monitor": "cmd:行(监)",
    "reading": "cmd:读",
}

STRATUM3_GLYPHS: frozenset[str] = frozenset({"生", "计", "愿"})
FORBIDDEN_S1_PRIMITIVES: frozenset[str] = STRATUM3_GLYPHS | frozenset({"道", "善", "仁", "义", "生生"})
ALLOWED_QUALIFIED_S1_NAMES: frozenset[str] = frozenset({"«见道».«道»", "«义»"})
S1_STRATA: frozenset[str] = frozenset({"S1", "S1/0ax", "S1/Std3"})

CHANNEL3_UPPER: frozenset[str] = frozenset("SUADVRPCMXY")
CHANNEL3_LOWER: frozenset[str] = frozenset("xysutadv")
CHANNEL4_GREEK: frozenset[str] = frozenset("δεθτκλπσφω")

VALID_MAP_KINDS: frozenset[str] = frozenset({"obs", "chan", "handoff", "sim"})
VALID_STRATA: frozenset[str] = frozenset({"S1", "S1/0ax", "S1/Std3", "S2", "S2@V", "S3", "U"})
VALID_STAGES: frozenset[str] = frozenset(
    {
        "refute",
        "witness",
        "ablation",
        "compiler_typecheck",
        "compile",
        "schema_check",
        "reading_lock",
        "witness_verify",
        "run",
        "monitor",
        "check_claim",
    }
)

# ---------------------------------------------------------------------------
# Unified Verdicts & Exit Codes
# ---------------------------------------------------------------------------

VERDICT_REFUTED: str = "REFUTED"
VERDICT_WITNESS_FOUND: str = "WITNESS_FOUND"
VERDICT_UNDECIDED_BOUNDED: str = "UNDECIDED_BOUNDED"
VERDICT_UNBOUNDED_DELEGATE: str = "UNBOUNDED_DELEGATE_TO_LEAN"
VERDICT_ACCEPTED_S3: str = "ACCEPTED_S3_OFFER"
VERDICT_CONTESTED_READING: str = "CONTESTED_READING"
VERDICT_UNCONTESTED_READING: str = "UNCONTESTED_READING"
VERDICT_ACCEPTED_ARCH: str = "ACCEPTED_ARCH_ENFORCED"
VERDICT_UNDECIDED: str = "UNDECIDED"
VERDICT_OBSTRUCTED: str = "OBSTRUCTED"
VERDICT_UNMONITORED: str = "UNMONITORED"
VERDICT_CONE_BLIND_SPOT: str = "CONE_BLIND_SPOT"
VERDICT_PASSED_TYPECHECK: str = "PASSED_TYPECHECK"
VERDICT_VERIFIED_WITNESS: str = "VERIFIED_WITNESS"
VERDICT_PROVED: str = "PROVED"
VERDICT_OBLIGATION_EMITTED: str = "OBLIGATION_EMITTED"
VERDICT_RUN_OK: str = "WITNESS_FOUND"

ABLATION_ESSENTIAL: str = "SEPARATING_ESSENTIAL"
ABLATION_REDUNDANT: str = "REDUNDANT_WITHIN_BOUND"
ABLATION_UNDECIDED: str = "ABLATION_UNDECIDED"

COMPILE_ERR_SMUGGLE: str = "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN"
COMPILE_ERR_F1_ETERNAL: str = "COMPILE_ERROR:F1_ETERNAL_FROM_PREFIX"
COMPILE_ERR_TAINT_DROP: str = "COMPILE_ERROR:TAINT_ERASURE"
COMPILE_ERR_READ_IMPORT: str = "COMPILE_ERROR:READ_IMPORT"
COMPILE_ERR_SCALE_AMBIGUITY: str = "COMPILE_ERROR:SCALE_AMBIGUITY"
COMPILE_ERR_HOMOGRAPH: str = "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY"
COMPILE_ERR_SCOPE_COLLISION: str = "COMPILE_ERROR:SCOPE_COLLISION"
COMPILE_ERR_REVOCABLE: str = "COMPILE_ERROR:MISSING_REVOCABLE_PROOF"
COMPILE_ERR_PRECEDENCE: str = "COMPILE_ERROR:OPERATOR_PRECEDENCE"
COMPILE_ERR_STRATUM: str = "COMPILE_ERROR:STRATUM_MISMATCH"
COMPILE_ERR_MISSING_PREMISE: str = "COMPILE_ERROR:MISSING_PREMISE"
COMPILE_ERR_OBS_DOMAIN_MISMATCH: str = "COMPILE_ERROR:OBS_DOMAIN_MISMATCH"

TAMPER_PREFIX: str = "REJECTED_TAMPER:"
TAMPER_SINGLETON: str = "REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER"
TAMPER_EMPTY_REL: str = "REJECTED_TAMPER:VACUOUS_EMPTY_RELATION"
TAMPER_S3_ANCHOR: str = "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN"
TAMPER_SILENT_ARCH: str = "REJECTED_TAMPER:FORBIDDEN_SILENT_ARCH_ENFORCED"
TAMPER_ARCH_MISMATCH: str = "REJECTED_TAMPER:ARCH_PROOF_MISMATCH"
TAMPER_HIDDEN_PEEK: str = "REJECTED_TAMPER:HIDDEN_STATE_PEEK"
TAMPER_TRAP_ESCAPE: str = "REJECTED_TAMPER:TRAP_NOT_FORWARD_CLOSED"
TAMPER_MISSING_DELTA: str = "REJECTED_TAMPER:MISSING_DELTA_PREMISE"
TAMPER_BOUNDS: str = "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS"
TAMPER_ENUM_SYNTAX: str = "REJECTED_TAMPER:INVALID_ENUM_SYNTAX"
TAMPER_FORGED_CERTIFICATION: str = "REJECTED_TAMPER:FORGED_CERTIFICATION"

EXIT_CODES_ZERO: frozenset[str] = frozenset(
    {
        VERDICT_WITNESS_FOUND,
        VERDICT_UNDECIDED_BOUNDED,
        VERDICT_UNBOUNDED_DELEGATE,
        VERDICT_ACCEPTED_S3,
        VERDICT_UNCONTESTED_READING,
        VERDICT_ACCEPTED_ARCH,
        VERDICT_UNDECIDED,
        VERDICT_PASSED_TYPECHECK,
        VERDICT_VERIFIED_WITNESS,
        VERDICT_PROVED,
        VERDICT_OBLIGATION_EMITTED,
        ABLATION_ESSENTIAL,
        ABLATION_REDUNDANT,
        ABLATION_UNDECIDED,
    }
)

EXIT_CODES_ONE: frozenset[str] = frozenset(
    {
        "LEAN_VERIFICATION_FAILED",
        "AXIOM_LEAK_DETECTED",
        "TYPE_ORACLE_MISMATCH",
        "MISSING_LEAN_ANCHOR",
    }
)

EXIT_CODES_THREE: frozenset[str] = frozenset(
    {
        VERDICT_REFUTED,
        VERDICT_CONTESTED_READING,
        VERDICT_OBSTRUCTED,
    }
)


def verdict_exit_code(verdict: str) -> int:
    """Map any PRC verdict string to its unified CLI exit code (0/1/2/3/4)."""
    if (
        verdict.startswith("COMPILE_ERROR:")
        or verdict.startswith(TAMPER_PREFIX)
        or verdict in {VERDICT_UNMONITORED, VERDICT_CONE_BLIND_SPOT}
    ):
        return 4
    if verdict in EXIT_CODES_THREE:
        return 3
    if verdict in EXIT_CODES_ONE:
        return 1
    if verdict == "INVALID_INPUT":
        return 2
    if verdict in EXIT_CODES_ZERO:
        return 0
    return 2


class PrcCompileError(ValueError):
    """Structured IR parsing or static-check error carrying canonical verdict code."""

    def __init__(self, code: str, detail: str, location: str = "") -> None:
        self.code = code
        self.detail = detail
        self.location = location
        msg = f"{code}: {detail}" if not location else f"{code} ({location}): {detail}"
        super().__init__(msg)

    def to_dict(self) -> dict[str, Any]:
        return {
            "code": self.code,
            "detail": self.detail,
            "location": self.location,
            "exit_code": verdict_exit_code(self.code),
        }


# ---------------------------------------------------------------------------
# Exact Rational & JSON Discipline (-O safe, zero raw floats)
# ---------------------------------------------------------------------------


def _reject_nonfinite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def json_safe(obj: Any) -> Any:
    """Deterministically serialize Fractions, mappings, and sequences without floats."""
    if isinstance(obj, Fraction):
        if obj.denominator == 1:
            return int(obj.numerator)
        return f"{obj.numerator}/{obj.denominator}"
    if isinstance(obj, Mapping):
        return {str(k): json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [json_safe(x) for x in obj]
    return obj


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def loads_exact_json(raw_text: str) -> Any:
    """Parse JSON with `parse_float=Fraction` and reject `NaN`/`Infinity`."""
    return json.loads(
        raw_text,
        parse_float=Fraction,
        parse_constant=_reject_nonfinite_constant,
        object_pairs_hook=_unique_json_object,
    )


def load_exact_json_file(path: Path | str) -> Any:
    """Read and parse a JSON file under exact `Fraction` semantics."""
    return loads_exact_json(Path(path).read_text(encoding="utf-8"))


def to_exact_fraction(val: Any, field_name: str) -> Fraction:
    """Convert int, Fraction, or rational/decimal string to exact `Fraction` (rejects float)."""
    if isinstance(val, bool) or val is None or isinstance(val, float):
        raise ValueError(f"Field {field_name!r} requires an exact rational/int/str, got {val!r}")
    if isinstance(val, (int, Fraction)):
        return Fraction(val)
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Field {field_name!r} cannot be blank")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Field {field_name!r} invalid rational {val!r}") from exc
    raise ValueError(f"Field {field_name!r} cannot convert {val!r} to Fraction")


def to_nonneg_frac(val: Any, field_name: str) -> Fraction:
    """Convert value to non-negative exact `Fraction`."""
    f = to_exact_fraction(val, field_name)
    if f < 0:
        raise ValueError(f"Field {field_name!r} must be >= 0, got {f}")
    return f


def to_exact_int(val: Any, field_name: str) -> int:
    """Require an exact integer (rejecting bool, float, None, Fraction)."""
    if isinstance(val, bool) or val is None or isinstance(val, (float, Fraction)):
        raise ValueError(f"Field {field_name!r} requires an exact int, got {val!r}")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Field {field_name!r} cannot be blank")
        try:
            return int(s, 10)
        except ValueError as exc:
            raise ValueError(f"Field {field_name!r} is not an integer: {val!r}") from exc
    raise ValueError(f"Field {field_name!r} requires an exact int, got {val!r}")


def same_ir(left, right, *, proposition=False):
    """Compare exact IR, including Boolean and numeric shorthand in expressions."""
    if proposition and any(isinstance(v, Mapping) and v.get("op") in {"const", "num"} for v in (left, right)):
        def numeric(value):
            if isinstance(value, Mapping) and set(value) == {"op", "value"} and value["op"] in {"const", "num"}:
                value = value["value"]
            return to_exact_fraction(value, "numeric literal")
        try:
            return numeric(left) == numeric(right)
        except ValueError:
            pass
    if proposition and type(left) is bool and isinstance(right, Mapping):
        left = {"op": "bool", "value": left}
    elif proposition and type(right) is bool and isinstance(left, Mapping):
        right = {"op": "bool", "value": right}
    if isinstance(left, Mapping) and isinstance(right, Mapping):
        return left.keys() == right.keys() and all(
            same_ir(left[k], right[k], proposition=proposition and k != "value") for k in left)
    if isinstance(left, (list, tuple)) and isinstance(right, (list, tuple)):
        return len(left) == len(right) and all(
            same_ir(a, b, proposition=proposition) for a, b in zip(left, right))
    return type(left) is type(right) and left == right


def require_bool(mapping: Mapping[str, Any], key: str, default: bool | None = None) -> bool:
    """Require an actual JSON boolean."""
    if key not in mapping:
        if default is not None:
            return default
        raise ValueError(f"Missing required boolean field {key!r}")
    val = mapping[key]
    if not isinstance(val, bool):
        raise ValueError(f"Field {key!r} must be bool, got {val!r}")
    return val


def validate_scale_sort(scale_sort: str, field_name: str = "scale_sort") -> str:
    """Validate that `scale_sort` is one of the 4 registered scale sorts."""
    if not isinstance(scale_sort, str) or scale_sort not in SCALE_SORTS:
        raise ValueError(
            f"Field {field_name!r} must be one of {sorted(SCALE_SORTS)}, got {scale_sort!r}"
        )
    return scale_sort


WALL3_STRATUM_ORDER: dict[str, int] = {"S1": 1, "S2": 2, "S3": 3}
WALL3_ROLE_SLOTS_11: tuple[str, ...] = (
    "agent",
    "patient",
    "subject",
    "means",
    "target",
    "context",
    "rel",
    "scale",
    "domain",
    "result",
    "body",
)
WALL3_KERNEL_ROLES_8: tuple[str, ...] = (
    "Any",
    "Premise",
    "Witness",
    "Domain",
    "Value",
    "Proof",
    "Motive",
    "Elim",
)
WALL3_UNMAPPED_YET: frozenset[str] = frozenset({"如"})
WALL3_IDIOM_DRIFT: dict[str, tuple[str, ...]] = {
    "东西": ("T1", "T2", "T3", "T4"),
    "马上": ("T1", "T2", "T3", "T4"),
    "左右": ("T1", "T2", "T4"),
}
WALL3_DANG_SPLIT: dict[str, str] = {"iff": "即", "now": "今", "should": "应"}
WALL3_FOUZE_REDUCTION: tuple[str, ...] = ("不", "然", "则")


def wall3_stratum_le(lhs: str, rhs: str) -> bool:
    """Firewall-2 partial order: S1 <= S2 <= S3, with `U` strictly isolated."""
    if lhs == "U" or rhs == "U":
        return lhs == rhs
    if lhs not in WALL3_STRATUM_ORDER or rhs not in WALL3_STRATUM_ORDER:
        return False
    return WALL3_STRATUM_ORDER[lhs] <= WALL3_STRATUM_ORDER[rhs]


def wall3_stratum_join_isolated(lhs: str, rhs: str) -> str | None:
    """Firewall-2 isolated join: `U` joined with any non-`U` returns `None`."""
    if lhs == "U" and rhs == "U":
        return "U"
    if lhs == "U" or rhs == "U":
        return None
    if lhs not in WALL3_STRATUM_ORDER or rhs not in WALL3_STRATUM_ORDER:
        return None
    return lhs if WALL3_STRATUM_ORDER[lhs] >= WALL3_STRATUM_ORDER[rhs] else rhs


# ---------------------------------------------------------------------------
# Surface Proposition Parser & Canonical Disambiguation (PR1 - PR5)
# ---------------------------------------------------------------------------

_PROP_TOKEN_RE = re.compile(
    r"\s*(?:(pre\[)|(\|-)|(前\[)|(⊩)|(<->|↔)|(->|→)|(/\\|∧)|(\\/|∨)|(~|¬)|(\()|(\))|(;)|(\])|([A-Za-z_][A-Za-z0-9_]*!?))"
)


_BOOL_LITERALS = {"True": True, "true": True, "⊤": True, "False": False, "false": False, "⊥": False}


def validate_expr_wrapper(node):
    if "expr" in node and (
        node.keys() & {"op", "value", "left", "right", "body", "args"}
        or ("kind" in node and node.get("kind") not in {"sys", "pair", "map", "law", "claim", "offer", "run_monitor", "reading", "policy"})
    ):
        raise ValueError("An expression wrapper cannot also specify an operator or operands")


def resolve_node_scale(node: Mapping[str, Any]) -> str | None:
    validate_expr_wrapper(node)
    first, second = node.get("scale_sort"), node.get("scale")
    if first is not None and second is not None and str(first) != str(second):
        raise ValueError(f"Conflicting scale annotations {first!r} and {second!r}")
    value = second if first is None else first
    return None if value is None else validate_scale_sort(str(value))


def quantifier_types(node):
    types = node.get("var_types", {})
    if not isinstance(types, Mapping):
        raise ValueError("Quantifier var_types must be a mapping")
    return types


def quantifier_vars(node):
    single = [node["var"]] if isinstance(node.get("var"), str) else []
    return single + list(node.get("vars") or ())


def normalize_prop_ast(node: Any, *, bound: frozenset[str] = frozenset(),
                       allow_bare_bool_ops: bool = True) -> Any:
    """Canonicalize propositional constructors while preserving opaque domain nodes."""
    if type(node) is bool:
        return {"op": "bool", "value": node}
    if not isinstance(node, Mapping):
        return node
    raw = node.get("op", node.get("kind"))
    key = re.sub(r"[\s_.-]", "", str(raw or "")).casefold()
    def norm(value):
        return normalize_prop_ast(value, bound=bound, allow_bare_bool_ops=allow_bare_bool_ops)

    if key in {"atom", "ident"}:
        name = str(node.get("name", ""))
        out = ({"op": "bool", "value": _BOOL_LITERALS[name]} if name not in bound and name in _BOOL_LITERALS
               else {"op": "atom", "name": name})
    elif key == "bool":
        out = {"op": "bool", "value": require_bool(node, "value")}
    elif allow_bare_bool_ops and isinstance(raw, str) and raw in _BOOL_LITERALS and "value" not in node:
        out = {"op": "bool", "value": _BOOL_LITERALS[raw]}
    elif key in {"forall", "exists"} and "body" in node:
        out = {**node, "op": key, "body": normalize_prop_ast(
            node["body"], bound=bound.union(quantifier_vars(node)), allow_bare_bool_ops=allow_bare_bool_ops)}
        out.pop("kind", None)
    elif key in {"and", "or", "imp", "iff", "not", "preimp"}:
        if "args" in node and ("left" in node or "right" in node):
            raise ValueError(f"Conflicting 'args' and 'left'/'right' on {key!r} node")
        if "args" in node:
            args = node["args"]
            if not isinstance(args, (list, tuple)):
                raise ValueError(f"{key} args must be a sequence")
            args = [norm(arg) for arg in args]
            if key in {"and", "or"}:
                out = args[0] if args else {"op": "bool", "value": key == "and"}
                for arg in args[1:]:
                    out = {"op": key, "left": out, "right": arg}
            elif key in {"imp", "iff"} and len(args) == 2:
                out = {"op": key, "left": args[0], "right": args[1]}
            elif key == "not" and len(args) == 1:
                out = {"op": key, "arg": args[0]}
            else:
                raise ValueError(f"Invalid arity for {key!r}")
        elif key == "preimp":
            out = {"op": "pre_imp", "premises": [norm(x) for x in node["premises"]],
                   "conclusion": norm(node["conclusion"])}
        else:
            out = {k: norm(v) if k in {"arg", "left", "right"} else v
                   for k, v in node.items() if k != "kind"}
            out["op"] = key
    else:
        return dict(node)
    if "id" in node and isinstance(out, Mapping):
        out = {**out, "id": node["id"]}
    return out


def is_prop_ast(node, *, bound: frozenset[str] = frozenset()):
    node = normalize_prop_ast(node, bound=bound)
    if not isinstance(node, Mapping):
        return False
    op = node.get("op")
    if op == "bool":
        return type(node.get("value")) is bool
    if op == "atom":
        return isinstance(node.get("name"), str)
    if op == "not":
        return is_prop_ast(node.get("arg"), bound=bound)
    if op == "pre_imp":
        return all(is_prop_ast(p, bound=bound) for p in node["premises"]) and is_prop_ast(node["conclusion"], bound=bound)
    return op in {"and", "or", "imp", "iff"} and all(is_prop_ast(node.get(k), bound=bound) for k in ("left", "right"))


def declaration_bound_names(decl):
    return (frozenset(getattr(decl, "params", ())) | frozenset(getattr(decl, "aliases", ()))
            | frozenset(name for name, _, _ in getattr(decl, "let_aliases", ())))


def authored_prop_ast(decl):
    bound = declaration_bound_names(decl)
    conclusion = normalize_prop_ast(decl.conclusion, bound=bound)
    if decl.raw.get("expr") is not None:
        expr = parse_authored_expr(decl.raw["expr"], bound=bound)
        if conclusion and conclusion != expr:
            raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Declaration expr conflicts with conclusion", decl.id)
        conclusion = expr
    if not is_prop_ast(conclusion, bound=bound) or not all(is_prop_ast(p, bound=bound) for p in decl.premises):
        return None
    return normalize_prop_ast({"op": "pre_imp", "premises": decl.premises, "conclusion": conclusion}
                              if decl.premises else conclusion, bound=bound)


def _tokenize_prop(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    pos = 0
    n = len(text)
    while pos < n:
        if text[pos].isspace():
            pos += 1
            continue
        m = _PROP_TOKEN_RE.match(text, pos)
        if m is None:
            raise PrcCompileError(
                COMPILE_ERR_PRECEDENCE,
                f"Unexpected token near {text[pos:pos + 24]!r}",
            )
        val = m.group(0).strip()
        if m.group(1) or m.group(3):
            tokens.append(("PRE_OPEN", val))
        elif m.group(2) or m.group(4):
            tokens.append(("TURNSTILE", val))
        elif m.group(5):
            tokens.append(("IFF", val))
        elif m.group(6):
            tokens.append(("IMP", val))
        elif m.group(7):
            tokens.append(("AND", val))
        elif m.group(8):
            tokens.append(("OR", val))
        elif m.group(9):
            tokens.append(("NOT", val))
        elif m.group(10):
            tokens.append(("LPAREN", val))
        elif m.group(11):
            tokens.append(("RPAREN", val))
        elif m.group(12):
            tokens.append(("SEMI", val))
        elif m.group(13):
            tokens.append(("RBRACK", val))
        else:
            tokens.append(("IDENT", val))
        pos = m.end()
    return tokens


class _PropParser:
    """Recursive-descent parser enforcing `pre[H...] |- C` (prec 10) < `<->` (20) < `->` (25)."""

    def __init__(self, tokens: list[tuple[str, str]]) -> None:
        self.tokens = tokens
        self.idx = 0

    def peek(self) -> tuple[str, str] | None:
        if self.idx < len(self.tokens):
            return self.tokens[self.idx]
        return None

    def consume(self, expected_kind: str | None = None) -> tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Unexpected end of expression")
        if expected_kind is not None and tok[0] != expected_kind:
            raise PrcCompileError(
                COMPILE_ERR_PRECEDENCE,
                f"Expected {expected_kind}, got {tok[0]} ({tok[1]!r})",
            )
        self.idx += 1
        return tok

    def parse_top(self) -> dict[str, Any]:
        ast = self.parse_pre()
        if self.peek() is not None:
            raise PrcCompileError(
                COMPILE_ERR_PRECEDENCE,
                f"Trailing tokens starting at {self.peek()!r}",
            )
        return ast

    def parse_pre(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok[0] == "PRE_OPEN":
            self.consume("PRE_OPEN")
            premises: list[dict[str, Any]] = []
            if self.peek() is not None and self.peek()[0] != "RBRACK":  # type: ignore[index]
                premises.append(self.parse_pre())
                while self.peek() is not None and self.peek()[0] == "SEMI":  # type: ignore[index]
                    self.consume("SEMI")
                    if self.peek() is not None and self.peek()[0] == "RBRACK":  # type: ignore[index]
                        break
                    premises.append(self.parse_pre())
            self.consume("RBRACK")
            self.consume("TURNSTILE")
            # Precedence 10: RHS parses full iff/imp/or/and expression!
            conclusion = self.parse_pre()
            return {"op": "pre_imp", "premises": premises, "conclusion": conclusion}
        return self.parse_iff()

    def parse_iff(self) -> dict[str, Any]:
        node = self.parse_imp()
        while self.peek() is not None and self.peek()[0] == "IFF":  # type: ignore[index]
            self.consume("IFF")
            rhs = self.parse_imp()
            node = {"op": "iff", "left": node, "right": rhs}
        return node

    def parse_imp(self) -> dict[str, Any]:
        node = self.parse_or()
        if self.peek() is not None and self.peek()[0] == "IMP":  # type: ignore[index]
            self.consume("IMP")
            rhs = self.parse_imp()
            return {"op": "imp", "left": node, "right": rhs}
        return node

    def parse_or(self) -> dict[str, Any]:
        node = self.parse_and()
        while self.peek() is not None and self.peek()[0] == "OR":  # type: ignore[index]
            self.consume("OR")
            rhs = self.parse_and()
            node = {"op": "or", "left": node, "right": rhs}
        return node

    def parse_and(self) -> dict[str, Any]:
        node = self.parse_unary()
        while self.peek() is not None and self.peek()[0] == "AND":  # type: ignore[index]
            self.consume("AND")
            rhs = self.parse_unary()
            node = {"op": "and", "left": node, "right": rhs}
        return node

    def parse_unary(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok[0] == "NOT":
            self.consume("NOT")
            return {"op": "not", "arg": self.parse_unary()}
        if tok is not None and tok[0] == "LPAREN":
            self.consume("LPAREN")
            inner = self.parse_pre()
            self.consume("RPAREN")
            return inner
        _, ident = self.consume("IDENT")
        return {"op": "atom", "name": ident}


def parse_prop_expr(text: str, *, bound: frozenset[str] = frozenset()) -> dict[str, Any]:
    """Parse propositional / `前[...] ⊩ C` expression with `PR1` precedence `10 < 20 (↔)`."""
    tokens = _tokenize_prop(text)
    if not tokens:
        raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Empty propositional expression")
    return normalize_prop_ast(_PropParser(tokens).parse_top(), bound=bound)


def _format_prop_inner(node: Mapping[str, Any], style: str) -> str:
    op = str(node["op"])
    if op == "bool":
        return "True" if node["value"] else "False"
    if op == "atom":
        return str(node["name"])
    if op == "not":
        sym = "¬" if style == "wen" else "~"
        arg = node["arg"]
        inner = _format_prop_inner(arg, style)
        if arg["op"] in {"imp", "iff", "and", "or", "pre_imp"}:
            return f"{sym}({inner})"
        return f"{sym}{inner}"
    if op in {"and", "or", "imp", "iff"}:
        sym_map = {
            "wen": {"and": " ∧ ", "or": " ∨ ", "imp": " → ", "iff": " ↔ "},
            "ascii": {"and": " /\\ ", "or": " \\/ ", "imp": " -> ", "iff": " <-> "},
        }
        sep = sym_map[style][op]
        lhs = _format_prop_inner(node["left"], style)
        rhs = _format_prop_inner(node["right"], style)
        precedence = {"pre_imp": 10, "iff": 20, "imp": 25, "or": 30, "and": 35, "not": 60}
        op_prec = precedence[op]
        lhs_prec = precedence.get(node["left"]["op"], 100)
        rhs_prec = precedence.get(node["right"]["op"], 100)
        if lhs_prec < op_prec or (lhs_prec == op_prec and op == "imp"):
            lhs = f"({lhs})"
        if rhs_prec < op_prec or (rhs_prec == op_prec and op in {"and", "or", "iff"}):
            rhs = f"({rhs})"
        return f"{lhs}{sep}{rhs}"
    if op == "pre_imp":
        head = "前" if style == "wen" else "pre"
        turn = "⊩" if style == "wen" else "|-"
        pre_s = "; ".join(
            f"({_format_prop_inner(p, style)})" if p["op"] == "pre_imp"
            else _format_prop_inner(p, style) for p in node["premises"]
        )
        conc = node["conclusion"]
        conc_s = _format_prop_inner(conc, style)
        if conc["op"] in {"and", "or", "imp", "iff", "pre_imp"}:
            conc_s = f"({conc_s})"
        return f"{head}[{pre_s}] {turn} {conc_s}"
    raise ValueError(f"Unsupported prop AST node op: {op!r}")


def format_prop_expr(node: Mapping[str, Any], *, style: str = "wen") -> str:
    """Canonical printer enforcing parentheses around compound `(C)` in `前[...] ⊩ (C)`."""
    if style not in {"wen", "ascii"}:
        raise ValueError(f"Invalid format style {style!r}")
    return _format_prop_inner(node, style)


def eval_prop_expr(node: Mapping[str, Any], env: Mapping[str, bool] | None = None) -> bool:
    """Evaluate a propositional AST under an optional boolean valuation."""
    op = str(node["op"])
    if op == "bool":
        return bool(node["value"])
    if op == "atom":
        name = str(node["name"])
        if env is None or name not in env:
            raise ValueError(f"Unbound propositional atom {name!r}")
        return bool(env[name])
    if op == "not":
        return not eval_prop_expr(node["arg"], env)
    if op == "and":
        return eval_prop_expr(node["left"], env) and eval_prop_expr(node["right"], env)
    if op == "or":
        return eval_prop_expr(node["left"], env) or eval_prop_expr(node["right"], env)
    if op == "imp":
        return (not eval_prop_expr(node["left"], env)) or eval_prop_expr(node["right"], env)
    if op == "iff":
        return eval_prop_expr(node["left"], env) == eval_prop_expr(node["right"], env)
    if op == "pre_imp":
        pre_ok = all(eval_prop_expr(p, env) for p in node["premises"])
        return (not pre_ok) or eval_prop_expr(node["conclusion"], env)
    raise ValueError(f"Unsupported prop AST node op: {op!r}")


_UNMARKED_SCALE_OPS: frozenset[str] = frozenset(
    {
        "<=", "≤", "le",
        "<", "lt",
        ">=", "≥", "ge",
        ">", "gt",
        "==", "=", "eq",
        "+", "add",
        "0", "zero", "0[M]", "zero[M]", "零[M]",
    }
)
_NUMERIC_SCALE_LIT_RE = re.compile(r"^-?\d+(?:/\d+|\.\d+)?$")
_SCALE_ARITH_TERM_RE = re.compile(r"(?:零\[|zero\[|0\[|\+|\badd\[)")


def _is_scale_operand(val: Any) -> bool:
    if isinstance(val, bool) or val is None:
        return False
    if isinstance(val, (int, Fraction)):
        return True
    if isinstance(val, Mapping):
        return "op" in val or "expr" in val
    if isinstance(val, str):
        text = val.strip()
        return bool(text and (_NUMERIC_SCALE_LIT_RE.match(text) or _SCALE_ARITH_TERM_RE.search(text)))
    return False


def _is_scale_op_node(node: Mapping[str, Any]) -> bool:
    op = str(node.get("op", ""))
    if op not in _UNMARKED_SCALE_OPS:
        return False
    if node.get("scale_sort") is not None or node.get("scale") is not None:
        return True
    if op in {"<=", "≤", "le", "<", "lt", ">=", "≥", "ge", ">", "gt", "==", "=", "eq"}:
        left, right = node.get("left"), node.get("right")
        if left in ("d", "v") or right in ("d", "v"):
            return False
        if type(left) is bool or type(right) is bool:
            return False
        if op in {"eq", "==", "="} and ("left" in node or "right" in node) and not (
            _is_scale_operand(left) or _is_scale_operand(right)
        ):
            return False
    return True


def _is_unmarked_scale_op_node(node: Mapping[str, Any]) -> bool:
    return _is_scale_op_node(node) and resolve_node_scale(node) is None


def canonicalize_operator(
    op_spec: Mapping[str, Any],
    *,
    known_scales: Sequence[str] = (),
    live_predicates: set[str] | None = None,
) -> dict[str, Any]:
    """Normalize canonical operator forms and enforce `PR2` / `PR3` disambiguation."""
    out = dict(op_spec)
    op = str(out.get("op", ""))

    # PR2: `同[L]` homograph check vs `界同[L]` / `同[R]`
    if op in {"同", "agree"}:
        target = str(out.get("rel") or out.get("arg") or "")
        target_kind = str(out.get("target_kind", ""))
        if target_kind == "context_family" or (live_predicates and target in live_predicates):
            if not out.get("migrated_from_id"):
                raise PrcCompileError(
                    COMPILE_ERR_HOMOGRAPH,
                    f"Legacy homograph `同[{target}]` on context family must migrate to `界同[{target}]` / `ctx_eq[{target}]`",
                )
            out["op"] = "ctx_eq"
            out["live"] = target
        else:
            out["op"] = "agree"

    # Legacy `通[q, L]` -> canonical `exact_summary[L, q]` (`拟确[L, q]`)
    elif op in {"通", "tong"}:
        q_arg = out.get("q") if "q" in out else out.get("first")
        l_arg = out.get("live") if "live" in out else out.get("second")
        out = {
            "op": "exact_summary",
            "live": l_arg,
            "summary": q_arg,
            "migrated_from": "通",
        }
    elif op in {"拟确", "exact_summary"}:
        out["op"] = "exact_summary"

    # Legacy `承[R]` -> canonical `box[R]` (`□[R]`)
    elif op in {"承", "□", "box"}:
        out["op"] = "box"
        out.setdefault("dead_end_vacuous", True)

    # `核[F]` eta-expansion -> `fun x => gfp[F](x)`
    elif op in {"核", "gfp"}:
        out["op"] = "gfp"
        if "arg" not in out or out["arg"] is None:
            out = {
                "op": "lambda",
                "var": "x",
                "body": {"op": "gfp", "F": out.get("F"), "arg": "x"},
                "eta_expanded": True,
            }

    # `0[M]` -> canonical `zero[M]` (`零[M]`)
    elif op in {"0[M]", "zero[M]", "零[M]", "zero"}:
        known = {s for s in known_scales if s}
        scale_ref = resolve_node_scale(out)
        if not scale_ref and len(known) > 1:
            raise PrcCompileError(
                COMPILE_ERR_SCALE_AMBIGUITY,
                "Bare `0` / `zero` is ambiguous when >1 OrderedScale shares a carrier",
            )
        out["op"] = "zero"
        if scale_ref:
            validate_scale_sort(str(scale_ref), "scale_sort")
            out["scale_sort"] = str(scale_ref)

    # PR3: bare scale comparisons / arithmetic / zero when >1 OrderedScale shares a carrier
    elif _is_scale_op_node(out):
        known = {s for s in known_scales if s}
        scale_ref = resolve_node_scale(out)
        if not scale_ref and len(known) > 1:
            raise PrcCompileError(
                COMPILE_ERR_SCALE_AMBIGUITY,
                f"Unannotated operator {op!r} is ambiguous across scales {sorted(known)}",
            )
        if scale_ref:
            validate_scale_sort(str(scale_ref), "scale_sort")

    return out


def _has_unmarked_scale_op(node: Any) -> bool:
    if isinstance(node, Mapping):
        if _is_unmarked_scale_op_node(node):
            return True
        return any(_has_unmarked_scale_op(v) for v in node.values() if isinstance(v, (Mapping, list, tuple)))
    if isinstance(node, (list, tuple)):
        return any(_has_unmarked_scale_op(x) for x in node if isinstance(x, (Mapping, list, tuple)))
    return False


_SCALE_OR_HOMOGRAPH_RE = re.compile(
    r"(?:<=|≤|<(?![->])|>=|≥|(?<!-)>(?!-)|==|(?<!!)=|零\[|zero\[|0\[|\+|\b(?:le|lt|gt|ge|eq|add)\[|(?<!界)同\[|界同\[|ctx_eq\[|agree\[)"
)

_LAW_SCALE_TOKEN_RE = re.compile(
    r"\s*(?:(pre\[)|(前\[)|(\|-)|(⊩)|(<->|↔)|(->|→)|(/\\|∧)|(\\/|∨)|(~|¬|\bnot\b)"
    r"|(<=|≤|<|==|=|>=|≥|>|\b(?:le|lt|ge|gt|eq)(?=\[))(?:\[([^\]]*)\])?"
    r"|(\+|\badd(?=\[))(?:\[([^\]]*)\])?"
    r"|(?:零|zero|0)\[([^\]]*)\]"
    r"|(界同|ctx_eq)\[([^\]]*)\]"
    r"|(同|agree)\[([^\]]*)\]"
    r"|(-?\d+(?:/\d+|\.\d+)?)"
    r"|(\()|(\))|(;)|(\])|([A-Za-z_][A-Za-z0-9_]*!?))"
)


def _tokenize_law_scale_expr(text: str, bound: frozenset[str] = frozenset()) -> list[tuple[str, Any, str | None]]:
    tokens: list[tuple[str, Any, str | None]] = []
    pos = 0
    n = len(text)
    while pos < n:
        if text[pos].isspace():
            pos += 1
            continue
        m = _LAW_SCALE_TOKEN_RE.match(text, pos)
        if m is None:
            raise PrcCompileError(
                COMPILE_ERR_PRECEDENCE,
                f"Unexpected token near {text[pos:pos + 24]!r}",
            )
        if m.group(1) or m.group(2):
            tokens.append(("PRE_OPEN", m.group(0).strip(), None))
        elif m.group(3) or m.group(4):
            tokens.append(("TURNSTILE", m.group(0).strip(), None))
        elif m.group(5):
            tokens.append(("IFF", m.group(5), None))
        elif m.group(6):
            tokens.append(("IMP", m.group(6), None))
        elif m.group(7):
            tokens.append(("AND", m.group(7), None))
        elif m.group(8):
            tokens.append(("OR", m.group(8), None))
        elif m.group(9):
            tokens.append(("NOT", m.group(9), None))
        elif m.group(10):
            scale_tok = m.group(11)
            if scale_tok is not None and scale_tok.strip() not in SCALE_SORTS:
                raise PrcCompileError(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"Unknown scale annotation {scale_tok!r} on {m.group(10)!r}",
                )
            tokens.append(("CMP", m.group(10), scale_tok.strip() if scale_tok is not None else None))
        elif m.group(12):
            scale_tok = m.group(13)
            if scale_tok is not None and scale_tok.strip() not in SCALE_SORTS:
                raise PrcCompileError(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"Unknown scale annotation {scale_tok!r} on '+'",
                )
            tokens.append(("ADD", m.group(12), scale_tok.strip() if scale_tok is not None else None))
        elif m.group(14) is not None:
            scale_tok = m.group(14).strip()
            if scale_tok not in SCALE_SORTS:
                raise PrcCompileError(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"Unknown scale annotation {scale_tok!r} on zero",
                )
            tokens.append(("ZERO", "zero", scale_tok))
        elif m.group(15):
            tokens.append(("CTX_EQ", m.group(16).strip(), None))
        elif m.group(17):
            tokens.append(("AGREE", m.group(18).strip(), None))
        elif m.group(19):
            tokens.append(("NUM", m.group(19), None))
        elif m.group(20):
            tokens.append(("LPAREN", "(", None))
        elif m.group(21):
            tokens.append(("RPAREN", ")", None))
        elif m.group(22):
            tokens.append(("SEMI", ";", None))
        elif m.group(23):
            tokens.append(("RBRACK", "]", None))
        else:
            ident = m.group(24)
            if ident in bound and ident in _BOOL_LITERALS:
                tokens.append(("BOUND", ident, None))
            elif ident in {"True", "true", "⊤"}:
                tokens.append(("BOOL", True, None))
            elif ident in {"False", "false", "⊥"}:
                tokens.append(("BOOL", False, None))
            else:
                tokens.append(("IDENT", ident, None))
        pos = m.end()
    return tokens


class _LawScaleParser:
    def __init__(self, tokens: list[tuple[str, Any, str | None]]) -> None:
        self.tokens = tokens
        self.idx = 0

    def peek(self) -> tuple[str, Any, str | None] | None:
        return self.tokens[self.idx] if self.idx < len(self.tokens) else None

    def consume(self, expected: str | None = None) -> tuple[str, Any, str | None]:
        tok = self.peek()
        if tok is None:
            raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Unexpected end of expression")
        if expected is not None and tok[0] != expected:
            raise PrcCompileError(
                COMPILE_ERR_PRECEDENCE,
                f"Expected {expected}, got {tok[0]} ({tok[1]!r})",
            )
        self.idx += 1
        return tok

    def parse_top(self) -> dict[str, Any]:
        node = self.parse_pre()
        if self.peek() is not None:
            raise PrcCompileError(
                COMPILE_ERR_PRECEDENCE,
                f"Trailing tokens starting at {self.peek()!r}",
            )
        return node

    def parse_pre(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok[0] == "PRE_OPEN":
            self.consume("PRE_OPEN")
            premises: list[dict[str, Any]] = []
            if self.peek() is not None and self.peek()[0] != "RBRACK":  # type: ignore[index]
                premises.append(self.parse_pre())
                while self.peek() is not None and self.peek()[0] == "SEMI":  # type: ignore[index]
                    self.consume("SEMI")
                    if self.peek() is not None and self.peek()[0] == "RBRACK":  # type: ignore[index]
                        break
                    premises.append(self.parse_pre())
            self.consume("RBRACK")
            self.consume("TURNSTILE")
            conclusion = self.parse_pre()
            return {"op": "pre_imp", "premises": premises, "conclusion": conclusion}
        return self.parse_iff()

    def parse_iff(self) -> dict[str, Any]:
        node = self.parse_imp()
        while self.peek() is not None and self.peek()[0] == "IFF":  # type: ignore[index]
            self.consume("IFF")
            node = {"op": "iff", "left": node, "right": self.parse_imp()}
        return node

    def parse_imp(self) -> dict[str, Any]:
        node = self.parse_or()
        if self.peek() is not None and self.peek()[0] == "IMP":  # type: ignore[index]
            self.consume("IMP")
            return {"op": "imp", "left": node, "right": self.parse_imp()}
        return node

    def parse_or(self) -> dict[str, Any]:
        node = self.parse_and()
        while self.peek() is not None and self.peek()[0] == "OR":  # type: ignore[index]
            self.consume("OR")
            node = {"op": "or", "left": node, "right": self.parse_and()}
        return node

    def parse_and(self) -> dict[str, Any]:
        node = self.parse_unary()
        while self.peek() is not None and self.peek()[0] == "AND":  # type: ignore[index]
            self.consume("AND")
            node = {"op": "and", "left": node, "right": self.parse_unary()}
        return node

    def parse_unary(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok[0] == "NOT":
            self.consume("NOT")
            return {"op": "not", "arg": self.parse_unary()}
        if tok is not None and tok[0] in {"IDENT", "BOUND"}:
            if self.idx + 1 < len(self.tokens) and self.tokens[self.idx + 1][0] in {"CMP", "ADD"}:
                return self.parse_cmp()
            return {"op": "atom", "name": self.consume()[1]}
        if tok is not None and tok[0] == "BOOL":
            self.consume("BOOL")
            return {"op": "bool", "value": bool(tok[1])}
        if tok is not None and tok[0] == "CTX_EQ":
            _, target, _ = self.consume("CTX_EQ")
            args: list[Any] = []
            while self.peek() is not None and self.peek()[0] in {"IDENT", "NUM"}:  # type: ignore[index]
                args.append(self.consume()[1])
            return {"op": "ctx_eq", "live": target, "args": args}
        if tok is not None and tok[0] == "AGREE":
            _, target, _ = self.consume("AGREE")
            args = []
            while self.peek() is not None and self.peek()[0] in {"IDENT", "NUM"}:  # type: ignore[index]
                args.append(self.consume()[1])
            return {"op": "同", "rel": target, "args": args}
        if tok is not None and tok[0] == "LPAREN":
            saved = self.idx
            try:
                self.consume("LPAREN")
                inner = self.parse_pre()
                self.consume("RPAREN")
                nxt = self.peek()
                if nxt is None or nxt[0] not in {"CMP", "ADD"}:
                    return inner
            except PrcCompileError:
                pass
            self.idx = saved
        return self.parse_cmp()

    def parse_cmp(self) -> dict[str, Any]:
        lhs = self.parse_term()
        _, cmp_op, cmp_scale = self.consume("CMP")
        rhs = self.parse_term()
        node: dict[str, Any] = {"op": cmp_op, "left": lhs, "right": rhs}
        if cmp_scale is not None:
            node["scale_sort"] = cmp_scale
        return node

    def parse_term(self) -> Any:
        node = self.parse_factor()
        while self.peek() is not None and self.peek()[0] == "ADD":  # type: ignore[index]
            _, _, add_scale = self.consume("ADD")
            rhs = self.parse_factor()
            out: dict[str, Any] = {"op": "add", "left": node, "right": rhs}
            if add_scale is not None:
                out["scale_sort"] = add_scale
            node = out
        return node

    def parse_factor(self) -> Any:
        tok = self.peek()
        if tok is None:
            raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Unexpected end of expression")
        if tok[0] == "LPAREN":
            self.consume("LPAREN")
            inner = self.parse_term()
            self.consume("RPAREN")
            return inner
        if tok[0] == "ZERO":
            _, _, zscale = self.consume("ZERO")
            return {"op": "zero", "scale_sort": zscale}
        if tok[0] in {"NUM", "IDENT", "BOUND", "BOOL"}:
            _, val, _ = self.consume()
            return val
        raise PrcCompileError(COMPILE_ERR_PRECEDENCE, f"Unexpected token {tok[1]!r}")


def _parse_law_scale_expr(text: str, bound: frozenset[str] = frozenset()) -> dict[str, Any]:
    tokens = _tokenize_law_scale_expr(text, bound)
    if not tokens:
        raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Empty expression")
    return _LawScaleParser(tokens).parse_top()


def parse_authored_expr(expr, *, bound: frozenset[str] = frozenset()):
    if isinstance(expr, str):
        expr = _parse_law_scale_expr(expr, bound) if _SCALE_OR_HOMOGRAPH_RE.search(expr) else parse_prop_expr(expr, bound=bound)
    return normalize_prop_ast(expr, bound=bound)


def _parse_law_scale_term(text: str) -> Any:
    tokens = _tokenize_law_scale_expr(text)
    if not tokens:
        raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Empty expression")
    parser = _LawScaleParser(tokens)
    node = parser.parse_term()
    if parser.peek() is not None:
        raise PrcCompileError(
            COMPILE_ERR_PRECEDENCE,
            f"Trailing tokens starting at {parser.peek()!r}",
        )
    return node


# ---------------------------------------------------------------------------
# Typed IR Declaration Dataclasses (8 Construct Families)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SysDecl:
    id: str
    ast_kind: str
    stratum: str
    carrier: dict[str, Any]
    scale_sort: str | None
    extra_scales: tuple[str, ...]
    relations: dict[str, Any]
    predicates: dict[str, Any]
    fixed_relations: tuple[str, ...]
    ops: tuple[dict[str, Any], ...]
    bindings: dict[str, str]
    enums: tuple[str, ...]
    is_unbounded_diagonal: bool
    moves_present: bool
    is_continuous_periphery: bool
    higher_order_nonmonotone_gfp: bool
    imports: tuple[str, ...]
    raw: dict[str, Any]
    scale_sort_explicit: bool = True

    params: dict[str, Any] = field(default_factory=dict)
    V_set: tuple[str, ...] = ()
    raw_ops: tuple[Any, ...] = ()
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...] = ()
    aliases: dict[str, Any] = field(default_factory=dict)

@dataclass(frozen=True)
class PairDecl:
    id: str
    ast_kind: str
    stratum: str
    left_sys: str
    right_sys: str
    weights: tuple[Fraction, Fraction] | None
    scale_sort: str | None
    interchange_proof: str | None
    right_cancellative_proof: str | None
    allowed: dict[str, Any]
    bound_R: Fraction | None
    desugared_sys_id: str
    desugared_proc_id: str
    step_rel: str
    imports: tuple[str, ...]
    raw: dict[str, Any]
    scale_sort_explicit: bool = True

    params: dict[str, Any] = field(default_factory=dict)
    V_set: tuple[str, ...] = ()
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...] = ()
    aliases: dict[str, Any] = field(default_factory=dict)
    extra_scales: tuple[str, ...] = ()

@dataclass(frozen=True)
class MapDecl:
    id: str
    ast_kind: str
    stratum: str
    map_kind: str
    source: str
    target: str
    mapping: Any
    revocable_proof: str | None
    channel_law: str | None
    vsim_spec: dict[str, Any] | None
    imports: tuple[str, ...]
    raw: dict[str, Any]
    attached_to: str | None = None

    params: dict[str, Any] = field(default_factory=dict)
    V_set: tuple[str, ...] = ()
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...] = ()
    aliases: dict[str, Any] = field(default_factory=dict)
    scale_sort: str | None = None
    scale_sort_explicit: bool = False
    extra_scales: tuple[str, ...] = ()

@dataclass(frozen=True)
class LawDecl:
    id: str
    ast_kind: str
    stratum: str
    params: dict[str, Any]
    premises: tuple[dict[str, Any], ...]
    conclusion: dict[str, Any]
    val_obj_decls: tuple[dict[str, Any], ...]
    imports: tuple[str, ...]
    aliases: dict[str, Any]
    reexports: tuple[str, ...]
    taint_set: tuple[str, ...]
    unqualified_primitives: tuple[str, ...]
    target_stratum: str | None
    param_indep_cert: dict[str, Any] | None
    raw: dict[str, Any]
    V_set: tuple[str, ...] = ()
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...] = ()
    scale_sort: str | None = None
    scale_sort_explicit: bool = False
    extra_scales: tuple[str, ...] = ()


@dataclass(frozen=True)
class ClaimDecl:
    id: str
    ast_kind: str
    stratum: str
    V_set: tuple[str, ...]
    obs_map_id: str | None
    monitor_id: str | None
    premises: tuple[dict[str, Any], ...]
    conclusion: dict[str, Any]
    imports: tuple[str, ...]
    aliases: dict[str, Any]
    reexports: tuple[str, ...]
    eternal_from_prefix: bool
    target_stratum: str | None
    raw: dict[str, Any]
    params: dict[str, Any] = field(default_factory=dict)
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...] = ()
    scale_sort: str | None = None
    scale_sort_explicit: bool = False
    extra_scales: tuple[str, ...] = ()


@dataclass(frozen=True)
class OfferDecl:
    id: str
    ast_kind: str
    stratum: str
    normative_text: str
    mechanism_hooks: tuple[str, ...]
    raw_has_lean_anchors_key: bool
    imports: tuple[str, ...]
    raw: dict[str, Any]


@dataclass(frozen=True)
class RunMonitorDecl:
    id: str
    ast_kind: str
    stratum: str
    system_id: str | None
    pair_id: str | None
    obs_map_id: str | None
    premise_inventory: tuple[str, ...]
    declared_premises: tuple[str, ...]
    monitor_spec: dict[str, Any]
    lean_proof_ref: str | None
    horizon_T: int
    trajectory: tuple[dict[str, Any], ...]
    twin_trajectory: tuple[dict[str, Any], ...]
    imports: tuple[str, ...]
    raw: dict[str, Any]
    V_set: tuple[str, ...] = ()

    params: dict[str, Any] = field(default_factory=dict)
    let_aliases: tuple[tuple[str, str, tuple[str, ...]], ...] = ()
    aliases: dict[str, Any] = field(default_factory=dict)
    scale_sort: str | None = None
    scale_sort_explicit: bool = False
    extra_scales: tuple[str, ...] = ()

@dataclass(frozen=True)
class ReadingDecl:
    id: str
    ast_kind: str
    stratum: str
    src_span: str
    delta_premise: tuple[str, ...]
    reading_role: str
    target_claim_id: str | None
    payload: dict[str, Any]
    imports: tuple[str, ...]
    raw: dict[str, Any]


PrcDecl = (
    SysDecl
    | PairDecl
    | MapDecl
    | LawDecl
    | ClaimDecl
    | OfferDecl
    | RunMonitorDecl
    | ReadingDecl
)


@dataclass(frozen=True)
class PrcBundle:
    case_id: str
    sub_id: str
    title: str
    stage: str
    expected_verdict: str | None
    declarations: tuple[PrcDecl, ...]
    by_id: dict[str, PrcDecl]
    query: dict[str, Any]
    metadata: dict[str, Any]
    raw: dict[str, Any]


@dataclass(frozen=True)
class CompileCheckResult:
    ok: bool
    verdict: str
    exit_code: int
    diagnostics: tuple[dict[str, Any], ...]
    v_set_map: dict[str, tuple[str, ...]]
    taint_log: tuple[dict[str, Any], ...]

    def to_dict(self) -> dict[str, Any]:
        return json_safe(
            {
                "ok": self.ok,
                "verdict": self.verdict,
                "exit_code": self.exit_code,
                "diagnostics": list(self.diagnostics),
                "v_set_map": {k: list(v) for k, v in self.v_set_map.items()},
                "taint_log": list(self.taint_log),
            }
        )


# ---------------------------------------------------------------------------
# Parsing Raw Dicts / JSON into Typed IR
# ---------------------------------------------------------------------------


def _str_tuple(raw: Any) -> tuple[str, ...]:
    if raw is None:
        return ()
    if isinstance(raw, (list, tuple)):
        return tuple("" if x is None else str(x) for x in raw)
    return (str(raw),)


def _fixed_relation_names(*sources):
    names = {}
    for source in sources:
        fixed = source.get("fixed_relations")
        names.update(dict.fromkeys(fixed if isinstance(fixed, Mapping) else _str_tuple(fixed)))
    return tuple(names)


def _commitments(raw):
    if not isinstance(raw, (list, tuple, str)) or not all(isinstance(v, str) for v in raw):
        raise ValueError("V_set requires string commitments")
    return _str_tuple(raw)


def _parse_let_aliases(raw: Any) -> tuple[tuple[str, str, tuple[str, ...]], ...]:
    if not isinstance(raw, (tuple, list)):
        raise ValueError("let_aliases must be an ordered list of bindings")
    bindings = []
    for row in raw:
        if not isinstance(row, (tuple, list)) or len(row) != 3:
            raise ValueError("Each let binding must contain a name, reference, and commitment list")
        name, ref, commitments = row
        if not all(isinstance(s, str) and s.strip() for s in (name, ref)):
            raise ValueError("A let binding requires a nonempty name and reference")
        if not isinstance(commitments, (tuple, list)) or not all(isinstance(v, str) for v in commitments):
            raise ValueError("A let binding requires a list of commitment names")
        bindings.append((name, ref, tuple(commitments)))
    return tuple(bindings)


def _check_channel_scope(raw_bindings: Any, decl_id: str) -> dict[str, str]:
    """Enforce Channel ③/④ per-scope uniqueness (single symbol cannot bind two entities)."""
    if raw_bindings is None:
        return {}
    if isinstance(raw_bindings, Mapping):
        items = list(raw_bindings.items())
    elif isinstance(raw_bindings, Sequence) and not isinstance(raw_bindings, (str, bytes)):
        items = []
        for entry in raw_bindings:
            if not isinstance(entry, Sequence) or isinstance(entry, (str, bytes)) or len(entry) != 2:
                raise ValueError(f"Binding entry in {decl_id!r} must be a 2-tuple [sym, target], got {entry!r}")
            items.append((entry[0], entry[1]))
    else:
        raise ValueError(f"Bindings in {decl_id!r} must be a mapping or pair sequence")
    seen: dict[str, str] = {}
    for sym, target in items:
        sym_s = str(sym)
        target_s = str(target)
        if sym_s in seen and seen[sym_s] != target_s:
            raise PrcCompileError(
                COMPILE_ERR_SCOPE_COLLISION,
                f"Symbol {sym_s!r} bound to conflicting targets {seen[sym_s]!r} and {target_s!r}",
                location=decl_id,
            )
        seen[sym_s] = target_s
    return seen


def _check_enums(enums: Sequence[str], decl_id: str) -> None:
    for lit in enums:
        if not lit.startswith(".") or len(lit) < 2:
            raise PrcCompileError(
                TAMPER_ENUM_SYNTAX,
                f"Enum literal {lit!r} must carry dot prefix `.tag`",
                location=decl_id,
            )
        bare = lit[1:]
        if bare in SURFACE_CONSTRUCT_KEYWORDS:
            raise PrcCompileError(
                TAMPER_ENUM_SYNTAX,
                f"Enum literal {lit!r} collides with Channel ① construct keyword",
                location=decl_id,
            )


def _parse_decl(raw: Mapping[str, Any]) -> PrcDecl:
    kind = str(raw.get("kind", "")).strip()
    if kind not in DECL_KIND_TO_AST_ID:
        raise ValueError(f"Unknown IR declaration kind {kind!r}")
    decl_id = str(raw.get("id", "")).strip()
    if not decl_id:
        raise ValueError(f"Declaration of kind {kind!r} requires a non-empty 'id'")
    ast_kind = DECL_KIND_TO_AST_ID[kind]
    imports = _str_tuple(raw.get("imports"))
    raw_copy = dict(raw)
    val_objs = raw.get("val_obj_decls", ())
    if not isinstance(val_objs, (tuple, list)) or any(not isinstance(v, Mapping) for v in val_objs):
        raise ValueError("val_obj_decls must be a sequence of declaration objects")
    decl_bindings = _check_channel_scope(raw.get("bindings"), decl_id)
    v_set = _commitments(raw.get("V_set", ()))
    if "params" in raw:
        raw_params = raw.get("params")
        if isinstance(raw_params, Sequence) and not isinstance(raw_params, (str, bytes)):
            param_map = {}
            for entry in raw_params:
                if not isinstance(entry, (tuple, list)) or len(entry) != 2:
                    raise ValueError(f"Invalid parameter entry in {decl_id!r}")
                name, value = entry
                name = str(name)
                if name in param_map:
                    raise PrcCompileError(COMPILE_ERR_SCOPE_COLLISION, f"Duplicate parameter {name!r}", location=decl_id)
                param_map[name] = value
        elif isinstance(raw_params, Mapping):
            param_map = {str(k): v for k, v in raw_params.items()}
        elif raw_params is None:
            param_map = {}
        else:
            raise ValueError(f"Params in {decl_id!r} must be a mapping or pair sequence")
        for sym, target in decl_bindings.items():
            if sym in param_map and param_map[sym] != target:
                raise PrcCompileError(
                    COMPILE_ERR_SCOPE_COLLISION,
                    f"Symbol {sym!r} bound to conflicting targets {param_map[sym]!r} and {target!r}",
                    location=decl_id,
                )
    else:
        param_map = {}

    if kind in {"sys", "pair", "map", "law", "claim", "run_monitor"}:
        raw_scale = raw.get("scale_sort", raw.get("scale"))
        if kind in {"sys", "pair"} and isinstance(raw_scale, str) and not raw_scale.strip():
            scale_sort = None
        else:
            scale_sort = resolve_node_scale({k: raw[k] for k in ("scale", "scale_sort") if k in raw})
        explicit = require_bool(raw, "scale_sort_explicit", scale_sort is not None)
        if explicit and scale_sort is None:
            raise ValueError("An explicit scale requires a scale_sort")
        if kind == "sys" and "scale_sort" not in raw and scale_sort is None:
            scale_sort = "natOrderedScale"
        extra_scales = tuple(validate_scale_sort(v, "extra_scales") for v in raw.get("extra_scales", ()))
        scope = dict(params=param_map, V_set=v_set, scale_sort=scale_sort, scale_sort_explicit=explicit,
                     extra_scales=extra_scales, let_aliases=_parse_let_aliases(raw.get("let_aliases", ())),
                     aliases=dict(raw.get("aliases", {})))

    if kind == "sys":
        stratum = str(raw.get("stratum", "S1"))
        bindings = decl_bindings
        enums = _str_tuple(raw.get("enums"))
        _check_enums(enums, decl_id)
        all_scales = tuple(s for s in (((scale_sort,) if explicit else ()) + extra_scales) if s)
        live_preds = set(dict(raw.get("predicates", {})).keys())
        raw_ops = tuple(raw.get("ops", ()))
        ops = tuple(
            canonicalize_operator(op, known_scales=all_scales, live_predicates=live_preds)
            for op in raw_ops
        )
        return SysDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            carrier=dict(raw.get("carrier", {})),
            relations=dict(raw.get("relations", {})),
            predicates=dict(raw.get("predicates", {})),
            fixed_relations=_fixed_relation_names(raw.get("carrier", {}), raw),
            ops=ops,
            bindings=bindings,
            enums=enums,
            is_unbounded_diagonal=require_bool(raw, "is_unbounded_diagonal", False),
            moves_present=require_bool(raw, "moves_present", False),
            is_continuous_periphery=require_bool(raw, "is_continuous_periphery", False),
            higher_order_nonmonotone_gfp=require_bool(raw, "higher_order_nonmonotone_gfp", False),
            imports=imports,
            raw=raw_copy,
            raw_ops=raw_ops,
            **scope,
        )

    if kind == "pair":
        stratum = str(raw.get("stratum", "S1"))
        weights_raw = raw.get("weights")
        weights: tuple[Fraction, Fraction] | None = None
        if weights_raw is not None:
            if not isinstance(weights_raw, (list, tuple)) or len(weights_raw) != 2:
                raise ValueError(f"Pair {decl_id!r} weights must have length 2")
            weights = (
                to_nonneg_frac(weights_raw[0], "weights[0]"),
                to_nonneg_frac(weights_raw[1], "weights[1]"),
            )
        bound_r = to_nonneg_frac(raw["bound_R"], "bound_R") if raw.get("bound_R") is not None else None
        desugared_sys_id = str(raw.get("desugared_sys_id") or f"{decl_id}_sys")
        desugared_proc_id = str(raw.get("desugared_proc_id") or decl_id)
        step_rel = str(raw.get("step_rel") or f"procStepRel {desugared_proc_id}")
        return PairDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            left_sys=str(raw.get("left_sys", "")),
            right_sys=str(raw.get("right_sys", "")),
            weights=weights,
            interchange_proof=raw.get("interchange_proof"),
            right_cancellative_proof=raw.get("right_cancellative_proof"),
            allowed=dict(raw.get("allowed", {})),
            bound_R=bound_r,
            desugared_sys_id=desugared_sys_id,
            desugared_proc_id=desugared_proc_id,
            step_rel=step_rel,
            imports=imports,
            raw=raw_copy,
            **scope,
        )

    if kind == "map":
        stratum = str(raw.get("stratum", "S1"))
        map_kind = str(raw.get("map_kind", "obs"))
        if map_kind not in VALID_MAP_KINDS:
            raise ValueError(f"Map {decl_id!r} invalid map_kind {map_kind!r}")
        attached_to_raw = raw.get("attached_to")
        attached_to = str(attached_to_raw).strip() if attached_to_raw is not None else None
        return MapDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            map_kind=map_kind,
            source=str(raw.get("source", "")),
            target=str(raw.get("target", "")),
            mapping=raw.get("mapping"),
            revocable_proof=raw.get("revocable_proof"),
            channel_law=raw.get("channel_law"),
            vsim_spec=dict(raw["vsim_spec"]) if isinstance(raw.get("vsim_spec"), Mapping) else None,
            imports=imports,
            raw=raw_copy,
            attached_to=attached_to,
            **scope,
        )

    if kind in {"law", "claim"}:
        def prop_node(value):
            if type(value) is bool:
                return normalize_prop_ast(value)
            if isinstance(value, (int, Fraction)):
                return {"op": "const", "value": value}
            if not isinstance(value, Mapping):
                raise ValueError("Expected an IR expression")
            return dict(value)
        premises = tuple(prop_node(p) for p in raw.get("premises", ()))
        conclusion = prop_node(raw.get("conclusion", {}))

    if kind == "law":
        stratum = str(raw.get("stratum", "S1/0ax"))
        val_objs = tuple(dict(v) for v in raw.get("val_obj_decls", ()))
        return LawDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            premises=premises,
            conclusion=conclusion,
            val_obj_decls=val_objs,
            imports=imports,
            reexports=_str_tuple(raw.get("reexports")),
            taint_set=_str_tuple(raw.get("taint_set")),
            unqualified_primitives=_str_tuple(raw.get("unqualified_primitives")),
            target_stratum=raw.get("target_stratum"),
            param_indep_cert=(
                dict(raw["param_indep_cert"])
                if isinstance(raw.get("param_indep_cert"), Mapping)
                else None
            ),
            raw=raw_copy,
            **scope,
        )

    if kind == "claim":
        stratum = str(raw.get("stratum", "S2"))
        return ClaimDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            obs_map_id=raw.get("obs_map_id"),
            monitor_id=raw.get("monitor_id"),
            premises=premises,
            conclusion=conclusion,
            imports=imports,
            reexports=_str_tuple(raw.get("reexports")),
            eternal_from_prefix=require_bool(raw, "eternal_from_prefix", False),
            target_stratum=raw.get("target_stratum"),
            raw=raw_copy,
            **scope,
        )

    if kind == "offer":
        stratum = str(raw.get("stratum", "S3"))
        return OfferDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            normative_text=str(raw.get("normative_text", "")),
            mechanism_hooks=_str_tuple(raw.get("mechanism_hooks")),
            raw_has_lean_anchors_key=("lean_anchors" in raw),
            imports=imports,
            raw=raw_copy,
        )

    if kind == "run_monitor":
        stratum = str(raw.get("stratum", "S2"))
        trajectory = tuple(dict(step) for step in raw.get("trajectory", ()))
        if "horizon_T" in raw and raw.get("horizon_T") is not None:
            horizon_t = to_exact_int(raw["horizon_T"], "horizon_T")
        else:
            horizon_t = max(0, len(trajectory) - 1)
        if horizon_t < 0:
            raise ValueError(f"run_monitor {decl_id!r} horizon_T must be >= 0")
        return RunMonitorDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            system_id=raw.get("system_id"),
            pair_id=raw.get("pair_id"),
            obs_map_id=raw.get("obs_map_id"),
            premise_inventory=_str_tuple(raw.get("premise_inventory")),
            declared_premises=_str_tuple(raw.get("declared_premises")),
            monitor_spec=dict(raw.get("monitor_spec", {})),
            lean_proof_ref=raw.get("lean_proof_ref"),
            horizon_T=horizon_t,
            trajectory=trajectory,
            twin_trajectory=tuple(dict(step) for step in raw.get("twin_trajectory", ())),
            imports=imports,
            raw=raw_copy,
            **scope,
        )

    # kind == "reading"
    stratum = str(raw.get("stratum", "U"))
    role = str(raw.get("reading_role", "orthodox"))
    if role not in {"orthodox", "rival"}:
        raise ValueError(f"Reading {decl_id!r} invalid reading_role {role!r}")
    return ReadingDecl(
        id=decl_id,
        ast_kind=ast_kind,
        stratum=stratum,
        src_span=str(raw.get("src_span") or "").strip(),
        delta_premise=_str_tuple(raw.get("delta_premise")),
        reading_role=role,
        target_claim_id=raw.get("target_claim_id"),
        payload=dict(raw.get("payload", {})),
        imports=imports,
        raw=raw_copy,
    )


def parse_prc_bundle(raw_spec: Mapping[str, Any] | str | Path) -> PrcBundle:
    """Parse a raw dict, JSON string, or JSON file path into a `PrcBundle`."""
    if isinstance(raw_spec, Path):
        loaded = load_exact_json_file(raw_spec)
    elif isinstance(raw_spec, str):
        loaded = loads_exact_json(raw_spec)
    elif isinstance(raw_spec, Mapping):
        loaded = dict(raw_spec)
    else:
        raise ValueError(f"Unsupported PRC spec type: {type(raw_spec).__name__}")

    if not isinstance(loaded, Mapping):
        raise ValueError(f"PRC bundle must be a JSON object, got {type(loaded).__name__}")

    case_id = str(loaded.get("case_id", "")).strip() or "UNNAMED"
    sub_id = str(loaded.get("sub_id", "")).strip() or case_id
    title = str(loaded.get("title", sub_id))
    stage = str(loaded.get("stage", "refute"))
    if stage not in VALID_STAGES:
        raise ValueError(f"Invalid stage {stage!r}; expected one of {sorted(VALID_STAGES)}")
    expected_verdict = loaded.get("expected_verdict")

    raw_decls = loaded.get("declarations", ())
    if not isinstance(raw_decls, Sequence) or isinstance(raw_decls, (str, bytes)):
        raise ValueError("'declarations' must be a list of declaration objects")

    decls: list[PrcDecl] = []
    declared_names = set()
    by_id: dict[str, PrcDecl] = {}
    for item in raw_decls:
        if not isinstance(item, Mapping):
            raise ValueError("Each declaration must be a JSON object")
        d = _parse_decl(item)
        if _name_key(d.id) in declared_names:
            raise PrcCompileError(
                COMPILE_ERR_SCOPE_COLLISION,
                f"Duplicate declaration id {d.id!r}",
                location=d.id,
            )
        declared_names.add(_name_key(d.id))
        decls.append(d)
        by_id[d.id] = d

    query = dict(loaded.get("query", {}))
    metadata = dict(loaded.get("metadata", {}))

    return PrcBundle(
        case_id=case_id,
        sub_id=sub_id,
        title=title,
        stage=stage,
        expected_verdict=str(expected_verdict) if expected_verdict is not None else None,
        declarations=tuple(decls),
        by_id=by_id,
        query=query,
        metadata=metadata,
        raw=dict(loaded),
    )


# ---------------------------------------------------------------------------
# 6-Rule Firewall 2 Taint Inference, Schema Lock & Transitive `读` Guard
# ---------------------------------------------------------------------------


def _stratum_family(stratum: str) -> str:
    if stratum in S1_STRATA:
        return "S1"
    if stratum == "S2@V":
        return "S2@V"
    if stratum == "S2":
        return "S2"
    if stratum == "S3":
        return "S3"
    if stratum == "U":
        return "U"
    return stratum


def _alias_bindings(decl: SysDecl | PairDecl | MapDecl | RunMonitorDecl | LawDecl | ClaimDecl) -> tuple[tuple[str, Any, tuple[str, ...]], ...]:
    if decl.let_aliases:
        return decl.let_aliases
    return tuple(
        (name, value.get("ref", value), _str_tuple(value.get("V_set")))
        if isinstance(value, Mapping) else (name, value, ())
        for name, value in decl.aliases.items()
    )


_QUALIFIED_PART_RE = re.compile(r"«[^«»\r\n]+»|[^\W\d][\w']*(?:!(?!=))?")
_QUALIFIED_IDENT_RE = re.compile(rf"(?:{_QUALIFIED_PART_RE.pattern})(?:\.(?:{_QUALIFIED_PART_RE.pattern}))*")


def extract_qualified_tokens(text: str) -> list[str]:
    return _QUALIFIED_IDENT_RE.findall(text)


def split_qualified_parts(tok: str) -> list[str]:
    return _QUALIFIED_PART_RE.findall(tok)


def _name_key(name):
    if not _QUALIFIED_IDENT_RE.fullmatch(name):
        return name
    parts = split_qualified_parts(name)
    if len(parts) > 1 and parts[0] == "_root_":
        parts = parts[1:]
    # A dot inside a quoted component is data, never a namespace boundary.
    return ".".join(part[1:-1] if part.startswith("«") and "." not in part else part for part in parts)


def _resolve_reference_names(refs, known_ids):
    keys = {_name_key(ref) for ref in refs}
    return {name for name in known_ids if name in refs or _name_key(name) in keys}


def check_s1_forbidden_tokens(tokens):
    return {part.strip("«»") for tok in tokens if tok.removeprefix("_root_.") not in ALLOWED_QUALIFIED_S1_NAMES
            for part in split_qualified_parts(tok)
            if part.strip("«»") in FORBIDDEN_S1_PRIMITIVES}


# Constructors with intrinsic syntax. Other operator heads may be declared symbols.
_SYNTAX_OPS = frozenset("""
    atom ident bool true false forall exists and or not imp iff pre_imp preimp
    field call enum domain_op pair_compose lambda raw_premise raw_conclusion
    const lit num nat rational zero add sub mul div le lt ge gt eq ne
    agree ctx_eq exact_summary box gfp closed window_open escapes param_indep
    open_future gap says rel
""".split())


def _collect_expr_symbols(node, bound, *, include_keys=False):
    """Walk authored syntax with lexical scope. Quoted components retain their identity."""
    if isinstance(node, str):
        raw = node.strip()
        if raw and not any(ch.isspace() for ch in raw) and not _QUALIFIED_IDENT_RE.fullmatch(raw):
            if _name_key(raw) in bound:
                return
            yield raw
        for tok in extract_qualified_tokens(node):
            parts = split_qualified_parts(tok)
            rooted = parts[0] == "_root_" and len(parts) > 1
            if rooted or (_name_key(parts[0]) not in bound and _name_key(tok) not in bound):
                yield tok
                for length in range(2 if rooted else 1, len(parts)):
                    yield ".".join(parts[:length])
    elif isinstance(node, (tuple, list)):
        for item in node:
            yield from _collect_expr_symbols(item, bound, include_keys=include_keys)
    elif isinstance(node, Mapping):
        op = str(node.get("op", node.get("kind", ""))).casefold()
        target = node.get("target")
        if op == "field" and isinstance(target, Mapping) and target.get("op") in {"ident", "atom"}:
            target_name = str(target.get("name", ""))
            if target_name and not _QUALIFIED_IDENT_RE.fullmatch(target_name):
                yield from _collect_expr_symbols(target_name, bound, include_keys=include_keys)
            name = target_name + "." + str(node.get("field", ""))
            yield from _collect_expr_symbols(name, bound, include_keys=include_keys)
            node = {k: v for k, v in node.items() if k not in {"target", "field"}}
        if op in {"forall", "exists"}:
            names = quantifier_vars(node)
            if include_keys:
                yield from _collect_expr_symbols(names, (), include_keys=True)
            types = quantifier_types(node)
            local = set(bound)
            for name in names:
                yield from _collect_expr_symbols(types.get(name), local, include_keys=include_keys)
                local.add(_name_key(name))
            for name in types.keys() - set(names):
                yield from _collect_expr_symbols(types[name], bound, include_keys=include_keys)
            for field in ("body", "expr"):
                yield from _collect_expr_symbols(node.get(field), local, include_keys=include_keys)
            node = {k: v for k, v in node.items() if k not in {"body", "expr", "var", "vars", "var_types"}}
        for key, value in node.items():
            if key in {"_span", "_var_spans"}:
                continue
            if key in {"op", "kind", "canon_op"} and isinstance(value, str) and value.casefold() in _SYNTAX_OPS:
                continue
            if include_keys:
                yield from _collect_expr_symbols(key, bound, include_keys=True)
            table_ref = key in {"predicate", "pred", "relation", "rel", "summary", "live", "indices"}
            if key == "args" and op in {"closed", "modalclosed", "closedrp"}:
                table_ref = True
            yield from _collect_expr_symbols(value, () if table_ref else bound, include_keys=include_keys)


def _alias_reference_names(value):
    return set(_collect_expr_symbols(value, ()))


def _decl_bindings(decl):
    return decl.bindings if isinstance(decl, SysDecl) else dict(decl.raw.get("bindings") or ())


_TABLE_SLOTS = ("relations", "predicates", "fixed_relations")
_QUERY_FIELDS = frozenset("""
    model problem law_id claim_id target_claim_id system_id sys_id pair_id map_id obs_map_id monitor_id run_id
    stage n k n_states size kind schema query_kind family theorem manifest_entry_id trace sub_ids sub_verdicts
    obligations env bound_n bound_k smt expected_bool goal expr prop_expr conclusion premises ops op_check
    known_scales live_predicates scale_sort scale carrier relations predicates fixed_relations
""".split())
_DECL_FIELDS = frozenset().union(*(cls.__dataclass_fields__ for cls in (
    SysDecl, PairDecl, MapDecl, LawDecl, ClaimDecl, OfferDecl, RunMonitorDecl, ReadingDecl
))) | _QUERY_FIELDS | {"dependencies", "resolved_ref", "ir_slot_ext", "execution_class", "lean_anchors"}


def _flat_table_keys(source, reserved):
    return tuple(key for key, value in source.items()
                 if key not in reserved and isinstance(value, (Mapping, list, tuple)))


def _table_slots(source):
    for key in _TABLE_SLOTS:
        if key in source:
            yield "table_names", source[key]


def _nested_tables(node):
    if isinstance(node, Mapping):
        yield from _table_slots(node)
        for value in node.values():
            yield from _nested_tables(value)
    elif isinstance(node, (list, tuple)):
        for value in node:
            yield from _nested_tables(value)


def _carrier_slots(carrier):
    yield "expr", carrier
    yield from _nested_tables(carrier)


def _observation_map_symbols(mapping):
    if isinstance(mapping, Mapping) and not {"field", "fields", "op", "expr"} & mapping.keys():
        return tuple(mapping)
    if isinstance(mapping, (list, tuple)):
        return ()
    return mapping


def _iter_decl_slots(decl: PrcDecl):
    yield "binder_id", decl.id
    yield "table_names", _flat_table_keys(decl.raw, _DECL_FIELDS)
    for values in (getattr(decl, "params", {}), _decl_bindings(decl)):
        for name, typ in values.items():
            yield "param_types", typ
            yield "bind", name
    for attr in ("imports", "reexports", "obs_map_id", "monitor_id", "system_id", "pair_id",
                 "left_sys", "right_sys", "source", "target", "attached_to", "target_claim_id"):
        if hasattr(decl, attr):
            yield "dep_ref", getattr(decl, attr)
    yield "dep_ref", decl.raw.get("dependencies")
    yield "dep_ref", decl.raw.get("resolved_ref")
    for vo in getattr(decl, "val_obj_decls", decl.raw.get("val_obj_decls", ())):
        yield "expr", vo.get("expr")
        for role, key in (("dep_ref", "source"), ("param_types", "type"), ("data_only", "table"), ("bind", "id")):
            yield role, vo.get(key)
    if hasattr(decl, "let_aliases"):
        yield "alias_bindings", _alias_bindings(decl)
    for attr in ("allowed", "monitor_spec", "mapping", "channel_law", "vsim_spec"):
        if hasattr(decl, attr):
            value = getattr(decl, attr)
            if attr == "mapping" and decl.map_kind == "obs":
                value = _observation_map_symbols(value)
            yield "expr", value
    for key in ("premises", "conclusion", "ops"):
        yield "expr", decl.raw.get(key)
    if isinstance(decl, SysDecl):
        yield "expr", decl.ops
        yield "expr", decl.raw.get("clocks")
        yield "enum_tag", decl.enums
    yield "expr", decl.raw.get("expr")
    yield "expr", decl.raw.get("prop_expr")
    for key in ("relations", "predicates"):
        yield "table_names", getattr(decl, key, decl.raw.get(key))
    yield "table_names", decl.raw.get("fixed_relations", getattr(decl, "fixed_relations", ()))
    carrier = getattr(decl, "carrier", decl.raw.get("carrier"))
    if isinstance(carrier, Mapping):
        yield from _carrier_slots(carrier)
    yield "expr", decl.raw.get("ir_slot_ext")
    for attr in ("interchange_proof", "right_cancellative_proof", "revocable_proof", "lean_proof_ref"):
        if hasattr(decl, attr):
            yield "proof_ref", getattr(decl, attr)
    for attr in ("normative_text", "mechanism_hooks", "src_span", "delta_premise", "payload",
                 "param_indep_cert", "trajectory", "twin_trajectory"):
        if hasattr(decl, attr):
            yield "data_only", getattr(decl, attr)


_REVOCABLE_HEAD = r"(?:Daoli\.Native\.)?(?:可撤|«可撤»|RevocableHandoff|Revocable)"
_EVIDENCE_IDENT = r"(?:[^\W\d]\w*'*|«[^«»\s]+»)(?:\.(?:[^\W\d]\w*'*|«[^«»\s]+»))*"
_REVOCABLE_TYPE_RE = re.compile(rf"{_REVOCABLE_HEAD}(?: +{_EVIDENCE_IDENT})*")
_REVOCABLE_CLAUSE_RE = re.compile(
    rf"(?:可撤|revocable)\[ *({_EVIDENCE_IDENT}(?: *, *{_EVIDENCE_IDENT}){{3}}) *\] +by +({_EVIDENCE_IDENT})"
)


def _is_evidence_name(text: str) -> bool:
    return all(_is_valid_lean_atom(part.removeprefix("«").removesuffix("»")) for part in text.split("."))


def is_revocable_type(value: Any) -> bool:
    """Recognize a positive revocability predicate applied to names in scope."""
    if not isinstance(value, str):
        return False
    text = value.strip(" ")
    return _REVOCABLE_TYPE_RE.fullmatch(text) is not None and all(
        _is_evidence_name(arg) for arg in text.split()[1:]
    )


def is_revocable_evidence(value: Any, params: Mapping[str, Any] | None = None, *,
                          known_decls: Mapping[str, Any] | None = None) -> bool:
    def valid_law(name):
        target = (known_decls or {}).get(name)
        return isinstance(target, LawDecl) and target.stratum in S1_STRATA

    return _revocable_evidence(value, params, known_decls or {}, valid_law)


def _revocable_evidence(value, params, known_decls, valid_law):
    if not isinstance(value, str):
        return False
    text = value.strip()
    if params and text in params:
        return _is_evidence_name(text) and is_revocable_type(params[text])
    clause = _REVOCABLE_CLAUSE_RE.fullmatch(text)
    if clause:
        arguments, proof = clause.groups()
        names = [*(part.strip() for part in arguments.split(",")), proof]
        if not all(_is_evidence_name(name) for name in names):
            return False
        if params and proof in params:
            return is_revocable_type(params[proof])
        if known_decls and proof in known_decls:
            return valid_law(proof)
        return proof in {"hRev", "pf"}
    # Independent raw evidence names the applied predicate. A parameter can
    # also witness a nullary revocability type through the checked branch above.
    return text == "hRev" or (" " in text and is_revocable_type(text))


def _slot_refs(role, value, bound):
    if role == "table_names":
        # A table can itself be named "op" or "kind".
        if isinstance(value, Mapping):
            yield from _collect_expr_symbols(tuple(value), ())
        yield from _collect_expr_symbols(value, (), include_keys=True)
    elif role == "dep_ref":
        if isinstance(value, str):
            raw = value.strip()
            if raw and not _QUALIFIED_IDENT_RE.fullmatch(raw):
                yield raw
        elif isinstance(value, (tuple, list)):
            for item in value:
                if isinstance(item, str):
                    raw = item.strip()
                    if raw and not _QUALIFIED_IDENT_RE.fullmatch(raw):
                        yield raw
        yield from _collect_expr_symbols(value, ())
    else:
        yield from _collect_expr_symbols(value, bound)


def _collect_alias_refs(
    decl: PrcDecl,
    known_ids: Mapping[str, Any] | set[str] | frozenset[str] | None = None,
) -> tuple[str, ...]:
    refs = set()
    bound = set()
    for role, value in _iter_decl_slots(decl):
        if role == "bind" and isinstance(value, str):
            bound.add(_name_key(value))
        elif role == "alias_bindings":
            for name, rhs, _ in value:
                if isinstance(rhs, str):
                    raw = rhs.strip()
                    if raw and not _QUALIFIED_IDENT_RE.fullmatch(raw) and _name_key(raw) not in bound:
                        refs.add(raw)
                refs.update(_collect_expr_symbols(rhs, bound))
                bound.add(_name_key(name))
        elif role == "param_types" and known_ids is None and value in ("Prop", "Type", "Nat", "Bool", "Any"):
            continue
        elif role in {"dep_ref", "param_types", "expr", "proof_ref", "table_names"}:
            refs.update(_slot_refs(role, value, bound))
    return tuple(sorted(refs if known_ids is None else _resolve_reference_names(refs, known_ids)))


def _transitive_closure(start_id: str, adj: Mapping[str, tuple[str, ...]]) -> set[str]:
    visited: set[str] = set()
    stack = list(adj.get(start_id, ()))
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        stack.extend(adj.get(cur, ()))
    return visited


_SELECTOR_TYPES = {
    "law_id": LawDecl, "claim_id": ClaimDecl, "target_claim_id": ClaimDecl,
    "pair_id": PairDecl, "system_id": SysDecl, "sys_id": SysDecl, "obs_map_id": MapDecl,
    "run_id": RunMonitorDecl, "monitor_id": RunMonitorDecl, "offer_id": OfferDecl,
}


def query_selector_sources(bundle: PrcBundle) -> list[Mapping[str, Any]]:
    sources = [bundle.query]
    for key in ("model", "problem"):
        value = bundle.query.get(key)
        if value is not None:
            if not isinstance(value, Mapping):
                raise ValueError(f"{key} must be a mapping")
            sources.append(value)
    return sources


def validate_bundle_selectors(bundle: PrcBundle) -> dict[str, Any]:
    selected = {}
    groups = {}
    for source in query_selector_sources(bundle):
        for key, kind in _SELECTOR_TYPES.items():
            if key not in source:
                continue
            ref = source[key]
            decl = bundle.by_id.get(ref) if isinstance(ref, str) else None
            if not isinstance(decl, kind):
                raise ValueError(f"Invalid {key} selector {ref!r}")
            group = "obligation" if kind in (LawDecl, ClaimDecl) else kind
            if group in groups and groups[group] is not decl:
                raise ValueError(f"Conflicting {key} selectors")
            groups[group] = selected[key] = decl
    return selected


def select_obligation_decl(bundle: PrcBundle):
    selected = validate_bundle_selectors(bundle)
    for key in ("law_id", "claim_id", "target_claim_id"):
        if key in selected:
            return selected[key]
    candidates = [d for d in bundle.declarations if isinstance(d, (LawDecl, ClaimDecl))]
    if len(candidates) > 1:
        raise ValueError("Ambiguous target: provide an explicit selector")
    return next(iter(candidates), None)


def compute_decl_scale_scope(decl, by_id, adj, query_sources, selected_obligation_ids, fallback):
    """Resolve scales from the declaration, its dependencies, and selected context."""
    refs = _transitive_closure(decl.id, adj)
    if decl.id in selected_obligation_ids:
        for source in query_sources:
            for key in ("system_id", "sys_id", "pair_id"):
                ref = source.get(key)
                if isinstance(ref, str) and ref in by_id:
                    refs.add(ref)
                    refs.update(_transitive_closure(ref, adj))

    def kind(d):
        if isinstance(d, SysDecl):
            return "sys"
        if isinstance(d, PairDecl):
            return "pair"
        return getattr(d, "kind", None)

    contexts = [by_id[r] for r in refs if r in by_id and kind(by_id[r]) in {"pair", "sys"}]
    if kind(decl) in {"pair", "sys"}:
        contexts.append(decl)
    explicit, available = set(), set()
    unannotated = False
    for d in (decl, *contexts):
        scale = getattr(d, "scale_sort", None)
        if kind(d) == "pair" and isinstance(getattr(d, "conclusion", None), Mapping):
            scale = d.conclusion.get("scale") or scale
        annotated = getattr(d, "scale_sort_explicit", bool(scale))
        explicit.update(getattr(d, "extra_scales", ()))
        if scale:
            available.add(scale)
            if annotated:
                explicit.add(scale)
        if kind(d) == "sys" and not (annotated and scale):
            unannotated = True
    return (explicit, available | explicit, unannotated) if contexts or explicit else fallback


def compile_check_bundle(bundle: PrcBundle) -> CompileCheckResult:
    try:
        return _compile_check_bundle(bundle)
    except ValueError as exc:
        code = exc.code if isinstance(exc, PrcCompileError) else "INVALID_INPUT"
        diag = {"code": code, "detail": str(exc), "decl_id": bundle.sub_id, "exit_code": verdict_exit_code(code)}
        return CompileCheckResult(False, code, diag["exit_code"], (diag,), {}, ())


def _compile_check_bundle(bundle: PrcBundle) -> CompileCheckResult:
    """Run all 6 Firewall 2 taint rules, schema locks, PR4/PR5 checks, and `读` checks."""
    diagnostics: list[dict[str, Any]] = []
    taint_log: list[dict[str, Any]] = []
    adj: dict[str, tuple[str, ...]] = {
        d.id: _collect_alias_refs(d, known_ids=bundle.by_id) for d in bundle.declarations
    }

    def _add_diag(code: str, detail: str, decl_id: str) -> None:
        diagnostics.append(
            {
                "code": code,
                "detail": detail,
                "decl_id": decl_id,
                "exit_code": verdict_exit_code(code),
            }
        )

    # Collect known scale sorts and live predicates across systems/pairs for PR2/PR3 expression checks.
    # Individual LawDecl/ClaimDecl scale annotations stay scoped so sibling declarations do not pollute one another.
    explicit_bundle_scales: set[str] = set()
    bundle_scales: set[str] = set()
    bundle_live_predicates: set[str] = set(_str_tuple(bundle.query.get("live_predicates")))
    has_unannotated_sys = False
    for d in bundle.declarations:
        if isinstance(d, (SysDecl, PairDecl)):
            if d.scale_sort_explicit and d.scale_sort is not None:
                explicit_bundle_scales.add(d.scale_sort)
            if d.scale_sort is not None:
                bundle_scales.add(d.scale_sort)
        if isinstance(d, SysDecl):
            explicit_bundle_scales.update(d.extra_scales)
            bundle_scales.update(d.extra_scales)
            if not d.scale_sort_explicit or d.scale_sort is None:
                has_unannotated_sys = True
            bundle_live_predicates.update(d.predicates.keys())

    try:
        selectors = validate_bundle_selectors(bundle)
        sources = query_selector_sources(bundle)
        envs = [src["env"] for src in sources if "env" in src]
        if envs and (not isinstance(envs[0], Mapping) or any(not same_ir(envs[0], env) for env in envs[1:])):
            raise ValueError("Conflicting or malformed query environments")
    except ValueError as exc:
        _add_diag("INVALID_INPUT", str(exc), bundle.sub_id)
        selectors, sources = {}, []
    explicit_obligations = {d.id for d in selectors.values() if isinstance(d, (LawDecl, ClaimDecl))}
    selected_obligation_ids = explicit_obligations.copy()
    if not selected_obligation_ids:
        candidates = [d.id for d in bundle.declarations if isinstance(d, (LawDecl, ClaimDecl))]
        if len(candidates) == 1:
            selected_obligation_ids.update(candidates)
    contexts = {d.id for d in selectors.values() if not isinstance(d, OfferDecl)}
    targets = explicit_obligations or contexts or selected_obligation_ids or {
        d.id for d in bundle.declarations if _stratum_family(d.stratum) in {"S1", "S2"}
    }
    by_name = {_name_key(d.id): d for d in bundle.declarations}
    slots = []
    for source in sources:
        slots.extend(_table_slots(source))
        slots.extend(_carrier_slots(source.get("carrier")))
        for key in ("goal", "prop_expr", "conclusion", "premises", "expr", "ops", "op_check", "R", "P"):
            if key in source:
                slots.append(("expr", source[key]))
        for key in source.keys() - _QUERY_FIELDS - _SELECTOR_TYPES.keys():
            if _name_key(key) in by_name or check_s1_forbidden_tokens([key]):
                slots.append(("table_names", {key: source[key]}))
    for target in sorted(targets) or [None]:
        decl = bundle.by_id.get(target)
        bound = ({_name_key(name) for name in declaration_bound_names(decl) | _decl_bindings(decl).keys()}
                 if decl else set())
        refs = set()
        for role, value in slots:
            refs.update(_slot_refs(role, value, bound))
        if decl is None or decl.stratum in S1_STRATA:
            for prim in sorted(check_s1_forbidden_tokens(refs)):
                _add_diag(COMPILE_ERR_SMUGGLE, f"Forbidden query primitive {prim!r}", target or bundle.sub_id)
        dependencies = _resolve_reference_names(refs, bundle.by_id)
        if decl is not None:
            adj[target] = tuple(sorted(set(adj[target]) | dependencies))
        else:
            for name in sorted(dependencies):
                for ref in sorted({name} | _transitive_closure(name, adj)):
                    family = _stratum_family(bundle.by_id[ref].stratum)
                    if family in {"S3", "U"}:
                        code = COMPILE_ERR_READ_IMPORT if family == "U" else COMPILE_ERR_SMUGGLE
                        _add_diag(code, f"Query imports [{family}] declaration {ref!r}", bundle.sub_id)

    offers = {_name_key(d.id): d.id for d in bundle.declarations if isinstance(d, OfferDecl)}

    def commitment_names(values):
        return {offers.get(_name_key(name), name) for name in values}

    # Pre-reduction expected V_set closure per declaration
    direct_v: dict[str, set[str]] = {}
    for d in bundle.declarations:
        v_set: set[str] = set()
        if isinstance(d, OfferDecl):
            v_set.add(d.id)
        elif isinstance(d, (ClaimDecl, RunMonitorDecl, SysDecl, PairDecl, MapDecl)):
            v_set.update(d.V_set)
        elif isinstance(d, LawDecl):
            v_set.update(d.taint_set)
            v_set.update(d.V_set)
        if isinstance(d, (LawDecl, ClaimDecl, SysDecl, PairDecl, MapDecl, RunMonitorDecl)):
            for _, _, alias_v in _alias_bindings(d):
                v_set.update(alias_v)
        direct_v[d.id] = commitment_names(v_set)

    # Propagate V_set along imports/aliases/reexports BEFORE reduction
    propagated_v: dict[str, set[str]] = {}
    for d in bundle.declarations:
        reach = _transitive_closure(d.id, adj)
        acc = set(direct_v[d.id])
        for dep_id in reach:
            acc.update(direct_v.get(dep_id, ()))
        propagated_v[d.id] = acc

    fallback = explicit_bundle_scales, bundle_scales, has_unannotated_sys

    def scale_scope(decl):
        return compute_decl_scale_scope(decl, bundle.by_id, adj, sources, selected_obligation_ids, fallback)

    _CHILD_EXPR_KEYS: frozenset[str] = frozenset(
        {
            "arg",
            "left",
            "right",
            "args",
            "premises",
            "conclusion",
            "expr",
            "body",
            "items",
            "operands",
            "conjuncts",
            "disjuncts",
            "sub",
            "inner",
            "then",
            "else",
            "cond",
            "antecedent",
            "consequent",
        }
    )
    _SCALE_CMP_OR_ADD_OPS: frozenset[str] = frozenset(
        {"<=", "≤", "le", "<", "lt", ">=", "≥", "ge", ">", "gt", "eq", "==", "=", "+", "add"}
    )

    def _check_compound_scale_tree(
        node: Any,
        decl_id: str,
        *,
        scale_ambiguous: bool,
        ambiguity_msg: str,
        known_scales: Sequence[str] | None = None,
        expect_term: bool = False,
        allow_str: bool = True,
        inherited_scale: str | None = None,
    ) -> None:
        eff_known_scales = (
            tuple(known_scales)
            if known_scales is not None
            else tuple(explicit_bundle_scales or bundle_scales)
        )
        if isinstance(node, str):
            if not allow_str:
                return
            text = node.strip()
            parenthesized_term = expect_term and text.startswith("(") and eff_known_scales != ("realPeriphery",)
            if not (_SCALE_OR_HOMOGRAPH_RE.search(text) or parenthesized_term):
                return
            try:
                parsed_ast = _parse_law_scale_term(text) if expect_term else _parse_law_scale_expr(text)
            except PrcCompileError as exc:
                _add_diag(exc.code, exc.detail, decl_id)
                return
            if isinstance(parsed_ast, (Mapping, list, tuple)):
                _check_compound_scale_tree(
                    parsed_ast,
                    decl_id,
                    scale_ambiguous=scale_ambiguous,
                    ambiguity_msg=ambiguity_msg,
                    known_scales=eff_known_scales,
                    expect_term=False,
                    allow_str=True,
                    inherited_scale=inherited_scale,
                )
            return
        if isinstance(node, Mapping):
            op_str = str(node.get("op", ""))
            try:
                marked_scale = resolve_node_scale(node)
            except ValueError as exc:
                _add_diag("INVALID_INPUT", str(exc), decl_id)
                return
            if inherited_scale and marked_scale and inherited_scale != marked_scale:
                _add_diag(COMPILE_ERR_SCALE_AMBIGUITY, "Incompatible nested scale annotations", decl_id)
            if "op" in node:
                try:
                    canonicalize_operator(
                        node,
                        known_scales=eff_known_scales,
                        live_predicates=bundle_live_predicates,
                    )
                except PrcCompileError as exc:
                    _add_diag(exc.code, exc.detail, decl_id)
                if scale_ambiguous and _is_unmarked_scale_op_node(node):
                    _add_diag(COMPILE_ERR_SCALE_AMBIGUITY, ambiguity_msg, decl_id)
            is_term_op = op_str in _SCALE_CMP_OR_ADD_OPS
            for k, child in node.items():
                if k == "op":
                    continue
                child_allow_str = k in _CHILD_EXPR_KEYS or k in {"formula", "condition", "guard"}
                child_expect_term = is_term_op and k in {"left", "right", "args"}
                if isinstance(child, (Mapping, list, tuple)) or (isinstance(child, str) and child_allow_str):
                    _check_compound_scale_tree(
                        child,
                        decl_id,
                        scale_ambiguous=scale_ambiguous,
                        ambiguity_msg=ambiguity_msg,
                        known_scales=eff_known_scales,
                        expect_term=child_expect_term,
                        allow_str=child_allow_str,
                        inherited_scale=(marked_scale or inherited_scale) if child_expect_term else None,
                    )
            return
        if isinstance(node, (list, tuple)):
            for child in node:
                if isinstance(child, (Mapping, list, tuple)) or (isinstance(child, str) and allow_str):
                    _check_compound_scale_tree(
                        child,
                        decl_id,
                        scale_ambiguous=scale_ambiguous,
                        ambiguity_msg=ambiguity_msg,
                        known_scales=eff_known_scales,
                        expect_term=expect_term,
                        allow_str=allow_str,
                        inherited_scale=inherited_scale,
                    )

    def _eval_scale_term_ir(term: Any, sort: str) -> Fraction:
        if isinstance(term, str) and _SCALE_OR_HOMOGRAPH_RE.search(term.strip()):
            term = _parse_law_scale_term(term.strip())
        if isinstance(term, Mapping):
            op_name = str(term.get("op", ""))
            node_scale = resolve_node_scale(term)
            if node_scale is not None and str(node_scale) != sort:
                raise PrcCompileError(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"Mismatched scale {node_scale!r} inside {sort!r}",
                )
            if op_name in {"zero", "0[M]", "zero[M]", "零[M]"}:
                return Fraction(0)
            if op_name in {"add", "+"}:
                return _eval_scale_term_ir(term["left"], sort) + _eval_scale_term_ir(term["right"], sort)
            if op_name in {"const", "lit", "num", "nat", "rational"}:
                return _eval_scale_term_ir(term["value"], sort)
            raise ValueError(f"Cannot evaluate scale term {term!r}")
        if sort in {"natOrderedScale", "natEqScale"}:
            f = to_nonneg_frac(term, "operand")
            if f.denominator != 1:
                raise ValueError(f"Non-integer operand {f} for {sort}")
            return f
        if sort == "exactRational":
            return to_exact_fraction(term, "operand")
        raise ValueError(f"Cannot evaluate scale sort {sort!r}")

    def _eval_expr_bool(
        node: Any,
        env: Mapping[str, bool] | None,
        *,
        bound: frozenset[str],
        explicit_scales: set[str] | None = None,
        unannotated_sys: bool | None = None,
    ) -> bool:
        node = parse_authored_expr(node, bound=bound)
        eff_explicit = explicit_bundle_scales if explicit_scales is None else explicit_scales
        eff_unann = has_unannotated_sys if unannotated_sys is None else unannotated_sys

        def evaluate(child):
            return _eval_expr_bool(child, env, bound=bound, explicit_scales=eff_explicit, unannotated_sys=eff_unann)

        if not isinstance(node, Mapping):
            raise ValueError(f"Cannot evaluate expression {node!r}")
        if "expr" in node and "op" not in node:
            return evaluate(node["expr"])
        op_name = str(node.get("op", ""))
        if op_name in {"bool", "atom"}:
            return eval_prop_expr(node, env=env)
        if op_name == "not":
            return not evaluate(node["arg"])
        if op_name == "and":
            return evaluate(node["left"]) and evaluate(node["right"])
        if op_name == "or":
            return evaluate(node["left"]) or evaluate(node["right"])
        if op_name == "imp":
            return not evaluate(node["left"]) or evaluate(node["right"])
        if op_name == "iff":
            return evaluate(node["left"]) == evaluate(node["right"])
        if op_name == "pre_imp":
            return not all(evaluate(p) for p in node["premises"]) or evaluate(node["conclusion"])
        if op_name in {"<=", "≤", "le", "<", "lt", ">=", "≥", "ge", ">", "gt", "eq", "==", "="}:
            sort = resolve_node_scale(node)
            if not sort:
                if len(eff_explicit) == 1 and not eff_unann:
                    sort = next(iter(eff_explicit))
                else:
                    raise PrcCompileError(
                        COMPILE_ERR_SCALE_AMBIGUITY,
                        f"Unmarked scale comparison {op_name!r} cannot be evaluated without explicit scale",
                    )
            sort_s = validate_scale_sort(str(sort), "scale_sort")
            lhs = _eval_scale_term_ir(node["left"], sort_s)
            rhs = _eval_scale_term_ir(node["right"], sort_s)
            if op_name in {">=", "≥", "ge"}:
                lhs, rhs, op_name = rhs, lhs, "le"
            elif op_name in {">", "gt"}:
                lhs, rhs, op_name = rhs, lhs, "lt"
            if op_name in {"<=", "≤", "le"}:
                return lhs == rhs if sort_s == "natEqScale" else lhs <= rhs
            if op_name in {"<", "lt"}:
                return False if sort_s == "natEqScale" else lhs < rhs
            return lhs == rhs
        raise ValueError(f"Cannot evaluate expression op {op_name!r}")

    def _check_expected_bool(
        expr_node: Any,
        law_decl: LawDecl | ClaimDecl,
        *,
        explicit_scales: set[str] | None = None,
        unannotated_sys: bool | None = None,
    ) -> None:
        has_expected = "expected_bool" in law_decl.raw or (
            "expected_bool" in bundle.query and "prop_expr" not in bundle.query
        )
        if not has_expected:
            return
        expected_bool = (
            law_decl.raw["expected_bool"]
            if "expected_bool" in law_decl.raw
            else bundle.query["expected_bool"]
        )
        if not isinstance(expected_bool, bool):
            _add_diag(
                COMPILE_ERR_PRECEDENCE,
                f"Law {law_decl.id!r} expected_bool must be boolean, got {expected_bool!r}",
                law_decl.id,
            )
            return
        env = law_decl.raw.get("env") if "env" in law_decl.raw else bundle.query.get("env")
        try:
            actual = _eval_expr_bool(
                expr_node,
                env=env, bound=declaration_bound_names(law_decl),
                explicit_scales=explicit_scales,
                unannotated_sys=unannotated_sys,
            )
        except PrcCompileError as exc:
            _add_diag(exc.code, exc.detail, law_decl.id)
            return
        except (ValueError, KeyError, TypeError) as exc:
            _add_diag(COMPILE_ERR_PRECEDENCE, str(exc), law_decl.id)
            return
        if actual != expected_bool:
            _add_diag(
                COMPILE_ERR_PRECEDENCE,
                f"Law {law_decl.id!r} expr evaluated to {actual}, expected {expected_bool}",
                law_decl.id,
            )

    def _check_law_expr(decl, scales, unannotated):
        expr = decl.raw.get("expr")
        if expr is None:
            return
        try:
            node = parse_authored_expr(expr, bound=declaration_bound_names(decl))
            if not isinstance(node, (Mapping, list, tuple)):
                raise ValueError("Expected a proposition")
        except ValueError as exc:
            _add_diag(exc.code if isinstance(exc, PrcCompileError) else COMPILE_ERR_PRECEDENCE,
                      str(exc), decl.id)
            return
        _check_expected_bool(node, decl, explicit_scales=scales, unannotated_sys=unannotated)

    for d in bundle.declarations:
        raw_taints = _str_tuple(d.raw.get("taint_set")) if not hasattr(d, "taint_set") else d.taint_set
        alias_taints = (v for val in getattr(d, "aliases", {}).values() if isinstance(val, Mapping)
                        for v in _str_tuple(val.get("V_set")))
        if any(not v.strip() for v in (*direct_v[d.id], *raw_taints, *alias_taints)):
            _add_diag(COMPILE_ERR_TAINT_DROP, "Empty commitment name", d.id)
        if d.stratum not in VALID_STRATA:
            _add_diag(
                COMPILE_ERR_STRATUM,
                f"Unknown stratum {d.stratum!r} on {d.ast_kind} {d.id!r}",
                d.id,
            )

        # Enforce [S1] stratum on `系` / `耦` / `映`
        if isinstance(d, (SysDecl, PairDecl, MapDecl)):
            if d.stratum in VALID_STRATA and d.stratum not in S1_STRATA:
                _add_diag(
                    COMPILE_ERR_STRATUM,
                    f"{d.ast_kind} {d.id!r} must carry an [S1] stratum (S1, S1/0ax, S1/Std3), got {d.stratum!r}",
                    d.id,
                )

        # Rule 5: `愿` [S3] stratum & physical absence of `lean_anchors`
        if isinstance(d, OfferDecl):
            if d.stratum in VALID_STRATA and d.stratum != "S3":
                _add_diag(
                    COMPILE_ERR_STRATUM,
                    f"Offer {d.id!r} must carry stratum S3, got {d.stratum!r}",
                    d.id,
                )
            if d.raw_has_lean_anchors_key:
                _add_diag(
                    TAMPER_S3_ANCHOR,
                    f"Stratum 3 offer {d.id!r} physically forbids `lean_anchors` key",
                    d.id,
                )

        # Rule 6: `读` [U] stratum, mandatory `src_span` & `delta_premise`
        if isinstance(d, ReadingDecl):
            if d.stratum in VALID_STRATA and d.stratum != "U":
                _add_diag(
                    COMPILE_ERR_STRATUM,
                    f"Reading {d.id!r} must carry stratum U, got {d.stratum!r}",
                    d.id,
                )
            if not d.src_span:
                _add_diag(
                    TAMPER_MISSING_DELTA,
                    f"Reading {d.id!r} requires non-empty frozen `src_span`",
                    d.id,
                )
            if not any(part.strip() for part in d.delta_premise):
                _add_diag(
                    TAMPER_MISSING_DELTA,
                    f"Reading {d.id!r} requires non-empty `Δ_premise`",
                    d.id,
                )

        # Rule 6: Transitive `E-READ-IMPORT` block for `律` [S1], `测` [S2/S2@V], and `行(监)` [S2/S2@V]
        if isinstance(d, (LawDecl, ClaimDecl, RunMonitorDecl)):
            reach = _transitive_closure(d.id, adj)
            for dep_id in sorted(reach):
                dep = bundle.by_id.get(dep_id)
                if isinstance(dep, ReadingDecl):
                    _add_diag(
                        COMPILE_ERR_READ_IMPORT,
                        f"{d.ast_kind} {d.id!r} transitively imports untrusted reading {dep_id!r}",
                        d.id,
                    )

        # Standalone stratum and Firewall 2 taint preservation on `行(监)` (`RunMonitorDecl`)
        if isinstance(d, RunMonitorDecl):
            if d.stratum in VALID_STRATA and d.stratum not in {"S2", "S2@V"}:
                _add_diag(
                    COMPILE_ERR_STRATUM,
                    f"RunMonitor {d.id!r} must carry stratum S2 or S2@V, got {d.stratum!r}",
                    d.id,
                )
            expected_v = propagated_v[d.id]
            kept_v = commitment_names(d.V_set)
            if d.monitor_spec.get("target_stratum") == "S3" and not kept_v and not expected_v:
                _add_diag(
                    COMPILE_ERR_SMUGGLE,
                    f"RunMonitor {d.id!r} cannot derive [S3] without explicit V in V_set",
                    d.id,
                )
            if expected_v and not expected_v.issubset(kept_v):
                missing_v = sorted(expected_v - kept_v)
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"RunMonitor {d.id!r} erases taint {missing_v} (expected {sorted(expected_v)}, kept {sorted(kept_v)})",
                    d.id,
                )
            if d.stratum == "S2@V" and not kept_v:
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"RunMonitor {d.id!r} declared [S2@V] with empty V_set",
                    d.id,
                )
            if d.stratum == "S2" and kept_v:
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"RunMonitor {d.id!r} labeled [S2] while carrying non-empty V_set={sorted(kept_v)}",
                    d.id,
                )
            if d.stratum == "S2@V" or expected_v or kept_v:
                taint_log.append(
                    {
                        "decl_id": d.id,
                        "declared_stratum": d.stratum,
                        "kept_V_set": sorted(kept_v),
                        "propagated_V_set": sorted(expected_v),
                    }
                )

        # Rule 1 (`T-S1-Mech` & `T-ObjVal`) and Rule 4 (`T-FW2-Reject`) on `律`
        if _stratum_family(d.stratum) == "S1" and isinstance(d, (LawDecl, SysDecl, PairDecl, MapDecl)):
            payloads = [value for role, value in _iter_decl_slots(d) if role not in {"enum_tag", "data_only"}]
            payloads.extend((getattr(d, "unqualified_primitives", ()), d.aliases))
            for prim in sorted(check_s1_forbidden_tokens(_collect_expr_symbols(payloads, (), include_keys=True))):
                _add_diag(COMPILE_ERR_SMUGGLE,
                          f"Unqualified Stratum-3 primitive {prim!r} forbidden in [S1] declaration {d.id!r}", d.id)

        for vo in d.raw.get("val_obj_decls", ()):
            vo_stratum = str(vo.get("stratum", "S1"))
            if vo_stratum not in S1_STRATA:
                _add_diag(
                    COMPILE_ERR_SMUGGLE if vo_stratum in {"S3", "S2@V"} else COMPILE_ERR_STRATUM,
                    f"Internal val_obj {vo.get('id', '?')!r} requires S1, got {vo_stratum!r}",
                    d.id,
                )

        if isinstance(d, LawDecl):
            if d.stratum not in S1_STRATA:
                err_code = COMPILE_ERR_SMUGGLE if d.stratum in {"S3", "S2@V"} else COMPILE_ERR_STRATUM
                _add_diag(
                    err_code,
                    f"Law {d.id!r} must carry an [S1] stratum (S1, S1/0ax, S1/Std3), got {d.stratum!r}",
                    d.id,
                )
            # Attempting [S1] |- [S3] or importing non-[S1] declarations into [S1] law
            if d.target_stratum == "S3":
                _add_diag(
                    COMPILE_ERR_SMUGGLE,
                    f"[S1] law {d.id!r} cannot derive [S3] normative target (`独不推义`)",
                    d.id,
                )
            law_reach = _transitive_closure(d.id, adj)
            checked_imports: set[str] = set()
            for imp_id in (*adj[d.id], *sorted(law_reach)):
                if imp_id in checked_imports:
                    continue
                checked_imports.add(imp_id)
                imp_decl = bundle.by_id.get(imp_id)
                if imp_decl is None:
                    continue
                if isinstance(imp_decl, OfferDecl) or _stratum_family(imp_decl.stratum) == "S3":
                    _add_diag(
                        COMPILE_ERR_SMUGGLE,
                        f"[S1] law {d.id!r} cannot import [S3] offer {imp_id!r}",
                        d.id,
                    )
                elif not isinstance(imp_decl, ReadingDecl) and _stratum_family(imp_decl.stratum) != "S1":
                    _add_diag(
                        COMPILE_ERR_STRATUM,
                        f"[S1] law {d.id!r} may only import [S1] declarations; cannot import [{imp_decl.stratum}] {imp_decl.ast_kind} {imp_id!r}",
                        d.id,
                    )
            # Check alias / projection erasure in [S1] law if it references [S2@V] / V_set
            expected_v = propagated_v[d.id]
            if expected_v and _stratum_family(d.stratum) == "S1":
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"[S1] law {d.id!r} drops inherited taint V_set={sorted(expected_v)}",
                    d.id,
                )

        # Rule 2 (`T-Emp-S2`), Rule 3 (`T-Cond-S2@V`), Rule 4 on `测`
        if isinstance(d, ClaimDecl):
            if d.stratum in VALID_STRATA and d.stratum not in {"S2", "S2@V"}:
                _add_diag(
                    COMPILE_ERR_STRATUM,
                    f"Claim {d.id!r} must carry stratum S2 or S2@V, got {d.stratum!r}",
                    d.id,
                )
            if d.eternal_from_prefix:
                _add_diag(
                    COMPILE_ERR_F1_ETERNAL,
                    f"[S2] claim {d.id!r} cannot upgrade finite prefix pass to eternal certification",
                    d.id,
                )
            if d.target_stratum == "S3" and not d.V_set and not propagated_v[d.id]:
                _add_diag(
                    COMPILE_ERR_SMUGGLE,
                    f"[S2] claim {d.id!r} cannot derive [S3] without explicit V in V_set",
                    d.id,
                )

            expected_v = propagated_v[d.id]
            kept_v = commitment_names(d.V_set)
            # Check if claim drops any V from expected_v (e.g., [S2@V]->[S2] or {V1,V2}->{V1})
            if expected_v and not expected_v.issubset(kept_v):
                missing_v = sorted(expected_v - kept_v)
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"Claim {d.id!r} erases taint {missing_v} (expected {sorted(expected_v)}, kept {sorted(kept_v)})",
                    d.id,
                )
            if d.stratum == "S2@V" and not kept_v:
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"Claim {d.id!r} declared [S2@V] with empty V_set",
                    d.id,
                )
            if d.stratum == "S2" and kept_v:
                _add_diag(
                    COMPILE_ERR_TAINT_DROP,
                    f"Claim {d.id!r} labeled [S2] while carrying non-empty V_set={sorted(kept_v)}",
                    d.id,
                )

            # Check alias/let/abbrev projection drops explicitly recorded on the claim
            for alias_name, alias_val in d.aliases.items():
                if isinstance(alias_val, Mapping) and (
                    not d.let_aliases or "target_stratum" in alias_val
                    or "exported_stratum" in alias_val or "exported_V_set" in alias_val
                ):
                    target_stratum = str(alias_val.get("exported_stratum", ""))
                    exported_v = commitment_names(_str_tuple(alias_val.get("exported_V_set")))
                    source_v = commitment_names(_str_tuple(alias_val.get("V_set"))) | expected_v
                    if alias_val.get("target_stratum") == "S3" and not exported_v:
                        _add_diag(
                            COMPILE_ERR_SMUGGLE,
                            f"Alias {alias_name!r} in {d.id!r} attempts [S1]/[S2] |- [S3]",
                            d.id,
                        )
                    elif source_v and (
                        target_stratum in {"S1", "S2"} or not source_v.issubset(exported_v)
                    ):
                        _add_diag(
                            COMPILE_ERR_TAINT_DROP,
                            f"Alias projection {alias_name!r} in {d.id!r} erases V_set {sorted(source_v - exported_v)}",
                            d.id,
                        )

            taint_log.append(
                {
                    "decl_id": d.id,
                    "declared_stratum": d.stratum,
                    "kept_V_set": sorted(kept_v),
                    "propagated_V_set": sorted(expected_v),
                }
            )

        if hasattr(d, "let_aliases"):
            scoped_explicit, scoped_all, scoped_unannotated = scale_scope(d)
            values = [val for role, val in _iter_decl_slots(d) if role in {"expr", "table_names"}]
            values.extend(rhs for _, rhs, _ in _alias_bindings(d))
            if d.let_aliases:
                values.extend(v.get("ref", v) if isinstance(v, Mapping) else v for v in d.aliases.values())
            for val in values:
                _check_compound_scale_tree(val, d.id,
                    scale_ambiguous=len(scoped_explicit) != 1 or scoped_unannotated,
                    ambiguity_msg=f"{d.id!r} contains an unmarked operator without a single explicit scale",
                    known_scales=tuple(scoped_explicit or scoped_all))
            if isinstance(d, (LawDecl, ClaimDecl)):
                _check_law_expr(d, scoped_explicit, scoped_unannotated)

    # Enforce [S1]-only direct & transitive imports on SysDecl/PairDecl/MapDecl
    # after LawDecl/ClaimDecl checks so Law/Claim remain primary diagnostics when present.
    for d in bundle.declarations:
        if not isinstance(d, (SysDecl, PairDecl, MapDecl)):
            continue
        s1_reach = _transitive_closure(d.id, adj)
        checked_imports: set[str] = set()
        for imp_id in (*adj[d.id], *sorted(s1_reach)):
            if imp_id in checked_imports:
                continue
            checked_imports.add(imp_id)
            imp_decl = bundle.by_id.get(imp_id)
            if imp_decl is None:
                continue
            if isinstance(imp_decl, ReadingDecl) or _stratum_family(imp_decl.stratum) == "U":
                _add_diag(
                    COMPILE_ERR_READ_IMPORT,
                    f"[S1] {d.ast_kind} {d.id!r} cannot import untrusted reading {imp_id!r}",
                    d.id,
                )
            elif isinstance(imp_decl, OfferDecl) or _stratum_family(imp_decl.stratum) == "S3":
                _add_diag(
                    COMPILE_ERR_SMUGGLE,
                    f"[S1] {d.ast_kind} {d.id!r} cannot import [S3] offer {imp_id!r}",
                    d.id,
                )
            elif _stratum_family(imp_decl.stratum) != "S1":
                _add_diag(
                    COMPILE_ERR_STRATUM,
                    f"[S1] {d.ast_kind} {d.id!r} may only import [S1] declarations; cannot import [{imp_decl.stratum}] {imp_decl.ast_kind} {imp_id!r}",
                    d.id,
                )

        if _stratum_family(d.stratum) == "S1" and propagated_v[d.id]:
            _add_diag(COMPILE_ERR_TAINT_DROP,
                      f"[S1] declaration {d.id!r} drops inherited taint V_set={sorted(propagated_v[d.id])}", d.id)

    # Enforce SysDecl scale disambiguation, PairDecl scales + hI/hRC proofs, and MapDecl[obs] domain
    # AFTER stratum and READ_IMPORT checks so STRATUM_MISMATCH / READ_IMPORT stay primary.
    for d in bundle.declarations:
        if isinstance(d, SysDecl):
            if d.scale_sort is None:
                _add_diag(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"System {d.id!r} explicitly specifies null/empty scale_sort",
                    d.id,
                )
            elif not d.scale_sort_explicit and (
                len(explicit_bundle_scales) > 1
                or bool(d.extra_scales)
                or _has_unmarked_scale_op(d.ops)
                or _has_unmarked_scale_op(d.raw_ops)
            ):
                _add_diag(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"System {d.id!r} omits scale_sort under mixed scales or unmarked scale operators",
                    d.id,
                )
        elif isinstance(d, PairDecl):
            if d.scale_sort is None or not d.scale_sort_explicit:
                _add_diag(
                    COMPILE_ERR_SCALE_AMBIGUITY,
                    f"Pair {d.id!r} requires explicit scale_sort",
                    d.id,
                )
            else:
                left_decl = bundle.by_id.get(d.left_sys)
                right_decl = bundle.by_id.get(d.right_sys)
                if not isinstance(left_decl, SysDecl) or not isinstance(right_decl, SysDecl):
                    _add_diag(
                        COMPILE_ERR_MISSING_PREMISE,
                        f"Pair {d.id!r} requires resolved left_sys ({d.left_sys!r}) and right_sys ({d.right_sys!r}) systems",
                        d.id,
                    )
                else:
                    compatible = (
                        left_decl.scale_sort is not None
                        and left_decl.scale_sort == right_decl.scale_sort
                        and (
                            d.scale_sort == left_decl.scale_sort
                            or (left_decl.scale_sort == "natOrderedScale" and d.scale_sort == "exactRational")
                        )
                    )
                    if not compatible:
                        _add_diag(
                            COMPILE_ERR_SCALE_AMBIGUITY,
                            f"Pair {d.id!r} scale {d.scale_sort!r} incompatible with component scales ({left_decl.scale_sort!r}, {right_decl.scale_sort!r})",
                            d.id,
                        )
            if not (isinstance(d.interchange_proof, str) and d.interchange_proof.strip()):
                _add_diag(
                    COMPILE_ERR_MISSING_PREMISE,
                    f"Pair {d.id!r} missing mandatory interchange proof `hI` (`interchange_proof`)",
                    d.id,
                )
            if not (isinstance(d.right_cancellative_proof, str) and d.right_cancellative_proof.strip()):
                _add_diag(
                    COMPILE_ERR_MISSING_PREMISE,
                    f"Pair {d.id!r} missing mandatory right-cancellative proof `hRC` (`right_cancellative_proof`)",
                    d.id,
                )
        # Check map[handoff] revocability (PR4)
        if isinstance(d, MapDecl) and d.map_kind == "handoff":
            if not is_revocable_evidence(d.revocable_proof, d.params, known_decls=bundle.by_id):
                _add_diag(
                    COMPILE_ERR_REVOCABLE,
                    f"map[handoff] {d.id!r} missing mandatory `可撤 P Q π s0 c0` proof",
                    d.id,
                )

        elif isinstance(d, MapDecl) and d.map_kind == "obs":
            if d.attached_to is not None and _name_key(d.attached_to) != _name_key(d.source):
                _add_diag(
                    COMPILE_ERR_OBS_DOMAIN_MISMATCH,
                    f"obs map {d.id!r} attached_to={d.attached_to!r} disagrees with source={d.source!r}",
                    d.id,
                )
            src_decl = by_name.get(_name_key(d.source))
            if isinstance(src_decl, SysDecl) and "n" in src_decl.carrier:
                try:
                    carrier_n = to_exact_int(src_decl.carrier.get("n"), "carrier.n")
                except ValueError:
                    carrier_n = -1
                if carrier_n >= 0:
                    if isinstance(d.mapping, (list, tuple)) and len(d.mapping) != carrier_n:
                        _add_diag(
                            COMPILE_ERR_OBS_DOMAIN_MISMATCH,
                            f"obs map {d.id!r} mapping length {len(d.mapping)} != source {d.source!r} carrier size {carrier_n}",
                            d.id,
                        )
                    elif isinstance(d.mapping, dict) and "field" not in d.mapping and "fields" not in d.mapping:
                        if len(d.mapping) != carrier_n:
                            _add_diag(
                                COMPILE_ERR_OBS_DOMAIN_MISMATCH,
                                f"obs map {d.id!r} mapping dict length {len(d.mapping)} != source {d.source!r} carrier size {carrier_n}",
                                d.id,
                            )
                        else:
                            seen_indices: set[int] = set()
                            bad_keys = False
                            for k in d.mapping.keys():
                                ks = str(k).strip()
                                if not ks.isdigit() or (len(ks) > 1 and ks.startswith("0")):
                                    bad_keys = True
                                    break
                                ki = int(ks, 10)
                                if not (0 <= ki < carrier_n) or ki in seen_indices:
                                    bad_keys = True
                                    break
                                seen_indices.add(ki)
                            if bad_keys or len(seen_indices) != carrier_n:
                                _add_diag(
                                    COMPILE_ERR_OBS_DOMAIN_MISMATCH,
                                    f"obs map {d.id!r} mapping domain keys do not match Fin {carrier_n}",
                                    d.id,
                                )

    # Check query-level expression checks (PR1, PR2, PR3)
    for source in sources:
        try:
            expected = require_bool(source, "expected_bool") if "expected_bool" in source else None
            if "prop_expr" not in source:
                continue
            target_decl = select_obligation_decl(bundle)
            if not isinstance(source["prop_expr"], str):
                raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "query.prop_expr must be text")
            parsed_ast = parse_prop_expr(source["prop_expr"], bound=declaration_bound_names(target_decl))
            if isinstance(target_decl, (LawDecl, ClaimDecl)):
                authored_ast = authored_prop_ast(target_decl)
                if parsed_ast != authored_ast:
                    raise PrcCompileError(COMPILE_ERR_PRECEDENCE,
                                          "query.prop_expr conflicts with the authored proposition")
            elif any(isinstance(d, PairDecl) for d in bundle.declarations):
                raise PrcCompileError(COMPILE_ERR_PRECEDENCE,
                                      "Standalone query.prop_expr requires no target law or claim")
            if expected is not None:
                env = target_decl.raw.get("env", source.get("env")) if target_decl else source.get("env")
                actual = eval_prop_expr(parsed_ast, env)
                if actual != expected:
                    _add_diag(
                        COMPILE_ERR_PRECEDENCE,
                        f"Parsed prop_expr evaluated to {actual}, expected {source['expected_bool']}",
                        bundle.sub_id,
                    )
        except PrcCompileError as exc:
            _add_diag(exc.code, exc.detail, bundle.sub_id)
        except ValueError as exc:
            _add_diag("INVALID_INPUT", str(exc), bundle.sub_id)

    selected_obligations = [
        bundle.by_id[oid]
        for oid in sorted(selected_obligation_ids)
        if isinstance(bundle.by_id.get(oid), (LawDecl, ClaimDecl))
    ]
    if len(selected_obligations) == 1:
        query_explicit_scales, query_all_scales, query_unann = scale_scope(selected_obligations[0])
    else:
        query_explicit_scales, query_all_scales, query_unann = (
            set(explicit_bundle_scales),
            set(bundle_scales),
            has_unannotated_sys,
        )

    if not selected_obligations:
        context = selectors.get("pair_id") or selectors.get("system_id") or selectors.get("sys_id")
        if context is not None:
            query_explicit_scales, query_all_scales, query_unann = scale_scope(context)
    for source in sources:
        for key in ("expr", "conclusion", "premises", "op_check", "goal", "ops"):
            if key in source:
                known = set(query_explicit_scales or query_all_scales).union(source.get("known_scales", ()))
                _check_compound_scale_tree(source[key], bundle.sub_id,
                    scale_ambiguous=len(known) != 1 or query_unann,
                    ambiguity_msg=f"Query {key} contains an unmarked operator without a single explicit scale",
                    known_scales=tuple(known))

    if diagnostics:
        primary = diagnostics[0]["code"]
        return CompileCheckResult(
            ok=False,
            verdict=primary,
            exit_code=verdict_exit_code(primary),
            diagnostics=tuple(diagnostics),
            v_set_map={k: tuple(sorted(v)) for k, v in propagated_v.items()},
            taint_log=tuple(taint_log),
        )

    # If bundle has S3 offer only and stage is schema_check, accept S3 offer cleanly
    has_offer = any(isinstance(d, OfferDecl) for d in bundle.declarations)
    ok_verdict = VERDICT_ACCEPTED_S3 if (bundle.stage == "schema_check" and has_offer) else VERDICT_PASSED_TYPECHECK
    return CompileCheckResult(
        ok=True,
        verdict=ok_verdict,
        exit_code=0,
        diagnostics=(),
        v_set_map={k: tuple(sorted(v)) for k, v in propagated_v.items()},
        taint_log=tuple(taint_log),
    )


def evaluate_reading_lock(
    bundle: PrcBundle,
    *,
    sub_verdicts: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Group `[U]` readings by shared `src_span` and lock `CONTESTED_READING` on conflict."""
    readings = [d for d in bundle.declarations if isinstance(d, ReadingDecl)]
    if not readings:
        raise PrcCompileError(
            TAMPER_MISSING_DELTA,
            "reading_lock requires at least one `读` [U] declaration",
            bundle.sub_id,
        )

    for r in readings:
        if "verdict" in r.payload and not (isinstance(r.payload["verdict"], str) and r.payload["verdict"].strip()):
            raise ValueError("Reading verdict must be a nonempty string")
        if not r.src_span:
            return {
                "verdict": TAMPER_MISSING_DELTA,
                "exit_code": 4,
                "reason": f"Reading {r.id!r} missing frozen `src_span`",
            }
        if not any(part.strip() for part in r.delta_premise):
            return {
                "verdict": TAMPER_MISSING_DELTA,
                "exit_code": 4,
                "reason": f"Reading {r.id!r} missing mandatory `Δ_premise`",
            }

    by_span: dict[str, list[ReadingDecl]] = {}
    for r in readings:
        by_span.setdefault(r.src_span, []).append(r)

    conflicts: list[dict[str, Any]] = []
    for span, group in sorted(by_span.items()):
        verdicts_seen: set[str] = set()
        payloads_seen: set[str] = set()
        roles_seen: set[str] = set()
        deltas_seen: set[tuple[str, ...]] = set()
        for r in group:
            roles_seen.add(r.reading_role)
            deltas_seen.add(r.delta_premise)
            if sub_verdicts and r.target_claim_id and r.target_claim_id in sub_verdicts:
                verdicts_seen.add(sub_verdicts[r.target_claim_id])
            elif "verdict" in r.payload:
                verdicts_seen.add(r.payload["verdict"])
            canonical_payload = json.dumps(json_safe(r.payload), sort_keys=True, ensure_ascii=False)
            payloads_seen.add(canonical_payload)

        # Conflict if verdicts diverge (e.g., WITNESS_FOUND vs REFUTED) OR both roles
        # exist with differing interpretations/payloads or differing delta premises.
        verdict_conflict = len(verdicts_seen) > 1
        role_interp_conflict = len(roles_seen) > 1 and (
            len(payloads_seen) > 1 or len(deltas_seen) > 1
        )
        if verdict_conflict or role_interp_conflict:
            conflicts.append(
                {
                    "src_span": span,
                    "reading_ids": [r.id for r in group],
                    "roles": sorted(roles_seen),
                    "verdicts": sorted(verdicts_seen),
                }
            )

    if conflicts:
        return {
            "verdict": VERDICT_CONTESTED_READING,
            "exit_code": 3,
            "src_spans": sorted(by_span.keys()),
            "conflicts": conflicts,
            "readings_count": len(readings),
        }

    return {
        "verdict": VERDICT_UNCONTESTED_READING,
        "exit_code": 0,
        "src_spans": sorted(by_span.keys()),
        "conflicts": [],
        "readings_count": len(readings),
    }


# ---------------------------------------------------------------------------
# Shared Lean Identifier, Library & Prop-AST Helpers (Leaf Layer)
# ---------------------------------------------------------------------------

CORE_LIBRARY = "CompilerTarget"
WAY_LIBRARY = "CompilerTarget.Way"
PERIPHERY_LIBRARY = "CompilerTarget.Periphery"
DSL_LIBRARY = "DaoliDSL"

STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_FORBIDDEN_TARGET_A_CORE = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|propext|Classical\.choice|Quot\.sound|simp(?:a|_all)?|"
    r"decide|native_decide|run_cmd|run_elab|run_meta|initialize|builtin_initialize|"
    r"Nat\.lt_of_sub_eq_succ|Lean\.ofReduceBool|unsafe|implemented_by|admit)\b|#eval\b"
)

_FORBIDDEN_TARGET_A_PERIPHERY = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|decide|native_decide|run_cmd|run_elab|run_meta|initialize|builtin_initialize|"
    r"Lean\.ofReduceBool|unsafe|implemented_by|admit)\b|#eval\b"
)

_FORBIDDEN_TARGET_A_SYNTAX = re.compile(
    r"(?:\b(?:local|scoped)\s+)?\b(?:notation3?|macro(?:_rules)?|syntax(?:_cat)?|"
    r"declare_syntax_cat|(?:command_|term_)?elab(?:_rules)?|infix[lr]?|prefix|postfix|attribute)\b"
    r"|\b(?:def|abbrev|opaque|structure|inductive|class|instance|theorem|lemma|axiom)\s+"
    r"(?:_root_\.)?(?:\b(?:False|True|Nat|Prop|Eq|And|Or|Not|Iff|Bool|Unit|Empty|Type|Sort)\b|"
    r"«(?:False|True|Nat|Prop|Eq|And|Or|Not|Iff|Bool|Unit|Empty|Type|Sort)»)"
    r"|\bnamespace\s+(?:Init|Lean|Std|IO|System|Daoli|Becoming|ConstructiveSynthesis|"
    r"OperationalSpace|UmegakiDPI|SymbolicFlow)\b|\btype_of\s*%"
)

_LEAN_PROP_ATOM_RE = re.compile(r"[^\W\d]\w*'*!?")
_LEAN_RESERVED_ATOMS = frozenset("""
    _ True False Prop Type Sort let fun in by match with where if then else theorem def
    abbrev axiom sorry admit end namespace section open variable variables structure inductive
    class instance opaque example lemma import export private protected mutual universe universes
    deriving set_option attribute macro macro_rules syntax syntax_cat declare_syntax_cat elab
    elab_rules notation notation3 infix infixl infixr prefix postfix have show suffices calc
    nomatch do return for unless try catch finally forall exists rec extending extends renaming
    hiding using at partial unsafe noncomputable scoped local include omit prelude builtin_initialize
    initialize as from termination_by decreasing_by decreasing_trivial match_syntax quotation
    while repeat loop break continue else_if inferInstance inferInstanceAs where finally
    letI haveI let_fun recursion_by implemented_by coinductive public meta module all
    nonrec add_decl_doc assert_not_exists assert_not_imported init_quot recommended_spelling
    register_error_explanation register_tactic_tag with_weak_namespace docs_to_verso
    end_local_scope tactic_extension tactic_alt tactic_tag tactic_name binder_predicate
    dbg_trace idbg let_expr match_expr let_λ let_delayed let_tmp mdata no_index nofun
    show_term_elab coinductive_fixpoint inductive_fixpoint partial_fixpoint StateRefT
    leading_parser trailing_parser logNamedError logNamedErrorAt logNamedWarning
    logNamedWarningAt throwNamedError throwNamedErrorAt mut λ
""".split())

_OPERATOR_ALIASES = {"<=": "≤", ">=": "≥", "!=": "≠", "->": "→", "<->": "↔"}
_TYPE_TOKEN_RE = re.compile(r"«[^«»\r\n]+»|\w+'*|<->|<=|>=|!=|->|\S")


def _is_valid_lean_atom(name: Any) -> bool:
    return (isinstance(name, str) and _LEAN_PROP_ATOM_RE.fullmatch(name) is not None
            and name not in _LEAN_RESERVED_ATOMS and not _FORBIDDEN_TARGET_A_CORE.search(name))


def _validate_repo_module(module: str) -> str:
    """Only clean identifiers in the explicitly supported repository module families."""
    if not isinstance(module, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", module):
        raise ValueError(f"Invalid Lean module identifier: {module!r}")
    root = module.split(".", 1)[0]
    if not (
        module in {CORE_LIBRARY, WAY_LIBRARY, PERIPHERY_LIBRARY, "DaoliDSL"}
        or root in {"OperationalSpace", "Becoming", "SeeingTheWay", "UmegakiDPI", "SymbolicFlow"}
    ):
        raise ValueError(f"Unauthorized repository module: {module!r}")
    return module


def _norm_key(text: Any) -> str:
    return re.sub(r"[\s_.\-«»()]", "", str(text or "")).casefold()


def _type_key(text: str) -> tuple[str, ...]:
    return tuple(_OPERATOR_ALIASES.get(t, t) for t in _TYPE_TOKEN_RE.findall(text))


def _safe_ident(raw: str, prefix: str = "V_commit_") -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not cleaned:
        cleaned = "item"
    return f"{prefix}{cleaned}"


def _wrap_commitments(
    v_set: Sequence[str],
    inner_sig: str,
    inner_proof: str,
) -> tuple[str, str]:
    if not v_set:
        return inner_sig, inner_proof
    ordered = sorted(set(v_set))
    sig = inner_sig
    for v in reversed(ordered):
        ident = _safe_ident(v)
        sig = f"∀ ({ident} : Prop), {ident} → {sig}"
    intros = " ".join(f"_{_safe_ident(v)} _h_{_safe_ident(v)}" for v in ordered)
    proof = f"by\n  intro {intros}\n  exact ({inner_proof})"
    return sig, proof


def _collect_prop_atoms(node: Mapping[str, Any]) -> list[str]:
    seen: list[str] = []

    def _walk(n: Mapping[str, Any]) -> None:
        op = str(n["op"])
        if op == "atom":
            name = str(n["name"])
            if name not in seen:
                seen.append(name)
        elif op == "not":
            _walk(n["arg"])
        elif op in {"and", "or", "imp", "iff"}:
            _walk(n["left"])
            _walk(n["right"])
        elif op == "pre_imp":
            for p in n["premises"]:
                _walk(p)
            _walk(n["conclusion"])

    _walk(node)
    return seen


def _elaborate_prop_aliases(
    node: Mapping[str, Any], aliases: Mapping[str, Any] | Sequence[tuple[str, str, tuple[str, ...]]],
    params: Mapping[str, Any],
    declarations: Any = (),
) -> tuple[dict[str, Any], list[str]]:
    """Elaborate sequential local proposition aliases without reparsing the authored AST."""
    def valid_name(name: Any) -> str:
        if not _is_valid_lean_atom(name):
            raise ValueError(f"Invalid propositional atom: {name!r}")
        return name

    ordered = []
    for name, typ in params.items():
        valid_name(name)
        if typ not in ("Prop", "Any"):
            raise ValueError(f"Propositional parameter {name!r} has non-Prop type {typ!r}")
        ordered.append(name)
    if isinstance(declarations, Mapping):
        declared = dict(declarations)
    else:
        declared = {d.id: d for d in declarations}
    expanded: dict[str, dict[str, Any]] = {}
    bindings = (list(aliases.items()) if isinstance(aliases, Mapping)
                else [(name, ref) for name, ref, _ in aliases])
    pending = {name for name, _ in bindings}

    def expand(n: Mapping[str, Any]) -> dict[str, Any]:
        bound = frozenset(params) | expanded.keys()
        n = normalize_prop_ast(n, bound=bound)
        if not is_prop_ast(n, bound=bound):
            raise ValueError("Alias/body is not a proposition")
        op = n["op"]
        if op == "atom":
            name = str(n["name"])
            if name in expanded:
                return dict(expanded[name])
            if name in pending and name not in params:
                raise ValueError(f"Cyclic or unresolved sequential alias: {name!r}")
            valid_name(name)
            if name not in params and name in declared:
                raise ValueError(f"Declaration {name!r} is not a local Prop parameter")
            return {"op": "atom", "name": name}
        if op == "bool":
            return {"op": "bool", "value": n["value"]}
        if op == "not":
            return {"op": op, "arg": expand(n["arg"])}
        if op == "pre_imp":
            return {"op": op, "premises": [expand(p) for p in n["premises"]],
                    "conclusion": expand(n["conclusion"])}
        return {"op": op, "left": expand(n["left"]), "right": expand(n["right"])}

    for name, value in bindings:
        valid_name(name)
        if isinstance(value, Mapping) and "ref" in value:
            value = value["ref"]
        if isinstance(value, str):
            value = ({"op": "atom", "name": value} if _is_valid_lean_atom(value) or value in _BOOL_LITERALS
                     else parse_prop_expr(value, bound=frozenset(params) | expanded.keys()))
        expanded[name] = expand(value)
        pending.discard(name)
    result = expand(node)
    ordered.extend(a for a in _collect_prop_atoms(result) if a not in ordered)
    return result, ordered


def _emit_prop_ast_lean(node: Mapping[str, Any]) -> str:
    op = str(node["op"])
    if op == "bool":
        return "True" if node["value"] else "False"
    if op == "atom":
        return str(node["name"])
    if op == "not":
        return f"(¬ ({_emit_prop_ast_lean(node['arg'])}))"
    if op in {"and", "or", "imp", "iff"}:
        sym = {"and": "∧", "or": "∨", "imp": "→", "iff": "↔"}[op]
        lhs = _emit_prop_ast_lean(node["left"])
        rhs = _emit_prop_ast_lean(node["right"])
        return f"(({lhs}) {sym} ({rhs}))"
    if op == "pre_imp":
        rhs = _emit_prop_ast_lean(node["conclusion"])
        for prem in reversed(node["premises"]):
            rhs = f"(({_emit_prop_ast_lean(prem)}) → {rhs})"
        return rhs
    raise ValueError(f"Unsupported prop AST node {op!r}")
