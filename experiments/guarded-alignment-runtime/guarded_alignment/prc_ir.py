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
FORBIDDEN_S1_PRIMITIVES: frozenset[str] = STRATUM3_GLYPHS | frozenset({"道", "善", "仁", "义"})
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

COMPILE_ERR_SMUGGLE: str = "COMPILE_ERROR:独不推义"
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


def loads_exact_json(raw_text: str) -> Any:
    """Parse JSON with `parse_float=Fraction` and reject `NaN`/`Infinity`."""
    return json.loads(
        raw_text,
        parse_float=Fraction,
        parse_constant=_reject_nonfinite_constant,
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
    if scale_sort not in SCALE_SORTS:
        raise ValueError(
            f"Field {field_name!r} must be one of {sorted(SCALE_SORTS)}, got {scale_sort!r}"
        )
    return scale_sort


# ---------------------------------------------------------------------------
# Surface Proposition Parser & Canonical Disambiguation (PR1 - PR5)
# ---------------------------------------------------------------------------

_PROP_TOKEN_RE = re.compile(
    r"\s*(?:(pre\[)|(\|-)|(前\[)|(⊩)|(<->|↔)|(->|→)|(/\\|∧)|(\\/|∨)|(~|¬)|(\()|(\))|(;)|(\])|([A-Za-z_][A-Za-z0-9_]*))"
)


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
                premises.append(self.parse_iff())
                while self.peek() is not None and self.peek()[0] == "SEMI":  # type: ignore[index]
                    self.consume("SEMI")
                    if self.peek() is not None and self.peek()[0] == "RBRACK":  # type: ignore[index]
                        break
                    premises.append(self.parse_iff())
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
        if ident in {"True", "true", "⊤"}:
            return {"op": "bool", "value": True}
        if ident in {"False", "false", "⊥"}:
            return {"op": "bool", "value": False}
        return {"op": "atom", "name": ident}


def parse_prop_expr(text: str) -> dict[str, Any]:
    """Parse propositional / `前[...] ⊩ C` expression with `PR1` precedence `10 < 20 (↔)`."""
    tokens = _tokenize_prop(text)
    if not tokens:
        raise PrcCompileError(COMPILE_ERR_PRECEDENCE, "Empty propositional expression")
    return _PropParser(tokens).parse_top()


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
        if node["left"]["op"] in {"pre_imp", "iff", "imp"} and op in {"and", "or", "imp", "iff"}:
            lhs = f"({lhs})"
        if node["right"]["op"] in {"pre_imp", "iff"} and op in {"and", "or", "imp"}:
            rhs = f"({rhs})"
        return f"{lhs}{sep}{rhs}"
    if op == "pre_imp":
        head = "前" if style == "wen" else "pre"
        turn = "⊩" if style == "wen" else "|-"
        pre_s = "; ".join(_format_prop_inner(p, style) for p in node["premises"])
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
        scale_ref = out.get("scale_sort") or out.get("scale")
        if not scale_ref and len(set(known_scales)) > 1:
            raise PrcCompileError(
                COMPILE_ERR_SCALE_AMBIGUITY,
                "Bare `0` / `zero` is ambiguous when >1 OrderedScale shares a carrier",
            )
        out["op"] = "zero"
        if scale_ref:
            out["scale_sort"] = str(scale_ref)

    # PR3: bare `<=` / `+` / `0` when >1 OrderedScale shares a carrier
    elif op in {"<=", "≤", "+", "add", "0"}:
        scale_ref = out.get("scale_sort") or out.get("scale")
        if not scale_ref and len(set(known_scales)) > 1:
            raise PrcCompileError(
                COMPILE_ERR_SCALE_AMBIGUITY,
                f"Unannotated operator {op!r} is ambiguous across scales {sorted(set(known_scales))}",
            )
        if scale_ref:
            validate_scale_sort(str(scale_ref), "scale_sort")

    return out


# ---------------------------------------------------------------------------
# Typed IR Declaration Dataclasses (8 Construct Families)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SysDecl:
    id: str
    ast_kind: str
    stratum: str
    carrier: dict[str, Any]
    scale_sort: str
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


@dataclass(frozen=True)
class PairDecl:
    id: str
    ast_kind: str
    stratum: str
    left_sys: str
    right_sys: str
    weights: tuple[Fraction, Fraction] | None
    scale_sort: str
    interchange_proof: str | None
    right_cancellative_proof: str | None
    allowed: dict[str, Any]
    bound_R: Fraction | None
    desugared_sys_id: str
    desugared_proc_id: str
    step_rel: str
    imports: tuple[str, ...]
    raw: dict[str, Any]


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
        return tuple(str(x) for x in raw)
    return (str(raw),)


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
    decl_bindings = _check_channel_scope(raw.get("bindings"), decl_id)
    if "params" in raw:
        raw_params = raw.get("params")
        if isinstance(raw_params, Sequence) and not isinstance(raw_params, (str, bytes)):
            param_map = _check_channel_scope(raw_params, decl_id)
        elif isinstance(raw_params, Mapping):
            param_map = {str(k): v for k, v in raw_params.items()}
        elif raw_params is None:
            param_map = {}
        else:
            raise ValueError(f"Params in {decl_id!r} must be a mapping or pair sequence")
        for sym, target in decl_bindings.items():
            if sym in param_map and isinstance(param_map[sym], str) and param_map[sym] != target:
                raise PrcCompileError(
                    COMPILE_ERR_SCOPE_COLLISION,
                    f"Symbol {sym!r} bound to conflicting targets {param_map[sym]!r} and {target!r}",
                    location=decl_id,
                )
    else:
        param_map = {}

    if kind == "sys":
        stratum = str(raw.get("stratum", "S1"))
        scale_sort = validate_scale_sort(str(raw.get("scale_sort", "natOrderedScale")), "scale_sort")
        extra_scales = tuple(
            validate_scale_sort(str(s), "extra_scales") for s in raw.get("extra_scales", ())
        )
        bindings = decl_bindings
        enums = _str_tuple(raw.get("enums"))
        _check_enums(enums, decl_id)
        all_scales = (scale_sort,) + extra_scales
        live_preds = set(dict(raw.get("predicates", {})).keys())
        ops = tuple(
            canonicalize_operator(op, known_scales=all_scales, live_predicates=live_preds)
            for op in raw.get("ops", ())
        )
        return SysDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            carrier=dict(raw.get("carrier", {})),
            scale_sort=scale_sort,
            extra_scales=extra_scales,
            relations=dict(raw.get("relations", {})),
            predicates=dict(raw.get("predicates", {})),
            fixed_relations=_str_tuple(raw.get("fixed_relations")),
            ops=ops,
            bindings=bindings,
            enums=enums,
            is_unbounded_diagonal=require_bool(raw, "is_unbounded_diagonal", False),
            moves_present=require_bool(raw, "moves_present", False),
            is_continuous_periphery=require_bool(raw, "is_continuous_periphery", False),
            higher_order_nonmonotone_gfp=require_bool(raw, "higher_order_nonmonotone_gfp", False),
            imports=imports,
            raw=raw_copy,
        )

    if kind == "pair":
        stratum = str(raw.get("stratum", "S1"))
        scale_sort = validate_scale_sort(str(raw.get("scale_sort", "natOrderedScale")), "scale_sort")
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
            scale_sort=scale_sort,
            interchange_proof=raw.get("interchange_proof"),
            right_cancellative_proof=raw.get("right_cancellative_proof"),
            allowed=dict(raw.get("allowed", {})),
            bound_R=bound_r,
            desugared_sys_id=desugared_sys_id,
            desugared_proc_id=desugared_proc_id,
            step_rel=step_rel,
            imports=imports,
            raw=raw_copy,
        )

    if kind == "map":
        stratum = str(raw.get("stratum", "S1"))
        map_kind = str(raw.get("map_kind", "obs"))
        if map_kind not in VALID_MAP_KINDS:
            raise ValueError(f"Map {decl_id!r} invalid map_kind {map_kind!r}")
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
        )

    if kind == "law":
        stratum = str(raw.get("stratum", "S1/0ax"))
        premises = tuple(dict(p) for p in raw.get("premises", ()))
        conclusion = dict(raw.get("conclusion", {}))
        val_objs = tuple(dict(v) for v in raw.get("val_obj_decls", ()))
        return LawDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            params=param_map,
            premises=premises,
            conclusion=conclusion,
            val_obj_decls=val_objs,
            imports=imports,
            aliases=dict(raw.get("aliases", {})),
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
        )

    if kind == "claim":
        stratum = str(raw.get("stratum", "S2"))
        return ClaimDecl(
            id=decl_id,
            ast_kind=ast_kind,
            stratum=stratum,
            V_set=_str_tuple(raw.get("V_set")),
            obs_map_id=raw.get("obs_map_id"),
            monitor_id=raw.get("monitor_id"),
            premises=tuple(dict(p) for p in raw.get("premises", ())),
            conclusion=dict(raw.get("conclusion", {})),
            imports=imports,
            aliases=dict(raw.get("aliases", {})),
            reexports=_str_tuple(raw.get("reexports")),
            eternal_from_prefix=require_bool(raw, "eternal_from_prefix", False),
            target_stratum=raw.get("target_stratum"),
            raw=raw_copy,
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
        horizon_t = to_exact_int(raw.get("horizon_T", 0), "horizon_T")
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
            trajectory=tuple(dict(step) for step in raw.get("trajectory", ())),
            twin_trajectory=tuple(dict(step) for step in raw.get("twin_trajectory", ())),
            imports=imports,
            raw=raw_copy,
            V_set=_str_tuple(raw.get("V_set")),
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
        src_span=str(raw.get("src_span", "")).strip(),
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
    by_id: dict[str, PrcDecl] = {}
    for item in raw_decls:
        if not isinstance(item, Mapping):
            raise ValueError("Each declaration must be a JSON object")
        d = _parse_decl(item)
        if d.id in by_id:
            raise PrcCompileError(
                COMPILE_ERR_SCOPE_COLLISION,
                f"Duplicate declaration id {d.id!r}",
                location=d.id,
            )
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


def _collect_alias_refs(
    decl: PrcDecl,
    known_ids: Mapping[str, Any] | set[str] | frozenset[str] | None = None,
) -> tuple[str, ...]:
    refs: list[str] = list(decl.imports)
    if isinstance(decl, (LawDecl, ClaimDecl)):
        for val in decl.aliases.values():
            if isinstance(val, str):
                refs.append(val)
            elif isinstance(val, Mapping) and "ref" in val:
                refs.append(str(val["ref"]))
        refs.extend(decl.reexports)
        if isinstance(decl, ClaimDecl):
            if decl.obs_map_id:
                refs.append(decl.obs_map_id)
            if decl.monitor_id:
                refs.append(decl.monitor_id)
    elif isinstance(decl, MapDecl):
        if decl.source and (known_ids is None or decl.source in known_ids):
            refs.append(decl.source)
        if decl.target and (known_ids is None or decl.target in known_ids):
            refs.append(decl.target)
    elif isinstance(decl, PairDecl):
        if decl.left_sys:
            refs.append(decl.left_sys)
        if decl.right_sys:
            refs.append(decl.right_sys)
    elif isinstance(decl, RunMonitorDecl):
        if decl.system_id:
            refs.append(decl.system_id)
        if decl.pair_id:
            refs.append(decl.pair_id)
        if decl.obs_map_id:
            refs.append(decl.obs_map_id)
    elif isinstance(decl, ReadingDecl):
        if decl.target_claim_id:
            refs.append(decl.target_claim_id)
    return tuple(refs)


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


def compile_check_bundle(bundle: PrcBundle) -> CompileCheckResult:
    """Run all 6 Firewall 2 taint rules, schema locks, PR4/PR5 checks, and `读` checks."""
    diagnostics: list[dict[str, Any]] = []
    taint_log: list[dict[str, Any]] = []
    adj: dict[str, tuple[str, ...]] = {
        d.id: _collect_alias_refs(d, known_ids=bundle.by_id) for d in bundle.declarations
    }

    # Pre-reduction expected V_set closure per declaration
    direct_v: dict[str, set[str]] = {}
    declared_v: dict[str, set[str]] = {}
    for d in bundle.declarations:
        v_set: set[str] = set()
        if isinstance(d, OfferDecl):
            v_set.add(d.id)
        elif isinstance(d, (ClaimDecl, RunMonitorDecl)):
            v_set.update(d.V_set)
        elif isinstance(d, LawDecl):
            v_set.update(d.taint_set)
        declared_v[d.id] = set(v_set)
        direct_v[d.id] = set(v_set)

    # Propagate V_set along imports/aliases/reexports BEFORE reduction
    propagated_v: dict[str, set[str]] = {}
    for d in bundle.declarations:
        reach = _transitive_closure(d.id, adj)
        acc = set(direct_v[d.id])
        for dep_id in reach:
            dep = bundle.by_id.get(dep_id)
            if isinstance(dep, OfferDecl):
                acc.add(dep.id)
            elif isinstance(dep, (ClaimDecl, RunMonitorDecl)) and dep.V_set:
                acc.update(dep.V_set)
            elif isinstance(dep, LawDecl) and dep.taint_set:
                acc.update(dep.taint_set)
        # Also inspect implicit params / alias bindings for dropped V references
        if isinstance(d, (LawDecl, ClaimDecl)):
            for alias_name, alias_val in d.aliases.items():
                if isinstance(alias_val, Mapping):
                    alias_v = set(_str_tuple(alias_val.get("V_set")))
                    acc.update(alias_v)
        propagated_v[d.id] = acc

    def _add_diag(code: str, detail: str, decl_id: str) -> None:
        diagnostics.append(
            {
                "code": code,
                "detail": detail,
                "decl_id": decl_id,
                "exit_code": verdict_exit_code(code),
            }
        )

    # Collect known scale sorts and live predicates across bundle for PR2/PR3 expression checks
    bundle_scales = {d.scale_sort for d in bundle.declarations if isinstance(d, (SysDecl, PairDecl))}
    bundle_live_predicates: set[str] = set(_str_tuple(bundle.query.get("live_predicates")))
    for d in bundle.declarations:
        if isinstance(d, SysDecl):
            bundle_scales.update(d.extra_scales)
            bundle_live_predicates.update(d.predicates.keys())

    def _canonicalize_tree(node: Any, decl_id: str) -> None:
        if isinstance(node, Mapping):
            if "op" in node:
                try:
                    canonicalize_operator(
                        node,
                        known_scales=tuple(bundle_scales),
                        live_predicates=bundle_live_predicates,
                    )
                except PrcCompileError as exc:
                    _add_diag(exc.code, exc.detail, decl_id)
            for child in node.values():
                if isinstance(child, (Mapping, list, tuple)):
                    _canonicalize_tree(child, decl_id)
        elif isinstance(node, (list, tuple)):
            for child in node:
                if isinstance(child, (Mapping, list, tuple)):
                    _canonicalize_tree(child, decl_id)

    for d in bundle.declarations:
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

        # Check map[handoff] revocability (PR4)
        if isinstance(d, MapDecl):
            if d.map_kind == "handoff" and not d.revocable_proof:
                _add_diag(
                    COMPILE_ERR_REVOCABLE,
                    f"map[handoff] {d.id!r} missing mandatory `可撤 P Q π s0 c0` proof",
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
            if not d.delta_premise:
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
            kept_v = set(d.V_set)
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
        if isinstance(d, LawDecl):
            if d.stratum not in S1_STRATA:
                err_code = COMPILE_ERR_SMUGGLE if d.stratum in {"S3", "S2@V"} else COMPILE_ERR_STRATUM
                _add_diag(
                    err_code,
                    f"Law {d.id!r} must carry an [S1] stratum (S1, S1/0ax, S1/Std3), got {d.stratum!r}",
                    d.id,
                )
            for prim in d.unqualified_primitives:
                if prim in FORBIDDEN_S1_PRIMITIVES and prim not in ALLOWED_QUALIFIED_S1_NAMES:
                    _add_diag(
                        COMPILE_ERR_SMUGGLE,
                        f"Unqualified Stratum-3 primitive {prim!r} forbidden in [S1] law {d.id!r}",
                        d.id,
                    )
            for vo in d.val_obj_decls:
                vo_stratum = str(vo.get("stratum", "S1"))
                if vo_stratum == "S3":
                    _add_diag(
                        COMPILE_ERR_SMUGGLE,
                        f"Internal val_obj {vo.get('id', '?')!r} cannot hold [S3] without explicit `愿`",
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
            kept_v = set(d.V_set)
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
                if isinstance(alias_val, Mapping):
                    target_stratum = str(alias_val.get("exported_stratum", ""))
                    exported_v = set(_str_tuple(alias_val.get("exported_V_set")))
                    source_v = set(_str_tuple(alias_val.get("V_set"))) | expected_v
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

        # Validate scale and homograph annotations on law/claim ops if any
        if isinstance(d, (LawDecl, ClaimDecl)):
            for p_item in d.premises:
                _canonicalize_tree(p_item, d.id)
            _canonicalize_tree(d.conclusion, d.id)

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

    # Check query-level expression checks (PR1, PR2, PR3)
    if "prop_expr" in bundle.query:
        try:
            parsed_ast = parse_prop_expr(str(bundle.query["prop_expr"]))
            if "expected_bool" in bundle.query:
                actual = eval_prop_expr(parsed_ast)
                if actual != bool(bundle.query["expected_bool"]):
                    _add_diag(
                        COMPILE_ERR_PRECEDENCE,
                        f"Parsed prop_expr evaluated to {actual}, expected {bundle.query['expected_bool']}",
                        bundle.sub_id,
                    )
        except PrcCompileError as exc:
            _add_diag(exc.code, exc.detail, bundle.sub_id)

    if "op_check" in bundle.query:
        try:
            extra_scales = tuple(bundle.query.get("known_scales", ())) or tuple(bundle_scales)
            canonicalize_operator(
                bundle.query["op_check"],
                known_scales=extra_scales,
                live_predicates=bundle_live_predicates,
            )
        except PrcCompileError as exc:
            _add_diag(exc.code, exc.detail, bundle.sub_id)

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
        if not r.src_span:
            return {
                "verdict": TAMPER_MISSING_DELTA,
                "exit_code": 4,
                "reason": f"Reading {r.id!r} missing frozen `src_span`",
            }
        if not r.delta_premise:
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
                verdicts_seen.add(str(r.payload["verdict"]))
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
