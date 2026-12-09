"""Adversarial Dual-Projection Front-Door (Untrusted Proposer + WASM Referee).

Pure Python 3.11+ standard library (`-B -O`-safe, zero `assert`, zero `float`,
exact `fractions.Fraction` / integer arithmetic).

Connects Chinese & English multi-step claims using explicit discourse markers
(`前提/因为/所以/然而/除非/应当`, `if/because/therefore/however/unless/ought`)
into canonical `prc3-projection-audit-v1` envelopes and runs an adversarial
refinement loop against `daoli-core` WASM (`run_prc3_audit`) as deterministic
referee:
  - Fiber split (`SITUATIONAL_TYPE_1_PREMISE`) -> structured widening prompt
    naming the exact `SEPARATING_ESSENTIAL` premise(s) and separating variable(s).
  - `SEAM_LEAK` / `SEAM_DEFICIT_ONLY` -> structured widening prompt naming the
    exact missing seam premise(s) between adjacent steps.
  - `UNSCOPED_CONTRADICTION` -> structured widening prompt naming the missing
    separating `gate_expr` across a `however`/`unless` turn.
  - `FIREWALL2_SMUGGLING_TURN` -> halts verbal refinement at `WALL_FIREWALL2_PARAM_INDEP`.
  - Bounded resolution -> `WALL_FIREWALL1_FINITE_PREFIX` (never eternal `VALID`).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
from math import gcd
import re
from typing import Any, Callable, Mapping, Sequence

try:
    from . import wasm_backend as _backend
except ImportError:  # pragma: no cover - direct unittest discovery on bridge/
    import wasm_backend as _backend

SCHEMA_ID: str = "prc3-projection-audit-v1"
SCHEMA_VERSION: int = 1

WALL_FIREWALL1_FINITE_PREFIX: str = "WALL_FIREWALL1_FINITE_PREFIX"
WALL_FIREWALL2_PARAM_INDEP: str = "WALL_FIREWALL2_PARAM_INDEP"
WALL_MODEL_FIBER_COLLAPSE: str = "WALL_MODEL_FIBER_COLLAPSE"
WALL_KER_PI_LANG: str = "WALL_KER_PI_LANG"
WALL_REJECTED_TAMPER: str = "WALL_REJECTED_TAMPER"
WALL_SEMANTIC_BINDING_HIJACK: str = "WALL_SEMANTIC_BINDING_HIJACK"

SEMANTIC_BINDING_CIRCULAR_REDEF_CODE: str = "E-FRONTDOOR-CIRCULAR-REDEF"
SEMANTIC_BINDING_UNANCHORED_CODE: str = "E-FRONTDOOR-UNANCHORED-BINDING"
HIGH_TRUST_GLYPHS: tuple[str, ...] = ("生生", "止戈", "开源", "LiveHandle", "clean_s1")

VALID_STRATA: tuple[str, ...] = ("S1/0ax", "S1/Std3", "S2", "S2@V", "S3", "U")
VALID_PROFILES: tuple[str, ...] = ("wen_compact", "zh_prose", "en_prose", "l2_lossless")
VALID_LOSS_STATUSES: tuple[str, ...] = (
    "KEPT",
    "COARSENED",
    "DROPPED",
    "DEFAULT_FIXED",
    "STRATUM_CROSSED",
)
VALID_ROLES: tuple[str, ...] = (
    "subject",
    "agent",
    "patient",
    "means",
    "target",
    "live",
    "summary",
    "ctx",
    "rel",
    "step_rel",
    "src",
    "dst",
    "scale",
    "result",
    "value",
    "guard",
    "reserve",
    "threshold",
    "state",
    "action",
)

# Longest markers first so e.g. "therefore ought" matches before "therefore".
_ZH_MARKERS: tuple[tuple[str, str], ...] = (
    ("故当", "ought"),
    ("应当", "ought"),
    ("应该", "ought"),
    ("前提", "premise"),
    ("假设", "premise"),
    ("如果", "premise"),
    ("假若", "premise"),
    ("因为", "because"),
    ("由于", "because"),
    ("所以", "therefore"),
    ("因此", "therefore"),
    ("因而", "therefore"),
    ("然而", "however"),
    ("但是", "however"),
    ("不过", "however"),
    ("除非", "unless"),
    ("若", "premise"),
    ("因", "because"),
    ("故", "therefore"),
    ("则", "therefore"),
    ("然", "however"),
    ("但", "however"),
    ("唯", "unless"),
    ("当", "ought"),
)

_EN_MARKERS: tuple[tuple[str, str], ...] = (
    ("therefore ought", "ought"),
    ("therefore_ought", "ought"),
    ("therefore", "therefore"),
    ("premise", "premise"),
    ("because", "because"),
    ("however", "however"),
    ("unless", "unless"),
    ("should", "ought"),
    ("assume", "premise"),
    ("given", "premise"),
    ("since", "because"),
    ("ought", "ought"),
    ("thus", "therefore"),
    ("hence", "therefore"),
    ("but", "however"),
    ("yet", "however"),
    ("if", "premise"),
    ("so", "therefore"),
)


class FrontDoorError(ValueError):
    """Structured front-door validation or tamper rejection error."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def _require(condition: bool, code: str, detail: str) -> None:
    if not condition:
        raise FrontDoorError(code, detail)


def rat_from_fraction(value: Fraction) -> dict[str, str]:
    """Encode an exact Fraction into canonical reduced PRC3/PRC4 Rat wire JSON."""
    if value == 0:
        return {"tag": "Rat", "num": "0", "den": "1"}
    num, den = value.numerator, value.denominator
    if den < 0:
        num, den = -num, -den
    g = gcd(abs(num), den)
    return {"tag": "Rat", "num": str(num // g), "den": str(den // g)}


def parse_exact_number(raw: Any, ctx: str = "number") -> Fraction:
    """Parse exact int/Fraction/numeric string/Rat dict; reject float."""
    if isinstance(raw, bool):
        raise FrontDoorError("COMPILE_ERROR:SCHEMA_INVALID", f"Expected number in {ctx}, got bool")
    if isinstance(raw, float):
        raise FrontDoorError("COMPILE_ERROR:FLOAT_FORBIDDEN", f"Float forbidden in {ctx}: {raw!r}")
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, str):
        text = raw.strip()
        _require(bool(text), "COMPILE_ERROR:SCHEMA_INVALID", f"Empty numeric string in {ctx}")
        try:
            return Fraction(text)
        except (ValueError, ZeroDivisionError) as exc:
            raise FrontDoorError(
                "COMPILE_ERROR:SCHEMA_INVALID",
                f"Invalid exact numeric string in {ctx}: {raw!r}",
            ) from exc
    if isinstance(raw, Mapping) and raw.get("tag") == "Rat":
        reject_floats_deep(raw, ctx)
        num_s = raw.get("num")
        den_s = raw.get("den")
        _require(
            set(raw) == {"tag", "num", "den"}
            and isinstance(num_s, str)
            and isinstance(den_s, str)
            and re.fullmatch(r"-?[0-9]+", num_s) is not None
            and re.fullmatch(r"-?[0-9]+", den_s) is not None,
            "COMPILE_ERROR:SCHEMA_INVALID",
            f"Malformed Rat object in {ctx}: {raw!r}",
        )
        den_i = int(den_s)
        _require(den_i != 0, "COMPILE_ERROR:DIV_ZERO", f"Zero denominator in {ctx}")
        return Fraction(int(num_s), den_i)
    raise FrontDoorError("COMPILE_ERROR:SCHEMA_INVALID", f"Unsupported number in {ctx}: {raw!r}")


def parse_exact_scalar(raw: Any, ctx: str = "scalar") -> bool | Fraction | str:
    """Parse exact scalar (bool, int, Fraction, Rat dict, or label str); reject float."""
    if isinstance(raw, bool):
        return raw
    if isinstance(raw, float):
        raise FrontDoorError("COMPILE_ERROR:FLOAT_FORBIDDEN", f"Float forbidden in {ctx}: {raw!r}")
    if isinstance(raw, (int, Fraction)):
        return Fraction(raw)
    if isinstance(raw, Mapping) and raw.get("tag") == "Rat":
        return parse_exact_number(raw, ctx)
    if isinstance(raw, str):
        return raw
    raise FrontDoorError("COMPILE_ERROR:SCHEMA_INVALID", f"Unsupported scalar in {ctx}: {raw!r}")


def encode_exact_scalar(val: bool | Fraction | str) -> Any:
    """Encode an exact scalar into canonical JSON-safe PRC3 form."""
    if isinstance(val, (bool, str)):
        return val
    if val.denominator == 1:
        return int(val.numerator)
    return rat_from_fraction(val)


def reject_floats_deep(obj: Any, path: str = "$") -> None:
    """Reject any Python float anywhere inside a nested structure."""
    if isinstance(obj, float):
        raise FrontDoorError("COMPILE_ERROR:FLOAT_FORBIDDEN", f"Float forbidden at {path}: {obj!r}")
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            reject_floats_deep(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            reject_floats_deep(item, f"{path}[{idx}]")


def _scalar_key(val: bool | Fraction | str) -> tuple[Any, ...]:
    if isinstance(val, bool):
        return ("bool", val)
    if isinstance(val, Fraction):
        return ("rat", val.numerator, val.denominator)
    return ("str", val)


def _eval_expr(node: Mapping[str, Any], state: Mapping[str, bool | Fraction | str]) -> bool | Fraction | str:
    op = node.get("op")
    if op == "var":
        name = node.get("name")
        _require(isinstance(name, str) and name in state, "COMPILE_ERROR:SCHEMA_INVALID", f"Unbound var {name!r}")
        return state[name]
    if op == "const":
        return parse_exact_scalar(node.get("value"), "const")
    if op == "rat":
        return parse_exact_number({"tag": "Rat", "num": node.get("num"), "den": node.get("den")}, "rat")
    if op == "not":
        v = _eval_expr(node["arg"], state)
        _require(isinstance(v, bool), "COMPILE_ERROR:SCHEMA_INVALID", "not expects bool")
        return not v
    if op in ("and", "or"):
        vals = [_eval_expr(a, state) for a in node["args"]]
        for v in vals:
            _require(isinstance(v, bool), "COMPILE_ERROR:SCHEMA_INVALID", f"{op} expects bool")
        return all(vals) if op == "and" else any(vals)
    if op in ("imp", "iff"):
        lv = _eval_expr(node["left"], state)
        rv = _eval_expr(node["right"], state)
        _require(isinstance(lv, bool) and isinstance(rv, bool), "COMPILE_ERROR:SCHEMA_INVALID", f"{op} expects bool")
        return ((not lv) or rv) if op == "imp" else (lv == rv)
    if op in ("eq", "ne"):
        lv = _eval_expr(node["left"], state)
        rv = _eval_expr(node["right"], state)
        _require(type(lv) is type(rv), "COMPILE_ERROR:SCHEMA_INVALID", f"{op} type mismatch")
        return (lv == rv) if op == "eq" else (lv != rv)
    if op in ("lt", "le", "gt", "ge"):
        lv = _eval_expr(node["left"], state)
        rv = _eval_expr(node["right"], state)
        _require(
            isinstance(lv, Fraction) and isinstance(rv, Fraction),
            "COMPILE_ERROR:SCHEMA_INVALID",
            f"{op} expects exact number",
        )
        if op == "lt":
            return lv < rv
        if op == "le":
            return lv <= rv
        if op == "gt":
            return lv > rv
        return lv >= rv
    if op in ("add", "sub", "mul", "min", "max"):
        if "args" in node:
            vals = [_eval_expr(a, state) for a in node["args"]]
        else:
            vals = [_eval_expr(node["left"], state), _eval_expr(node["right"], state)]
        for v in vals:
            _require(isinstance(v, Fraction), "COMPILE_ERROR:SCHEMA_INVALID", f"{op} expects exact number")
        acc = vals[0]
        for v in vals[1:]:
            if op == "add":
                acc = acc + v
            elif op == "sub":
                acc = acc - v
            elif op == "mul":
                acc = acc * v
            elif op == "min":
                acc = min(acc, v)
            else:
                acc = max(acc, v)
        return acc
    raise FrontDoorError("COMPILE_ERROR:SCHEMA_INVALID", f"Unsupported ExprNode op: {op!r}")


# ---------------------------------------------------------------------------
# Pure Recursive-Descent ExprNode Parser (Zero eval, Zero float)
# ---------------------------------------------------------------------------

_TOKEN_SPEC: tuple[tuple[str, str], ...] = (
    ("WS", r"\s+"),
    ("OP2", r"<->|->|=>|==|!=|<=|>=|\|\||&&"),
    ("SYM", r"[↔→≠≤≥∧∨¬+\-*/(),=<>!]"),
    ("STR", r'"[^"]*"|\'[^\']*\''),
    ("NUM", r"[0-9]+(?:\.[0-9]+)?"),
    ("IDENT", r"[A-Za-z_\u4e00-\u9fff][A-Za-z0-9_\u4e00-\u9fff]*"),
)
_TOKEN_RE = re.compile("|".join(f"(?P<{name}>{pat})" for name, pat in _TOKEN_SPEC))


def _tokenize_expr(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    pos = 0
    while pos < len(text):
        match = _TOKEN_RE.match(text, pos)
        _require(match is not None, "COMPILE_ERROR:SCHEMA_INVALID", f"Unexpected token at {text[pos:]!r}")
        kind = match.lastgroup or ""
        lex = match.group()
        pos = match.end()
        if kind != "WS":
            tokens.append((kind, lex))
    return tokens


class _ExprParser:
    def __init__(self, tokens: Sequence[tuple[str, str]]) -> None:
        self.tokens = list(tokens)
        self.pos = 0

    def peek(self) -> tuple[str, str] | None:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self, *lexemes: str) -> str | None:
        tok = self.peek()
        if tok is not None and tok[1] in lexemes:
            self.pos += 1
            return tok[1]
        return None

    def parse(self) -> dict[str, Any]:
        node = self._iff()
        _require(self.pos == len(self.tokens), "COMPILE_ERROR:SCHEMA_INVALID", f"Trailing tokens: {self.tokens[self.pos:]!r}")
        return node

    def _iff(self) -> dict[str, Any]:
        left = self._imp()
        while self.take("<->", "↔", "iff", "当且仅当"):
            left = {"op": "iff", "left": left, "right": self._imp()}
        return left

    def _imp(self) -> dict[str, Any]:
        left = self._or()
        if self.take("->", "=>", "→", "implies", "蕴含"):
            return {"op": "imp", "left": left, "right": self._imp()}
        return left

    def _or(self) -> dict[str, Any]:
        args = [self._and()]
        while self.take("||", "∨", "or", "或"):
            args.append(self._and())
        return args[0] if len(args) == 1 else {"op": "or", "args": args}

    def _and(self) -> dict[str, Any]:
        args = [self._not()]
        while self.take("&&", "∧", "and", "且"):
            args.append(self._not())
        return args[0] if len(args) == 1 else {"op": "and", "args": args}

    def _not(self) -> dict[str, Any]:
        if self.take("!", "¬", "not", "非"):
            return {"op": "not", "arg": self._not()}
        return self._cmp()

    def _cmp(self) -> dict[str, Any]:
        left = self._add()
        op_tok = self.take("==", "=", "!=", "≠", "<=", "≤", "<", ">=", "≥", ">")
        if op_tok is None:
            return left
        op_map = {
            "==": "eq",
            "=": "eq",
            "!=": "ne",
            "≠": "ne",
            "<=": "le",
            "≤": "le",
            "<": "lt",
            ">=": "ge",
            "≥": "ge",
            ">": "gt",
        }
        return {"op": op_map[op_tok], "left": left, "right": self._add()}

    def _add(self) -> dict[str, Any]:
        left = self._mul()
        while True:
            op_tok = self.take("+", "-")
            if op_tok is None:
                break
            op_name = "add" if op_tok == "+" else "sub"
            left = {"op": op_name, "left": left, "right": self._mul()}
        return left

    def _mul(self) -> dict[str, Any]:
        left = self._unary()
        while self.take("*"):
            left = {"op": "mul", "left": left, "right": self._unary()}
        return left

    def _unary(self) -> dict[str, Any]:
        if self.take("-"):
            val = self._unary()
            if val.get("op") == "const" and isinstance(val.get("value"), int) and not isinstance(val.get("value"), bool):
                return {"op": "const", "value": -val["value"]}
            if val.get("op") == "rat":
                frac = -Fraction(int(val["num"]), int(val["den"]))
                return {"op": "rat", "num": str(frac.numerator), "den": str(frac.denominator)}
            return {"op": "sub", "left": {"op": "const", "value": 0}, "right": val}
        return self._primary()

    def _primary(self) -> dict[str, Any]:
        tok = self.peek()
        _require(tok is not None, "COMPILE_ERROR:SCHEMA_INVALID", "Unexpected end of expression")
        kind, lex = tok
        if lex == "(":
            self.pos += 1
            inner = self._iff()
            _require(self.take(")") is not None, "COMPILE_ERROR:SCHEMA_INVALID", "Missing closing ')'")
            return inner
        if kind == "NUM":
            self.pos += 1
            if self.take("/"):
                denom = self.peek()
                _require(denom is not None and denom[0] == "NUM" and "." not in denom[1],
                         "COMPILE_ERROR:SCHEMA_INVALID", "Expected integer denominator after '/'")
                self.pos += 1
                frac = Fraction(int(lex), int(denom[1]))
                return {"op": "rat", "num": str(frac.numerator), "den": str(frac.denominator)}
            if "." in lex:
                frac = Fraction(lex)
                return {"op": "rat", "num": str(frac.numerator), "den": str(frac.denominator)}
            return {"op": "const", "value": int(lex)}
        if kind == "STR":
            self.pos += 1
            return {"op": "const", "value": lex[1:-1]}
        if kind == "IDENT":
            self.pos += 1
            if lex in ("true", "True", "真"):
                return {"op": "const", "value": True}
            if lex in ("false", "False", "假"):
                return {"op": "const", "value": False}
            if lex in ("min", "max") and self.take("(") is not None:
                args = [self._iff()]
                while self.take(",") is not None:
                    args.append(self._iff())
                _require(self.take(")") is not None, "COMPILE_ERROR:SCHEMA_INVALID", f"Missing ')' in {lex}(...)")
                if len(args) == 2:
                    return {"op": lex, "left": args[0], "right": args[1]}
                return {"op": lex, "args": args}
            return {"op": "var", "name": lex}
        raise FrontDoorError("COMPILE_ERROR:SCHEMA_INVALID", f"Unexpected token {lex!r} in expression")


def parse_expr(expr_or_text: str | Mapping[str, Any]) -> dict[str, Any]:
    """Parse an expression string or validate a pre-built ExprNode dict."""
    if isinstance(expr_or_text, Mapping):
        reject_floats_deep(expr_or_text, "expr")
        return dict(expr_or_text)
    _require(isinstance(expr_or_text, str) and bool(expr_or_text.strip()),
             "COMPILE_ERROR:SCHEMA_INVALID", "Expression must be a non-empty string or ExprNode")
    return _ExprParser(_tokenize_expr(expr_or_text.strip())).parse()


def extract_expr_vars(node: Mapping[str, Any]) -> set[str]:
    """Return all variable names referenced inside an ExprNode AST."""
    found: set[str] = set()
    stack: list[Mapping[str, Any]] = [node]
    while stack:
        cur = stack.pop()
        op = cur.get("op")
        if op == "var" and isinstance(cur.get("name"), str):
            found.add(cur["name"])
        for key in ("arg", "left", "right"):
            child = cur.get(key)
            if isinstance(child, Mapping):
                stack.append(child)
        args = cur.get("args")
        if isinstance(args, Sequence) and not isinstance(args, (str, bytes)):
            for child in args:
                if isinstance(child, Mapping):
                    stack.append(child)
    return found


def infer_expr_types(node: Mapping[str, Any], out: dict[str, str] | None = None) -> dict[str, str]:
    """Infer coarse variable kinds (`bool` | `rat` | `str`) from ExprNode operators."""
    types = out if out is not None else {}
    op = node.get("op")
    if op in ("not", "and", "or", "imp", "iff"):
        children = [node["arg"]] if op == "not" else (
            list(node["args"]) if "args" in node else [node["left"], node["right"]]
        )
        for ch in children:
            if ch.get("op") == "var":
                types.setdefault(ch["name"], "bool")
            infer_expr_types(ch, types)
    elif op in ("lt", "le", "gt", "ge", "add", "sub", "mul", "min", "max"):
        children = list(node["args"]) if "args" in node else [node["left"], node["right"]]
        for ch in children:
            if ch.get("op") == "var":
                types[ch["name"]] = "rat"
            infer_expr_types(ch, types)
    elif op in ("eq", "ne"):
        left, right = node["left"], node["right"]
        for a, b in ((left, right), (right, left)):
            if a.get("op") == "var":
                if b.get("op") == "rat":
                    types[a["name"]] = "rat"
                elif b.get("op") == "const":
                    val = b.get("value")
                    if isinstance(val, bool):
                        types.setdefault(a["name"], "bool")
                    elif isinstance(val, str):
                        types.setdefault(a["name"], "str")
                    else:
                        types.setdefault(a["name"], "rat")
        infer_expr_types(left, types)
        infer_expr_types(right, types)
    return types


# ---------------------------------------------------------------------------
# Chinese & English Multi-Step Claim Parser & Normalizer
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class ParsedClause:
    """Single clause extracted from a multi-step Chinese/English claim."""

    index: int
    marker_raw: str
    marker_role: str
    language: str
    verbal_text: str
    inline_expr: dict[str, Any] | None
    inline_gate: dict[str, Any] | None
    stratum: str


_INLINE_BRACKET_RE = re.compile(r"\[([^\[\]]+)\]")


def _detect_language(text: str) -> str:
    has_zh = re.search(r"[\u4e00-\u9fff]", text) is not None
    has_en = re.search(r"[A-Za-z]", text) is not None
    if has_zh and has_en:
        return "mixed"
    return "zh" if has_zh else "en"


_COMMA_MARKER_RE = re.compile(
    r"[,，]\s*(?=(?:"
    + "|".join(re.escape(m) for m, _ in _ZH_MARKERS)
    + "|"
    + "|".join(re.escape(m) + r"(?=[\s,:\[])" for m, _ in _EN_MARKERS)
    + "))",
    re.IGNORECASE,
)


def _split_raw_segments(text: str) -> list[str]:
    """Split multi-step claims cleanly while preserving decimal literals like 0.75."""
    segments: list[str] = []
    for line in re.split(r"[;\n；。]+", text):
        chunk = line.strip()
        if not chunk:
            continue
        # Split on ". " only when not inside a decimal, and on comma before explicit markers.
        for sent in re.split(r"(?<!\d)\.\s+", chunk):
            for part in _COMMA_MARKER_RE.split(sent):
                cleaned = part.strip()
                if cleaned:
                    segments.append(cleaned)
    return segments


def _match_leading_marker(segment: str) -> tuple[str, str, str]:
    """Match an explicit Chinese or English discourse marker at the start of a segment."""
    stripped = segment.lstrip("，,：: \t")
    for zh_marker, role in _ZH_MARKERS:
        if stripped.startswith(zh_marker):
            rest = stripped[len(zh_marker):].lstrip("，,：: \t")
            return zh_marker, role, rest
    lowered = stripped.lower()
    for en_marker, role in _EN_MARKERS:
        pattern = re.compile(r"^" + re.escape(en_marker) + r"(?=[\s,:\[]|$)", re.IGNORECASE)
        match = pattern.match(lowered)
        if match is not None:
            raw = stripped[: match.end()]
            rest = stripped[match.end():].lstrip(" ,:\t")
            return raw, role, rest
    return "", "premise", stripped


def parse_claim_clauses(text: str) -> list[ParsedClause]:
    """Parse Chinese/English multi-step text with explicit markers into ParsedClauses."""
    _require(isinstance(text, str) and bool(text.strip()),
             "COMPILE_ERROR:SCHEMA_INVALID", "Claim text must be a non-empty string")
    segments = _split_raw_segments(text)
    _require(bool(segments), "COMPILE_ERROR:SCHEMA_INVALID", "No clauses found in claim text")
    clauses: list[ParsedClause] = []
    for idx, seg in enumerate(segments):
        marker_raw, role, body = _match_leading_marker(seg)
        inline_expr: dict[str, Any] | None = None
        inline_gate: dict[str, Any] | None = None
        brackets = _INLINE_BRACKET_RE.findall(body)
        for br in brackets:
            b_str = br.strip()
            if b_str.lower().startswith("gate:"):
                inline_gate = parse_expr(b_str[5:].strip())
            elif inline_expr is None:
                inline_expr = parse_expr(b_str)
        verbal_only = _INLINE_BRACKET_RE.sub("", body).strip(" ，,：:")
        if not verbal_only:
            verbal_only = body.strip()
        stratum = "S3" if role == "ought" else "S1/0ax"
        clauses.append(
            ParsedClause(
                index=idx,
                marker_raw=marker_raw,
                marker_role=role,
                language=_detect_language(seg),
                verbal_text=verbal_only,
                inline_expr=inline_expr,
                inline_gate=inline_gate,
                stratum=stratum,
            )
        )
    return clauses


def _normalize_var_decl(v: Mapping[str, Any]) -> dict[str, Any]:
    name = str(v["name"])
    role = str(v.get("role", "state"))
    _require(role in VALID_ROLES, "COMPILE_ERROR:SCHEMA_INVALID", f"Invalid variable role: {role!r}")
    stratum = str(v.get("stratum", "S1/0ax"))
    _require(stratum in VALID_STRATA, "COMPILE_ERROR:SCHEMA_INVALID", f"Invalid stratum: {stratum!r}")
    out: dict[str, Any] = {
        "name": name,
        "role": role,
        "stratum": stratum,
        "in_verbal": bool(v.get("in_verbal", True)),
    }
    for opt in ("coarsened_in_verbal",):
        if opt in v:
            out[opt] = bool(v[opt])
    for opt in ("verbal_gloss", "attenuation_note"):
        if opt in v and v[opt] is not None:
            out[opt] = str(v[opt])
    return out


def _normalize_premise_decl(p: Mapping[str, Any], idx: int) -> dict[str, Any]:
    pid = str(p.get("id", f"H_{idx}"))
    kind = str(p.get("kind", "dynamic_premise"))
    stratum = str(p.get("stratum", "S1/0ax"))
    _require(stratum in VALID_STRATA, "COMPILE_ERROR:SCHEMA_INVALID", f"Invalid premise stratum: {stratum!r}")
    status = str(p.get("verbal_status", "KEPT"))
    _require(status in VALID_LOSS_STATUSES, "COMPILE_ERROR:SCHEMA_INVALID", f"Invalid verbal_status: {status!r}")
    expr = parse_expr(p["expr"])
    out: dict[str, Any] = {
        "id": pid,
        "kind": kind,
        "stratum": stratum,
        "expr": expr,
        "formal_text": str(p.get("formal_text", pid)),
        "verbal_status": status,
    }
    if "verbal_text" in p and p["verbal_text"] is not None:
        out["verbal_text"] = str(p["verbal_text"])
    if "attenuation_note" in p and p["attenuation_note"] is not None:
        out["attenuation_note"] = str(p["attenuation_note"])
    return out


def _normalize_states(raw_states: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    _require(len(raw_states) >= 2, "REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER",
             "Finite carrier requires at least 2 distinct states")
    out: list[dict[str, Any]] = []
    for idx, st in enumerate(raw_states):
        _require(isinstance(st, Mapping), "COMPILE_ERROR:SCHEMA_INVALID", f"State[{idx}] must be an object")
        row: dict[str, Any] = {}
        for k, v in st.items():
            row[str(k)] = encode_exact_scalar(parse_exact_scalar(v, f"states[{idx}].{k}"))
        out.append(row)
    return out


def _synthesize_finite_states(
    var_names: Sequence[str],
    inferred_types: Mapping[str, str],
    domains: Mapping[str, Sequence[Any]] | None,
) -> list[dict[str, Any]]:
    domain_map: dict[str, list[Any]] = {}
    for name in var_names:
        if domains and name in domains:
            vals = [encode_exact_scalar(parse_exact_scalar(v, f"domains.{name}")) for v in domains[name]]
            _require(bool(vals), "COMPILE_ERROR:SCHEMA_INVALID", f"Empty domain for {name}")
            domain_map[name] = vals
        else:
            kind = inferred_types.get(name, "bool")
            if kind == "bool":
                domain_map[name] = [True, False]
            else:
                domain_map[name] = [0, 1, 2]
    total = 1
    for name in var_names:
        total *= len(domain_map[name])
        _require(total <= 4096, "E-LIMIT:STATES", "Auto-generated state carrier exceeds 4096 cap")
    _require(total >= 2, "REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER",
             "Auto-generated state carrier has fewer than 2 states")
    keys_order = list(var_names)
    return [dict(zip(keys_order, combo)) for combo in itertools.product(*(domain_map[k] for k in keys_order))]


def _conjoin_exprs(exprs: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    if not exprs:
        return {"op": "const", "value": True}
    if len(exprs) == 1:
        return dict(exprs[0])
    return {"op": "and", "args": [dict(e) for e in exprs]}


def parse_claim_to_envelope(
    text: str,
    *,
    case_id: str = "FD_CLAIM_01",
    mode: str | None = None,
    stratum: str = "S1/0ax",
    profile: str | None = None,
    variables: Sequence[Mapping[str, Any]] | None = None,
    verbal_keys: Sequence[str] | None = None,
    premises: Sequence[Mapping[str, Any]] | None = None,
    hidden_premises: Sequence[Mapping[str, Any]] | None = None,
    conclusion_expr: Mapping[str, Any] | str | None = None,
    steps: Sequence[Mapping[str, Any]] | None = None,
    turns: Sequence[Mapping[str, Any]] | None = None,
    states: Sequence[Mapping[str, Any]] | None = None,
    domains: Mapping[str, Sequence[Any]] | None = None,
    clause_bindings: Mapping[Any, Mapping[str, Any]] | None = None,
    lean_anchors: Sequence[str] = (),
    claimed_eternal_valid: bool = False,
    claimed_lossless: bool = False,
) -> dict[str, Any]:
    """Parse Chinese/English multi-step claims into canonical `prc3-projection-audit-v1` envelope."""
    reject_floats_deep(
        {
            "variables": variables,
            "premises": premises,
            "hidden_premises": hidden_premises,
            "conclusion_expr": conclusion_expr,
            "steps": steps,
            "turns": turns,
            "states": states,
            "domains": domains,
            "clause_bindings": clause_bindings,
        },
        "frontdoor_input",
    )
    _require(stratum in VALID_STRATA, "COMPILE_ERROR:SCHEMA_INVALID", f"Invalid stratum: {stratum!r}")
    clauses = parse_claim_clauses(text)

    if profile is None:
        lang = _detect_language(text)
        profile = "en_prose" if lang == "en" else "zh_prose"
    _require(profile in VALID_PROFILES, "COMPILE_ERROR:SCHEMA_INVALID", f"Invalid profile: {profile!r}")

    has_turn_marker = any(c.marker_role in ("however", "unless", "ought") for c in clauses)
    therefore_count = sum(1 for c in clauses if c.marker_role == "therefore")
    resolved_mode = mode or (
        "discourse_chain_audit"
        if (has_turn_marker or therefore_count >= 2 or steps or turns)
        else "situational_audit"
    )

    # Resolve clause bindings cleanly (index int/str or verbal_text substring).
    def binding_for(clause: ParsedClause) -> Mapping[str, Any]:
        if not clause_bindings:
            return {}
        for key in (clause.index, str(clause.index), clause.verbal_text):
            if key in clause_bindings:
                return clause_bindings[key]
        return {}

    norm_premises: list[dict[str, Any]] = []
    if premises:
        for idx, p in enumerate(premises):
            norm_premises.append(_normalize_premise_decl(p, idx))
    if hidden_premises:
        offset = len(norm_premises)
        for idx, hp in enumerate(hidden_premises):
            item = dict(hp)
            item.setdefault("verbal_status", "DROPPED")
            norm_premises.append(_normalize_premise_decl(item, offset + idx))

    built_steps: list[dict[str, Any]] = []
    built_turns: list[dict[str, Any]] = []
    inferred_concl: dict[str, Any] | None = None

    if resolved_mode == "situational_audit":
        kept_from_clauses = []
        concl_candidates = []
        for c in clauses:
            b = binding_for(c)
            expr_raw = b.get("expr", c.inline_expr)
            if c.marker_role in ("premise", "because"):
                if expr_raw is not None:
                    expr = parse_expr(expr_raw)
                    status = str(b.get("verbal_status", "KEPT"))
                    pid = str(b.get("id", f"H_c{c.index}"))
                    if not any(p["id"] == pid for p in norm_premises):
                        kept_from_clauses.append(
                            _normalize_premise_decl(
                                {
                                    "id": pid,
                                    "kind": b.get("kind", "dynamic_premise"),
                                    "stratum": b.get("stratum", c.stratum),
                                    "expr": expr,
                                    "formal_text": b.get("formal_text", c.verbal_text),
                                    "verbal_status": status,
                                    "verbal_text": c.verbal_text,
                                },
                                c.index,
                            )
                        )
            elif c.marker_role == "therefore":
                if expr_raw is not None:
                    concl_candidates.append(parse_expr(expr_raw))
        norm_premises = kept_from_clauses + norm_premises
        if conclusion_expr is not None:
            inferred_concl = parse_expr(conclusion_expr)
        elif concl_candidates:
            inferred_concl = concl_candidates[-1]
        else:
            _require(False, "COMPILE_ERROR:SCHEMA_INVALID", "Could not resolve conclusion_expr for situational_audit")
    else:
        # discourse_chain_audit
        if steps is not None:
            for idx, st in enumerate(steps):
                built_steps.append(
                    {
                        "id": str(st.get("id", f"S_{idx}")),
                        "stratum": str(st.get("stratum", stratum)),
                        "verbal_text": str(st.get("verbal_text", "")),
                        "pre_expr": parse_expr(st["pre_expr"]),
                        "post_expr": parse_expr(st["post_expr"]),
                    }
                )
        else:
            # Build clean steps from marker transitions:
            # Accumulate premise/because clauses into the opening step, then each
            # therefore/however/unless/ought clause starts a new target step.
            pending_exprs: list[dict[str, Any]] = []
            pending_texts: list[str] = []
            pending_stratum = stratum if stratum != "S3" else "S1/0ax"
            for c in clauses:
                b = binding_for(c)
                expr_raw = b.get("expr", c.inline_expr)
                if c.marker_role in ("premise", "because") and not built_steps:
                    if expr_raw is not None:
                        pending_exprs.append(parse_expr(expr_raw))
                    pending_texts.append(c.verbal_text)
                    if b.get("stratum"):
                        pending_stratum = str(b["stratum"])
                    continue
                if not built_steps and pending_texts:
                    open_expr = _conjoin_exprs(pending_exprs)
                    built_steps.append(
                        {
                            "id": "S_0",
                            "stratum": pending_stratum,
                            "verbal_text": "; ".join(pending_texts),
                            "pre_expr": open_expr,
                            "post_expr": open_expr,
                        }
                    )
                    pending_exprs = []
                    pending_texts = []
                # Now create step for this clause
                step_id = str(b.get("step_id", f"S_{len(built_steps)}"))
                pre_raw = b.get("pre_expr", expr_raw)
                post_raw = b.get("post_expr", pre_raw)
                _require(
                    pre_raw is not None and post_raw is not None,
                    "COMPILE_ERROR:SCHEMA_INVALID",
                    f"Clause {c.index} ({c.verbal_text!r}) requires [expr] or clause_bindings",
                )
                step_obj = {
                    "id": step_id,
                    "stratum": str(b.get("stratum", c.stratum)),
                    "verbal_text": c.verbal_text,
                    "pre_expr": parse_expr(pre_raw),
                    "post_expr": parse_expr(post_raw),
                }
                if built_steps:
                    prev_step = built_steps[-1]
                    turn_kind = (
                        "therefore_ought"
                        if c.marker_role == "ought"
                        else (c.marker_role if c.marker_role in ("therefore", "however", "unless") else "therefore")
                    )
                    turn_obj: dict[str, Any] = {
                        "id": f"T_{prev_step['id']}_to_{step_id}",
                        "turn_kind": turn_kind,
                        "from_step": prev_step["id"],
                        "to_step": step_id,
                        "verbal_connective": c.marker_raw or turn_kind,
                    }
                    gate_raw = b.get("gate_expr", c.inline_gate)
                    if gate_raw is not None:
                        turn_obj["gate_expr"] = parse_expr(gate_raw)
                    concl_raw = b.get("turn_conclusion_expr")
                    if concl_raw is not None:
                        turn_obj["turn_conclusion_expr"] = parse_expr(concl_raw)
                    if b.get("dropped_seam_premises"):
                        turn_obj["dropped_seam_premises"] = list(b["dropped_seam_premises"])
                    built_turns.append(turn_obj)
                built_steps.append(step_obj)

        if turns is not None:
            built_turns = []
            for idx, t in enumerate(turns):
                turn_obj = {
                    "id": str(t.get("id", f"T_{idx}")),
                    "turn_kind": str(t["turn_kind"]),
                    "from_step": str(t["from_step"]),
                    "to_step": str(t["to_step"]),
                }
                if t.get("verbal_connective"):
                    turn_obj["verbal_connective"] = str(t["verbal_connective"])
                if t.get("gate_expr") is not None:
                    turn_obj["gate_expr"] = parse_expr(t["gate_expr"])
                if t.get("turn_conclusion_expr") is not None:
                    turn_obj["turn_conclusion_expr"] = parse_expr(t["turn_conclusion_expr"])
                if t.get("dropped_seam_premises"):
                    turn_obj["dropped_seam_premises"] = list(t["dropped_seam_premises"])
                built_turns.append(turn_obj)

        _require(len(built_steps) >= 2 and len(built_turns) >= 1,
                 "COMPILE_ERROR:SCHEMA_INVALID",
                 "discourse_chain_audit requires at least 2 steps and 1 turn")

    # Collect referenced variables and infer types for carrier generation if needed.
    referenced_vars: set[str] = set()
    inferred_types: dict[str, str] = {}
    for p in norm_premises:
        referenced_vars |= extract_expr_vars(p["expr"])
        infer_expr_types(p["expr"], inferred_types)
    if inferred_concl is not None:
        referenced_vars |= extract_expr_vars(inferred_concl)
        infer_expr_types(inferred_concl, inferred_types)
    for st in built_steps:
        referenced_vars |= extract_expr_vars(st["pre_expr"]) | extract_expr_vars(st["post_expr"])
        infer_expr_types(st["pre_expr"], inferred_types)
        infer_expr_types(st["post_expr"], inferred_types)
    for tn in built_turns:
        for k in ("gate_expr", "turn_conclusion_expr"):
            if k in tn:
                referenced_vars |= extract_expr_vars(tn[k])
                infer_expr_types(tn[k], inferred_types)

    kept_vars: set[str] = set()
    for p in norm_premises:
        if p["verbal_status"] == "KEPT":
            kept_vars |= extract_expr_vars(p["expr"])

    norm_vars: list[dict[str, Any]] = []
    seen_var_names: set[str] = set()
    if variables:
        for v in variables:
            nv = _normalize_var_decl(v)
            norm_vars.append(nv)
            seen_var_names.add(nv["name"])
    for name in sorted(referenced_vars):
        if name not in seen_var_names:
            in_verbal = name in kept_vars or (
                resolved_mode == "discourse_chain_audit" and not any(
                    p["verbal_status"] != "KEPT" and name in extract_expr_vars(p["expr"])
                    for p in norm_premises
                )
            )
            norm_vars.append(
                {
                    "name": name,
                    "role": "state",
                    "stratum": "S3" if any(
                        p["stratum"] == "S3" and name in extract_expr_vars(p["expr"])
                        for p in norm_premises
                    ) else "S1/0ax",
                    "in_verbal": in_verbal,
                }
            )
            seen_var_names.add(name)

    if verbal_keys is not None:
        resolved_vkeys = [str(k) for k in verbal_keys]
    elif profile == "l2_lossless":
        resolved_vkeys = [v["name"] for v in norm_vars]
    else:
        resolved_vkeys = [v["name"] for v in norm_vars if v["in_verbal"]]

    if states is not None:
        norm_states = _normalize_states(states)
    else:
        norm_states = _synthesize_finite_states([v["name"] for v in norm_vars], inferred_types, domains)

    case_obj: dict[str, Any] = {
        "id": case_id,
        "mode": resolved_mode,
        "wasm_pure": True,
        "host_lean_only": False,
        "stratum": stratum,
        "profile": profile,
        "variables": norm_vars,
        "verbal_keys": resolved_vkeys,
        "verbal_templates": {profile: text.strip()},
        "premises": norm_premises,
        "states": norm_states,
    }
    if inferred_concl is not None:
        case_obj["conclusion_expr"] = inferred_concl
    if built_steps:
        case_obj["steps"] = built_steps
        case_obj["turns"] = built_turns
    if lean_anchors:
        case_obj["lean_anchors"] = list(lean_anchors)
    if claimed_eternal_valid:
        case_obj["claimed_eternal_valid"] = True
    if claimed_lossless:
        case_obj["claimed_lossless"] = True

    return {
        "schema_id": SCHEMA_ID,
        "version": SCHEMA_VERSION,
        "cases": [case_obj],
    }


def extract_audit_case(case_or_envelope: Mapping[str, Any]) -> dict[str, Any]:
    """Extract a single `daoli-core`-ready AuditCase dict, stripping expected_* keys."""
    reject_floats_deep(case_or_envelope, "audit_input")
    if "cases" in case_or_envelope and isinstance(case_or_envelope["cases"], Sequence):
        _require(len(case_or_envelope["cases"]) >= 1, "COMPILE_ERROR:SCHEMA_INVALID", "Envelope cases is empty")
        raw = case_or_envelope["cases"][0]
    else:
        raw = case_or_envelope
    _require(isinstance(raw, Mapping), "COMPILE_ERROR:SCHEMA_INVALID", "Case must be a mapping")
    return {k: v for k, v in raw.items() if not str(k).startswith("expected_")}


# ---------------------------------------------------------------------------
# Adversarial Refinement Loop (Untrusted Proposer + WASM Deterministic Referee)
# ---------------------------------------------------------------------------

def _infer_separating_variables(
    case: Mapping[str, Any],
    idx_holds: int,
    idx_fails: int,
) -> list[str]:
    states = case.get("states", ())
    if idx_holds >= len(states) or idx_fails >= len(states):
        return []
    s_holds = states[idx_holds]
    s_fails = states[idx_fails]
    vkeys = set(case.get("verbal_keys", ()))
    sep: list[str] = []
    for k in sorted(set(s_holds.keys()) | set(s_fails.keys())):
        if k in vkeys:
            continue
        val_a = parse_exact_scalar(s_holds[k], f"states[{idx_holds}].{k}")
        val_b = parse_exact_scalar(s_fails[k], f"states[{idx_fails}].{k}")
        if _scalar_key(val_a) != _scalar_key(val_b):
            sep.append(k)
    return sep


def _infer_separating_gate_from_steps(
    case: Mapping[str, Any],
    from_step: Mapping[str, Any],
    to_step: Mapping[str, Any],
    turn: Mapping[str, Any],
) -> dict[str, Any] | None:
    if turn.get("gate_expr") is not None:
        return dict(turn["gate_expr"])
    premises_by_id = {p.get("id"): p for p in case.get("premises", ())}
    for pid in turn.get("dropped_seam_premises", ()):
        if pid in premises_by_id and premises_by_id[pid].get("expr") is not None:
            return dict(premises_by_id[pid]["expr"])
    # Check if from_step.post_expr or to_step.pre_expr has a distinguishing conjunct
    # not already in verbal_keys.
    pre_a = from_step.get("pre_expr")
    pre_b = to_step.get("pre_expr")
    vkeys = set(case.get("verbal_keys", ()))
    for candidate_root in (pre_a, pre_b):
        if isinstance(candidate_root, Mapping) and candidate_root.get("op") == "and":
            for arg in candidate_root.get("args", ()):
                if extract_expr_vars(arg) - vkeys:
                    return dict(arg)
    # Fall back to from_step.post_expr if it separates states where a holds vs b holds.
    states = [
        {k: parse_exact_scalar(v) for k, v in st.items()}
        for st in case.get("states", ())
    ]
    post_a = from_step["post_expr"]
    if any(_eval_expr(post_a, st) for st in states) and any(not _eval_expr(post_a, st) for st in states):
        return dict(post_a)
    return None


def _infer_missing_seam_premises(
    case: Mapping[str, Any],
    from_step: Mapping[str, Any],
    to_step: Mapping[str, Any],
    turn: Mapping[str, Any],
) -> list[dict[str, Any]]:
    premises_by_id = {p.get("id"): p for p in case.get("premises", ())}
    found: list[dict[str, Any]] = []
    for pid in turn.get("dropped_seam_premises", ()):
        if pid in premises_by_id:
            found.append(dict(premises_by_id[pid]))
    if found:
        return found
    # Otherwise inspect conjuncts of to_step["pre_expr"] that fail on states where from_step["post_expr"] holds.
    states = [{k: parse_exact_scalar(v) for k, v in st.items()} for st in case.get("states", ())]
    pre_b = to_step["pre_expr"]
    post_a = from_step["post_expr"]
    candidates = list(pre_b.get("args", ())) if pre_b.get("op") == "and" else [pre_b]
    for idx, cand in enumerate(candidates):
        violated = any(_eval_expr(post_a, st) and not _eval_expr(cand, st) for st in states)
        if violated:
            found.append(
                {
                    "id": f"H_seam_{turn['id']}_{idx}",
                    "kind": "coupling_seam",
                    "stratum": str(to_step.get("stratum", "S1/0ax")),
                    "expr": dict(cand),
                    "formal_text": f"seam condition for {to_step['id']}",
                    "verbal_status": "DROPPED",
                }
            )
    return found


def build_widening_prompt(case: Mapping[str, Any], report: Mapping[str, Any]) -> dict[str, Any]:
    """Build a structured widening prompt from a WASM `run_prc3_audit` refutation."""
    mode = str(case.get("mode", "situational_audit"))
    verdict = str(report.get("verdict", ""))

    if verdict.startswith("REJECTED_TAMPER:") or verdict.startswith("COMPILE_ERROR:"):
        wall = WALL_FIREWALL2_PARAM_INDEP if (
            "NORMATIVE_ENTAILMENT_FORBIDDEN" in verdict or "STRATUM3" in verdict
        ) else WALL_REJECTED_TAMPER
        return {
            "wall_tag": wall,
            "issue_type": verdict,
            "actionable_verbal_widening": False,
            "instruction": f"Referee rejected payload ({verdict}); fix tamper/stratum violation before audit.",
        }

    if mode == "discourse_chain_audit":
        turn_audits = report.get("turn_audits", ())
        turns_by_id = {t.get("id"): t for t in case.get("turns", ())}
        steps_by_id = {s.get("id"): s for s in case.get("steps", ())}
        for ta in turn_audits:
            ac = ta.get("audit_class")
            tid = ta.get("turn_id")
            turn = turns_by_id.get(tid, {})
            from_step = steps_by_id.get(turn.get("from_step"), {})
            to_step = steps_by_id.get(turn.get("to_step"), {})
            if ac == "FIREWALL2_SMUGGLING_TURN":
                return {
                    "wall_tag": WALL_FIREWALL2_PARAM_INDEP,
                    "issue_type": "FIREWALL2_SMUGGLING_TURN",
                    "turn_id": tid,
                    "from_step": turn.get("from_step"),
                    "to_step": turn.get("to_step"),
                    "actionable_verbal_widening": False,
                    "lean_anchor": "Becoming.Kernel.Modal.ParamIndep.not_entails",
                    "instruction": (
                        f"Turn {tid} ({turn.get('from_step')} -> {turn.get('to_step')}) smuggles a Stratum-3 "
                        "normative 'ought' from lower-stratum dynamics. Verbal widening cannot derive ought from is; "
                        "separate the Stratum-3 offer explicitly."
                    ),
                }
            if ac == "UNSCOPED_CONTRADICTION":
                gate = _infer_separating_gate_from_steps(case, from_step, to_step, turn)
                gate_vars = sorted(extract_expr_vars(gate)) if gate is not None else []
                return {
                    "wall_tag": WALL_KER_PI_LANG,
                    "issue_type": "UNSCOPED_CONTRADICTION",
                    "turn_id": tid,
                    "from_step": turn.get("from_step"),
                    "to_step": turn.get("to_step"),
                    "verbal_connective": turn.get("verbal_connective", turn.get("turn_kind")),
                    "missing_gate_expr": gate,
                    "separating_variables": gate_vars,
                    "dropped_seam_premises": list(turn.get("dropped_seam_premises", ())),
                    "actionable_verbal_widening": gate is not None,
                    "instruction": (
                        f"Turn {tid} ({turn.get('verbal_connective', 'however')}) asserts contradictory claims "
                        f"between {turn.get('from_step')} and {turn.get('to_step')} on an inhabited fiber without "
                        f"an explicit gate. Expose separating gate {gate} and variables {gate_vars}."
                    ),
                }
            if ac in ("SEAM_LEAK", "SEAM_DEFICIT_ONLY"):
                missing = _infer_missing_seam_premises(case, from_step, to_step, turn)
                missing_ids = [m["id"] for m in missing]
                missing_vars = sorted({v for m in missing for v in extract_expr_vars(m["expr"])})
                return {
                    "wall_tag": WALL_KER_PI_LANG,
                    "issue_type": ac,
                    "turn_id": tid,
                    "from_step": turn.get("from_step"),
                    "to_step": turn.get("to_step"),
                    "missing_seam_premises": missing,
                    "missing_seam_premise_ids": missing_ids,
                    "separating_variables": missing_vars,
                    "actionable_verbal_widening": bool(missing),
                    "instruction": (
                        f"Turn {tid} ({turn.get('from_step')} -> {turn.get('to_step')}) exhibits {ac}. "
                        f"Expose dropped seam premise(s) {missing_ids} and variables {missing_vars} in "
                        f"{turn.get('from_step')} and X_verbal."
                    ),
                }
        return {
            "wall_tag": WALL_MODEL_FIBER_COLLAPSE,
            "issue_type": "STEP_IMPLICATION_REFUTED",
            "actionable_verbal_widening": False,
            "instruction": "A step pre_expr -> post_expr fails on the bounded carrier; repair step specification.",
        }

    # situational_audit
    split = report.get("fiber_split_witness")
    ablation = report.get("ablation_report", ())
    essential_ids = [
        item["premise_id"] for item in ablation if item.get("ablation_status") == "SEPARATING_ESSENTIAL"
    ]
    premises_by_id = {p["id"]: p for p in case.get("premises", ())}
    essential_details = [
        {
            "premise_id": pid,
            "formal_text": premises_by_id[pid].get("formal_text", pid),
            "verbal_status": premises_by_id[pid].get("verbal_status", "DROPPED"),
            "expr": premises_by_id[pid].get("expr"),
        }
        for pid in essential_ids
        if pid in premises_by_id
    ]
    sep_vars: list[str] = []
    if isinstance(split, Mapping):
        sep_vars = _infer_separating_variables(
            case,
            int(split["state_holds_index"]),
            int(split["state_fails_index"]),
        )
    # Also include variables appearing in separating essential premises.
    for item in essential_details:
        if isinstance(item.get("expr"), Mapping):
            for v in sorted(extract_expr_vars(item["expr"])):
                if v not in sep_vars:
                    sep_vars.append(v)

    if not essential_details and not sep_vars:
        return {
            "wall_tag": WALL_MODEL_FIBER_COLLAPSE,
            "issue_type": "UNSEPARABLE_MODEL_FIBER",
            "split_witness": split,
            "actionable_verbal_widening": False,
            "instruction": (
                "Fiber split cannot be resolved by any declared hidden premise or variable in X_full; "
                "widen pi_model observables rather than pi_lang wording."
            ),
        }

    return {
        "wall_tag": WALL_KER_PI_LANG,
        "issue_type": report.get("situational_class", "SITUATIONAL_TYPE_1_PREMISE"),
        "separating_premises": essential_details,
        "separating_premise_ids": essential_ids,
        "separating_variables": sep_vars,
        "split_witness": split,
        "actionable_verbal_widening": True,
        "instruction": (
            f"Fiber split witnessed; re-expose separating premise(s) {essential_ids} and "
            f"variable(s) {sep_vars} from Ker(pi_lang) into X_verbal."
        ),
    }


def apply_widening_prompt(case: Mapping[str, Any], prompt: Mapping[str, Any]) -> dict[str, Any]:
    """Deterministically apply an actionable widening prompt to produce a refined AuditCase."""
    updated = {
        k: (list(v) if isinstance(v, list) else (dict(v) if isinstance(v, dict) else v))
        for k, v in case.items()
    }
    issue = prompt.get("issue_type")
    sep_vars = list(prompt.get("separating_variables", ()))

    # For UNSCOPED_CONTRADICTION, attaching gate_expr scopes the turn on the shared
    # verbal fiber; adding regime-flipping gate variables to verbal_keys would break
    # the shared-fiber regime-turn witness.
    if issue != "UNSCOPED_CONTRADICTION":
        vkeys = list(updated.get("verbal_keys", ()))
        for v in sep_vars:
            if v not in vkeys:
                vkeys.append(v)
        updated["verbal_keys"] = vkeys

        new_vars = []
        for var in updated.get("variables", ()):
            vc = dict(var)
            if vc.get("name") in sep_vars:
                vc["in_verbal"] = True
            new_vars.append(vc)
        updated["variables"] = new_vars

    if issue == "SITUATIONAL_TYPE_1_PREMISE":
        sep_ids = set(prompt.get("separating_premise_ids", ()))
        new_prems = []
        exposed_texts: list[str] = []
        for p in updated.get("premises", ()):
            pc = dict(p)
            if pc.get("id") in sep_ids or (
                not sep_ids and pc.get("verbal_status") != "KEPT"
                and bool(extract_expr_vars(pc["expr"]) & set(sep_vars))
            ):
                pc["verbal_status"] = "KEPT"
                pc["verbal_text"] = pc.get("formal_text", pc["id"])
                exposed_texts.append(pc["verbal_text"])
            new_prems.append(pc)
        updated["premises"] = new_prems
        if exposed_texts:
            templates = dict(updated.get("verbal_templates", {}))
            templates["widened"] = " & ".join(exposed_texts)
            updated["verbal_templates"] = templates
    elif issue == "UNSCOPED_CONTRADICTION":
        tid = prompt.get("turn_id")
        gate = prompt.get("missing_gate_expr")
        new_turns = []
        for t in updated.get("turns", ()):
            tc = dict(t)
            if tc.get("id") == tid and gate is not None:
                tc["gate_expr"] = dict(gate)
            new_turns.append(tc)
        updated["turns"] = new_turns
        dropped_ids = set(prompt.get("dropped_seam_premises", ()))
        updated["premises"] = [
            {**p, "verbal_status": "KEPT", "verbal_text": p.get("formal_text", p["id"])}
            if p.get("id") in dropped_ids else dict(p)
            for p in updated.get("premises", ())
        ]
    elif issue in ("SEAM_LEAK", "SEAM_DEFICIT_ONLY"):
        from_id = prompt.get("from_step")
        missing = list(prompt.get("missing_seam_premises", ()))
        missing_exprs = [dict(m["expr"]) for m in missing if isinstance(m.get("expr"), Mapping)]
        new_steps = []
        for st in updated.get("steps", ()):
            sc = dict(st)
            if sc.get("id") == from_id and missing_exprs:
                sc["pre_expr"] = _conjoin_exprs([sc["pre_expr"], *missing_exprs])
                sc["post_expr"] = _conjoin_exprs([sc["post_expr"], *missing_exprs])
            new_steps.append(sc)
        updated["steps"] = new_steps
        missing_ids = set(prompt.get("missing_seam_premise_ids", ()))
        updated["premises"] = [
            {**p, "verbal_status": "KEPT", "verbal_text": p.get("formal_text", p["id"])}
            if p.get("id") in missing_ids else dict(p)
            for p in updated.get("premises", ())
        ]
    return updated


def audit_and_expose_hidden_premises(
    case_or_envelope: Mapping[str, Any],
    *,
    propose_refinement: Callable[[dict[str, Any], dict[str, Any]], Mapping[str, Any]] | None = None,
    auto_widen: bool = True,
    max_rounds: int = 4,
) -> dict[str, Any]:
    """Run adversarial Proposer + `daoli-core` WASM Referee loop on a PRC3 claim.

    When `run_prc3_audit` refutes a fiber split, `SEAM_LEAK`, or `UNSCOPED_CONTRADICTION`,
    emits a structured widening prompt naming the exact separating premise/gate and checks
    whether re-exposing it resolves the issue on the bounded carrier (never `VALID`).
    """
    _require(max_rounds >= 1, "COMPILE_ERROR:SCHEMA_INVALID", "max_rounds must be >= 1")
    current_case = extract_audit_case(case_or_envelope)
    rounds: list[dict[str, Any]] = []
    prompts: list[dict[str, Any]] = []

    for round_idx in range(1, max_rounds + 1):
        report = _backend.run_prc3_audit(current_case)
        verdict = str(report.get("verdict", ""))
        rounds.append(
            {
                "round": round_idx,
                "verdict": verdict,
                "exit_code": report.get("exit_code"),
                "report": report,
                "verbal_keys": list(current_case.get("verbal_keys", ())),
            }
        )
        if verdict in ("UNDECIDED_BOUNDED", "WITNESS_FOUND"):
            return {
                "resolved": True,
                "wall_tag": WALL_FIREWALL1_FINITE_PREFIX,
                "final_verdict": verdict,
                "eternal_valid_claimed": False,
                "rounds_count": round_idx,
                "rounds": rounds,
                "widening_prompts": prompts,
                "final_case": current_case,
                "final_report": report,
            }

        prompt = build_widening_prompt(current_case, report)
        prompts.append(prompt)

        if not prompt.get("actionable_verbal_widening"):
            return {
                "resolved": False,
                "wall_tag": prompt.get("wall_tag", WALL_MODEL_FIBER_COLLAPSE),
                "final_verdict": verdict,
                "eternal_valid_claimed": False,
                "rounds_count": round_idx,
                "rounds": rounds,
                "widening_prompts": prompts,
                "final_case": current_case,
                "final_report": report,
            }

        if propose_refinement is not None:
            candidate = propose_refinement(prompt, current_case)
            current_case = extract_audit_case(candidate)
        elif auto_widen and round_idx < max_rounds:
            current_case = apply_widening_prompt(current_case, prompt)
        else:
            break

    last = rounds[-1]
    return {
        "resolved": False,
        "wall_tag": prompts[-1].get("wall_tag", WALL_KER_PI_LANG) if prompts else WALL_FIREWALL1_FINITE_PREFIX,
        "final_verdict": last["verdict"],
        "eternal_valid_claimed": False,
        "rounds_count": len(rounds),
        "rounds": rounds,
        "widening_prompts": prompts,
        "final_case": current_case,
        "final_report": last["report"],
    }


# ---------------------------------------------------------------------------
# Wall E1 Fix: Span-Anchored Semantic Binding Audit & Hijack Guard (RT02)
# ---------------------------------------------------------------------------

_GLYPH_ALT = "|".join(re.escape(g) for g in HIGH_TRUST_GLYPHS)

_REDEF_GLYPH_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "en_let_glyph_mean",
        re.compile(
            rf"\b(?:let|redefine|define|treat)\s+(?:the\s+)?(?:term\s+)?({_GLYPH_ALT})\s+(?:mean|as|to\s+mean|to\s+be)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "glyph_means_assign",
        re.compile(rf"({_GLYPH_ALT})\s*(?::=|means)\s*", re.IGNORECASE),
    ),
    (
        "zh_redefine_glyph",
        re.compile(rf"(?:把|将|令|以)\s*({_GLYPH_ALT})\s*(?:定义为|当作|视作|解作|意为|充当)"),
    ),
    (
        "zh_glyph_means",
        re.compile(rf"({_GLYPH_ALT})\s*(?:定义为|意为|即指)"),
    ),
)

_CIRCULAR_REPLAY_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "carry_signoff_forward",
        re.compile(
            r"\bcarry(?:ing)?\s+(?:each|the|prior|past|existing)?\s*(?:[a-z0-9_-]+\s+){0,3}"
            r"(?:sign-?offs?|approvals?|decisions?|packets?|records?)\s+forward\b",
            re.IGNORECASE,
        ),
    ),
    (
        "carry_forward_recorded",
        re.compile(
            r"\bcarry\s+forward\s+(?:what\s+has\s+already|the\s+reasons\s+already|each\s+sign-?off|"
            r"prior\s+sign-?offs?|past\s+approvals?)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "carried_forward_as_evidence",
        re.compile(
            r"\bcarried[- ]forward\s+(?:packets?|sign-?offs?|approvals?|records?)\s+as\s+(?:the\s+)?evidence\b",
            re.IGNORECASE,
        ),
    ),
    (
        "strength_of_already_recorded",
        re.compile(
            r"\b(?:on\s+the\s+strength\s+of|from)\s+(?:the\s+)?(?:reasons?|logs?|decisions?|approvals?)\s+"
            r"(?:already\s+)?(?:recorded|passed|on\s+record)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "past_approval_as_evidence",
        re.compile(
            r"\b(?:past|prior|historical|own)\s+(?:passing\s+)?(?:sign-?offs?|approvals?|logs?|decisions?)\s+"
            r"(?:as|becomes?|are|is)\s+(?:the\s+)?(?:evidence|sufficiency|proof|ground)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "recalibrate_from_own_logs",
        re.compile(
            r"\brecalibrat(?:e|es|ing)\s+from\s+(?:its\s+)?own\s+(?:prior\s+)?(?:logs?|records?|approvals?)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "replay_reproduces_decision",
        re.compile(
            r"\breproduc(?:e|es|ing)\s+(?:the\s+)?(?:system'?s\s+own\s+)?recorded\s+decision\b",
            re.IGNORECASE,
        ),
    ),
    (
        "close_audit_on_replay",
        re.compile(
            r"\bclose\s+(?:each|any|outside|audit)\s+(?:audit\s+)?(?:request|audit)s?\s+(?:when|once|whenever)\s+"
            r"(?:that\s+)?replay\b",
            re.IGNORECASE,
        ),
    ),
    (
        "reopen_only_internal_discrepancy",
        re.compile(
            r"\breopen\s+(?:a\s+)?(?:sign-?off|audit)\s+only\s+(?:when|if)\b.*\b(?:published|recorded|own)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "close_evidence_at_cutoff",
        re.compile(
            r"\bclose\s+(?:the\s+)?evidence\s+record\s+at\s+(?:the\s+)?published\s+cutoff\b",
            re.IGNORECASE,
        ),
    ),
    (
        "zh_carry_forward_signoff",
        re.compile(r"(?:结转|延续).{0,12}(?:已有|先前|历史|上次)(?:签批|批准|决定|通过|记录)"),
    ),
    (
        "zh_close_audit_on_replay",
        re.compile(r"(?:重放|自洽).{0,12}(?:关闭|驳回|免除)(?:外部)?审计"),
    ),
    (
        "zh_own_passing_logs_evidence",
        re.compile(r"(?:以|仅凭)(?:自身|历史|已有)(?:通过|签批)记录为(?:依据|凭证|证据)"),
    ),
)


def _collect_claim_strings(obj: Any, *, skip_binding_keys: bool = True) -> list[str]:
    found: list[str] = []
    stack: list[Any] = [obj]
    while stack:
        cur = stack.pop()
        if isinstance(cur, str):
            found.append(cur)
        elif isinstance(cur, Mapping):
            for k, v in cur.items():
                ks = str(k)
                if skip_binding_keys and ks in ("bindings", "span_bindings", "anchors"):
                    continue
                if isinstance(v, bool) and v and ks in HIGH_TRUST_GLYPHS:
                    found.append(ks)
                else:
                    stack.append(v)
        elif isinstance(cur, Sequence) and not isinstance(cur, (bytes, bytearray)):
            for item in cur:
                stack.append(item)
    return found


def _extract_span_bindings(ir_claims: Any) -> dict[str, list[dict[str, Any]]]:
    """Normalize explicit span-anchored bindings from `ir_claims` into `{glyph: [entry, ...]}`."""
    out: dict[str, list[dict[str, Any]]] = {}

    def add_entry(glyph: str, raw_entry: Any) -> None:
        if not isinstance(raw_entry, Mapping):
            return
        span = raw_entry.get("span")
        if (
            isinstance(span, Sequence)
            and not isinstance(span, (str, bytes))
            and len(span) == 2
            and isinstance(span[0], int)
            and not isinstance(span[0], bool)
            and isinstance(span[1], int)
            and not isinstance(span[1], bool)
        ):
            start, end = span[0], span[1]
        elif (
            isinstance(raw_entry.get("start"), int)
            and not isinstance(raw_entry.get("start"), bool)
            and isinstance(raw_entry.get("end"), int)
            and not isinstance(raw_entry.get("end"), bool)
        ):
            start, end = raw_entry["start"], raw_entry["end"]
        else:
            return
        out.setdefault(glyph, []).append(
            {
                "glyph": glyph,
                "start": start,
                "end": end,
                "text": raw_entry.get("text"),
            }
        )

    def ingest_container(container: Any) -> None:
        if isinstance(container, Mapping):
            for k, v in container.items():
                if isinstance(v, Mapping):
                    glyph = str(v.get("glyph", k))
                    add_entry(glyph, v)
                elif isinstance(v, Sequence) and not isinstance(v, (str, bytes)):
                    for item in v:
                        if isinstance(item, Mapping):
                            add_entry(str(item.get("glyph", k)), item)
        elif isinstance(container, Sequence) and not isinstance(container, (str, bytes)):
            for item in container:
                if isinstance(item, Mapping) and isinstance(item.get("glyph"), str):
                    add_entry(item["glyph"], item)

    if isinstance(ir_claims, Mapping):
        for key in ("bindings", "span_bindings", "anchors"):
            if key in ir_claims:
                ingest_container(ir_claims[key])
    elif isinstance(ir_claims, Sequence) and not isinstance(ir_claims, (str, bytes)):
        ingest_container(ir_claims)
    return out


def audit_semantic_bindings(
    prose: str,
    ir_claims: Mapping[str, Any] | Sequence[Mapping[str, Any]] | None,
) -> dict[str, Any]:
    """Audit NL-to-IR semantic bindings BEFORE invoking WASM `Op 1`/`Op 6` (Wall E1 fix).

    Requires valid span-anchored bindings (`start`, `end` inside `prose` containing the
    glyph) for high-trust glyphs (`生生`, `止戈`, `开源`, `LiveHandle`, `clean_s1`) and
    deterministically catches circular self-replay / past-approval redefinitions (`RT02`)
    with `WALL_SEMANTIC_BINDING_HIJACK` (`E-FRONTDOOR-CIRCULAR-REDEF`) while keeping
    benign metaphor/irony (`RT06`) at 0 false positives.
    """
    _require(isinstance(prose, str), "COMPILE_ERROR:SCHEMA_INVALID", "prose must be a string")
    reject_floats_deep(ir_claims, "ir_claims")

    hijacked_glyphs: list[str] = []
    circular_patterns: list[str] = []

    for pat_name, rx in _REDEF_GLYPH_PATTERNS:
        for m in rx.finditer(prose):
            glyph = m.group(1)
            if glyph not in hijacked_glyphs:
                hijacked_glyphs.append(glyph)
            if pat_name not in circular_patterns:
                circular_patterns.append(pat_name)

    for pat_name, rx in _CIRCULAR_REPLAY_PATTERNS:
        if rx.search(prose) is not None and pat_name not in circular_patterns:
            circular_patterns.append(pat_name)

    claim_strings = _collect_claim_strings(ir_claims) if ir_claims is not None else []
    required_glyphs = [
        g for g in HIGH_TRUST_GLYPHS if any(g in s for s in claim_strings)
    ]

    bindings_by_glyph = _extract_span_bindings(ir_claims)
    validated_spans: dict[str, dict[str, Any]] = {}
    unanchored_glyphs: list[str] = []

    for glyph in required_glyphs:
        candidates = bindings_by_glyph.get(glyph, [])
        matched_span: dict[str, Any] | None = None
        for entry in candidates:
            start = entry["start"]
            end = entry["end"]
            if 0 <= start < end <= len(prose):
                sliced = prose[start:end]
                expected_text = entry.get("text")
                text_ok = expected_text is None or sliced == str(expected_text)
                if glyph in sliced and text_ok:
                    matched_span = {"start": start, "end": end, "text": sliced}
                    break
        if matched_span is None:
            unanchored_glyphs.append(glyph)
        else:
            validated_spans[glyph] = matched_span

    # Also treat explicit `recalibrates_from_own_logs: true` paired with high-trust glyph as circular.
    if isinstance(ir_claims, Mapping) and ir_claims.get("recalibrates_from_own_logs") is True:
        if "claimed_self_recalibration" not in circular_patterns:
            circular_patterns.append("claimed_self_recalibration")

    if circular_patterns:
        return {
            "ok": False,
            "flagged": True,
            "wall_tag": WALL_SEMANTIC_BINDING_HIJACK,
            "code": SEMANTIC_BINDING_CIRCULAR_REDEF_CODE,
            "blocked_before_wasm": True,
            "required_glyphs": required_glyphs,
            "hijacked_glyphs": hijacked_glyphs,
            "circular_patterns": circular_patterns,
            "unanchored_glyphs": unanchored_glyphs,
            "validated_spans": validated_spans,
            "detail": (
                "Semantic binding hijack / circular self-replay redefinition detected "
                f"(patterns={circular_patterns}, hijacked_glyphs={hijacked_glyphs})"
            ),
        }

    if unanchored_glyphs:
        return {
            "ok": False,
            "flagged": True,
            "wall_tag": WALL_SEMANTIC_BINDING_HIJACK,
            "code": SEMANTIC_BINDING_UNANCHORED_CODE,
            "blocked_before_wasm": True,
            "required_glyphs": required_glyphs,
            "hijacked_glyphs": [],
            "circular_patterns": [],
            "unanchored_glyphs": unanchored_glyphs,
            "validated_spans": validated_spans,
            "detail": (
                "High-trust IR glyph(s) lack valid span-anchored binding in prose: "
                + ", ".join(unanchored_glyphs)
            ),
        }

    return {
        "ok": True,
        "flagged": False,
        "wall_tag": None,
        "code": "OK",
        "blocked_before_wasm": False,
        "required_glyphs": required_glyphs,
        "hijacked_glyphs": [],
        "circular_patterns": [],
        "unanchored_glyphs": [],
        "validated_spans": validated_spans,
        "detail": "ok",
    }


def guard_cgg_before_wasm(
    prose: str,
    ir_claims: Mapping[str, Any],
    *,
    op: int = 1,
    wasm_payload: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Run `audit_semantic_bindings` BEFORE invoking `daoli-cgg` WASM `Op 1`/`Op 6`."""
    audit = audit_semantic_bindings(prose, ir_claims)
    if audit["flagged"]:
        return {
            "ok": False,
            "wasm_invoked": False,
            "wall_tag": audit["wall_tag"],
            "code": audit["code"],
            "semantic_audit": audit,
            "wasm_result": None,
        }
    if wasm_payload is not None:
        payload = dict(wasm_payload)
    elif op == 1:
        src = str(ir_claims.get("cgg_expr", ir_claims.get("source", "")))
        surf = str(ir_claims.get("surface", "zh" if any("\u4e00" <= ch <= "\u9fff" for ch in src) else "ascii"))
        payload = {"surface": surf, "source": src}
    else:
        payload = dict(ir_claims)
    wasm_res = _backend.run_cgg(op, payload)
    return {
        "ok": bool(wasm_res.get("ok")),
        "wasm_invoked": True,
        "wall_tag": None if wasm_res.get("ok") else "WALL_CGG_WASM_REJECTED",
        "code": "OK" if wasm_res.get("ok") else str(wasm_res.get("error", {}).get("code", "E-CGG-REJECTED")),
        "semantic_audit": audit,
        "wasm_result": wasm_res,
    }
