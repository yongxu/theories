"""Role-typed Chinese construction grammar (`daoli-core` WASM Op 1 compat facade).

Preserves the immutable public AST/wire schema, iterative tri-surface printers,
Wall 3 role/enum tables, and all 115 top-level exports while delegating parsing,
elaboration, scope checks, lowering, and finite evaluation to `daoli_core_wasm` Op 1.
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass, fields, replace
from enum import Enum
from fractions import Fraction
from pathlib import Path as _Path
from typing import Any

from daoli import canonical_lexicon as _cl
from daoli.wasm_client import (
    encode_json_no_floats as _encode_json_no_floats,
    invoke_module as _invoke_module,
)

_REPO_ROOT = _Path(__file__).resolve().parent.parent

MAX_SOURCE_BYTES = 1_048_576
MAX_TOKENS = 65_536
MAX_NESTING = 256
MAX_LITERAL_DIGITS = 1_024


class RoleKind(str, Enum):
    ENTITY = "entity"
    COUNT_MEASURE = "count_measure"
    SCALE_MEASURE = "scale_measure"
    STATE = "state"
    RESULT_STATE = "result_state"
    ACTION = "action"
    RELATION = "relation"
    PROPOSITION = "proposition"
    OTHER = "other"


class RoleSlot(str, Enum):
    SUBJECT = "subject"
    AGENT = "agent"
    PATIENT = "patient"
    MEANS = "means"
    TARGET = "target"
    LIVE = "live"
    SUMMARY = "summary"
    CTX = "ctx"
    REL = "rel"
    STEP_REL = "step_rel"
    SRC = "src"
    DST = "dst"
    SCALE = "scale"
    LEFT = "left"
    RIGHT = "right"
    HEAD = "head"
    MOD = "mod"
    PRED = "pred"
    DOMAIN = "domain"
    BODY = "body"
    ARG = "arg"
    RESULT = "result"
    VALUE = "value"


class ConstructionKind(str, Enum):
    MODIFY = "modify"
    OBJECT = "object"
    SUBJECT_PRED = "subject_pred"
    RESULTATIVE = "resultative"
    COORDINATE = "coordinate"


class ParticleKind(str, Enum):
    ZHI = "zhi"
    SUO = "suo"
    ZHE = "zhe"
    KE = "ke"
    SHOU = "shou"
    YI = "yi"
    YU = "yu"
    YU_CHI = "yu_chi"
    YAN = "yan"
    ZI = "zi"
    ZHI_DST = "zhi_dst"
    RUO = "ruo"
    ZE = "ze"
    JI = "ji"
    BU = "bu"
    FEI = "fei"
    WU = "wu"
    MI = "mi"
    FAN = "fan"
    YOU = "you"
    ER = "er"
    QIE = "qie"
    HUO = "huo"
    YU_WITH = "yu_with"
    IFF_END = "iff_end"
    IFF_INFIX = "iff_infix"
    BU_YU = "bu_yu"
    YU_GT = "yu_gt"
    BU_JI = "bu_ji"
    TONG_YU = "tong_yu"
    XIANG_TONG = "xiang_tong"
    BI_HE = "bi_he"
    JU = "ju"
    BU_JU = "bu_ju"


class ErrorCode(str, Enum):
    ENCODING = "E-ENCODING"
    TOKEN = "E-TOKEN"
    SYNTAX = "E-SYNTAX"
    TRAILING = "E-TRAILING"
    LIMIT = "E-LIMIT"
    MANIFEST = "E-MANIFEST"
    ALIAS_CONFLICT = "E-ALIAS-CONFLICT"
    UNKNOWN_NAME = "E-UNKNOWN-NAME"
    SCOPE = "E-SCOPE"
    SEGMENTATION = "E-SEGMENTATION"
    CONSTR_ILL_TYPED = "E-CONSTR-ILL-TYPED"
    HEAD_KIND_MISMATCH = "E-HEAD-KIND-MISMATCH"
    CONSTR_AMBIG = "E-CONSTR-AMBIG"
    PARTICLE_TYPE = "E-PARTICLE-TYPE"
    DUP_ASPECT = "E-DUP-ASPECT"
    ROLE_MISSING = "E-ROLE-MISSING"
    ROLE_DUP = "E-ROLE-DUP"
    ROLE_UNKNOWN = "E-ROLE-UNKNOWN"
    ROLE_TYPE = "E-ROLE-TYPE"
    SCALE = "E-SCALE"
    ARITY = "E-ARITY"
    BINDER_TYPE = "E-BINDER-TYPE"
    CONTEXT_REQUIRED = "E-CONTEXT-REQUIRED"
    BODY_MISMATCH = "E-BODY-MISMATCH"
    UNSUPPORTED_LOWERING = "E-UNSUPPORTED-LOWERING"
    DIV_ZERO = "E-DIV-ZERO"


Totality = _cl.Totality


class DiagnosticSeverity(str, Enum):
    ERROR = "error"
    WARNING = "warning"


@dataclass(frozen=True, slots=True)
class NamedTy:
    id: str


@dataclass(frozen=True, slots=True)
class IndexTy:
    family: str
    indices: tuple[Expr, ...]


@dataclass(frozen=True, slots=True)
class Param:
    role: RoleSlot
    ty: Ty


@dataclass(frozen=True, slots=True)
class FnTy:
    params: tuple[Param, ...]
    ret: Ty


@dataclass(frozen=True, slots=True)
class Global:
    id: str


@dataclass(frozen=True, slots=True)
class Bound:
    index: int


@dataclass(frozen=True, slots=True)
class Rat:
    num: str
    den: str


@dataclass(frozen=True, slots=True)
class Binding:
    role: RoleSlot
    value: Expr


@dataclass(frozen=True, slots=True)
class Apply:
    fn: Term
    bindings: tuple[Binding, ...]


@dataclass(frozen=True, slots=True)
class Quant:
    universal: bool
    domain: Ty
    body: Prop


@dataclass(frozen=True, slots=True)
class Hyp:
    proposition: Prop
    binds_proof: bool


@dataclass(frozen=True, slots=True)
class Telescope:
    premises: tuple[Hyp, ...]
    conclusion: Prop


@dataclass(frozen=True, slots=True)
class Term:
    node: TermNode


@dataclass(frozen=True, slots=True)
class Prop:
    node: PropNode


@dataclass(frozen=True, slots=True)
class Alias:
    namespace: str
    spelling: str


@dataclass(frozen=True, slots=True)
class CoordFamily:
    family: str
    member: str
    pole: int


@dataclass(frozen=True, slots=True)
class Endpoint:
    axis: str
    carrier: Ty


@dataclass(frozen=True, slots=True)
class ConceptDecl:
    id: str
    kind: RoleKind
    ty: Ty
    aliases: tuple[Alias, ...]
    genus: str | None
    head_interface: str | None
    count_domain: Ty | None
    gradable: bool
    changes_patient: bool
    theme: RoleSlot | None
    subject_views: tuple[RoleSlot, ...]
    endpoint: Endpoint | None
    coord: CoordFamily | None


@dataclass(frozen=True, slots=True)
class AssocFacet:
    id: str
    modifier_genus: str
    head_genus: str


@dataclass(frozen=True, slots=True)
class Spelling:
    namespace: str
    text: str
    operator: str
    index_roles: tuple[RoleSlot, ...]
    arg_roles: tuple[RoleSlot, ...]


@dataclass(frozen=True, slots=True)
class Scope:
    declarations: tuple[ConceptDecl, ...]
    facets: tuple[AssocFacet, ...]
    spellings: tuple[Spelling, ...]
    subtype_edges: tuple[tuple[str, str], ...]
    topic: Expr | None
    binder_default: Ty | None


@dataclass(frozen=True, slots=True)
class Span:
    start_byte: int
    end_byte: int


@dataclass(frozen=True, slots=True)
class ConstructionParse:
    kind: ConstructionKind
    witness: str
    focus: RoleSlot | None
    value: Expr
    ty: Ty


@dataclass(frozen=True, slots=True)
class GrammarDiagnostic:
    code: ErrorCode
    primary: Span
    related: tuple[Span, ...]
    candidates: tuple[ConstructionParse, ...]
    detail: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class ConstructorDecl:
    id: str
    fields: tuple[Param, ...]


@dataclass(frozen=True, slots=True)
class InductiveDecl:
    id: str
    params: tuple[Param, ...]
    constructors: tuple[ConstructorDecl, ...]


@dataclass(frozen=True, slots=True)
class FunctionDecl:
    id: str
    params: tuple[Param, ...]
    ret: Ty
    body: Expr
    totality: Totality


@dataclass(frozen=True, slots=True)
class TokenDisambiguationEntry:
    token: str
    grammar: str
    alternative: str


@dataclass(frozen=True, slots=True)
class CulturalAdvisory:
    spelling: str
    severity: DiagnosticSeverity
    message: str


@dataclass(frozen=True, slots=True)
class ElaboratedResult:
    ast: Expr
    ty: Ty
    math: str
    zh: str
    ascii: str
    advisories: tuple[CulturalAdvisory, ...]


Ty = NamedTy | IndexTy | FnTy
TermNode = Global | Bound | Rat | Apply
PropNode = Global | Bound | Apply | Quant | Telescope
Expr = Term | Prop
Phase4b = InductiveDecl | FunctionDecl

E = ErrorCode
S = RoleSlot
K = ConstructionKind
RK = RoleKind
ORIGIN = Span(0, 0)
PROP = NamedTy("Prop")
SCALE = NamedTy("Scale")
NUMBER = NamedTy("Rat")

CANONICAL_TOKEN_DISAMBIGUATION = tuple(
    TokenDisambiguationEntry(*row) for row in _cl.CANONICAL_TOKEN_DISAMBIGUATION_ROWS
)
CULTURAL_COLLISION_ADVISORIES = tuple(
    CulturalAdvisory(s, DiagnosticSeverity.WARNING, "Also has an established lexical reading.")
    for s in _cl.CULTURAL_COLLISION_SPELLINGS
)


def check_cultural_advisories(spellings: tuple[str, ...]) -> tuple[CulturalAdvisory, ...]:
    return tuple(a for a in CULTURAL_COLLISION_ADVISORIES if a.spelling in spellings)


def byte_span_to_line_col(source: str, span: Span) -> dict[str, int]:
    data = source.encode("utf-8")
    if not 0 <= span.start_byte <= span.end_byte <= len(data):
        raise ValueError("invalid UTF-8 span")

    def point(n: int) -> tuple[int, int]:
        prefix = data[:n].decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
        return prefix.count("\n") + 1, len(prefix.rsplit("\n", 1)[-1]) + 1

    line, col = point(span.start_byte)
    end_line, end_col = point(span.end_byte)
    return {"start_line": line, "start_col": col, "end_line": end_line, "end_col": end_col}


_RECORDS = {
    "NamedTy": (NamedTy, "str"),
    "IndexTy": (IndexTy, "str Expr*"),
    "Param": (Param, "RoleSlot Ty"),
    "FnTy": (FnTy, "Param* Ty"),
    "Global": (Global, "str"),
    "Bound": (Bound, "uint"),
    "Rat": (Rat, "str str"),
    "Binding": (Binding, "RoleSlot Expr"),
    "Apply": (Apply, "Term Binding*"),
    "Quant": (Quant, "bool Ty Prop"),
    "Hyp": (Hyp, "Prop bool"),
    "Telescope": (Telescope, "Hyp* Prop"),
    "Term": (Term, "TermNode"),
    "Prop": (Prop, "PropNode"),
    "Alias": (Alias, "str str"),
    "CoordFamily": (CoordFamily, "str str int"),
    "Endpoint": (Endpoint, "str Ty"),
    "ConceptDecl": (ConceptDecl, "str RoleKind Ty Alias* str? str? Ty? bool bool RoleSlot? RoleSlot* Endpoint? CoordFamily?"),
    "AssocFacet": (AssocFacet, "str str str"),
    "Spelling": (Spelling, "str str str RoleSlot* RoleSlot*"),
    "Scope": (Scope, "ConceptDecl* AssocFacet* Spelling* Edges Expr? Ty?"),
    "Span": (Span, "uint uint"),
    "ConstructionParse": (ConstructionParse, "ConstructionKind str RoleSlot? Expr Ty"),
    "GrammarDiagnostic": (GrammarDiagnostic, "ErrorCode Span Span* ConstructionParse* str*"),
    "ConstructorDecl": (ConstructorDecl, "str Param*"),
    "InductiveDecl": (InductiveDecl, "str Param* ConstructorDecl*"),
    "FunctionDecl": (FunctionDecl, "str Param* Ty Expr Totality"),
    "TokenDisambiguationEntry": (TokenDisambiguationEntry, "str str str"),
    "CulturalAdvisory": (CulturalAdvisory, "str DiagnosticSeverity str"),
    "ElaboratedResult": (ElaboratedResult, "Expr Ty str str str CulturalAdvisory*"),
}
_SUMS = {
    "Ty": "NamedTy IndexTy FnTy".split(),
    "TermNode": "Global Bound Rat Apply".split(),
    "PropNode": "Global Bound Apply Quant Telescope".split(),
    "Expr": "Term Prop".split(),
    "Phase4b": "InductiveDecl FunctionDecl".split(),
}
_VARIANTS = frozenset(tag for names in _SUMS.values() for tag in names)
_ENUMS = {cls.__name__: cls for cls in (RoleKind, RoleSlot, ConstructionKind, ParticleKind, ErrorCode, Totality, DiagnosticSeverity)}


class _Failure(ValueError):
    def __init__(self, code: ErrorCode, span: Span = ORIGIN, *detail: str):
        super().__init__(code.value)
        self.diag = GrammarDiagnostic(code, span, (), (), detail)


def _rat(value: Fraction) -> Rat:
    return Rat(str(value.numerator), str(value.denominator))


def _fraction(r: Rat) -> Fraction:
    if len(r.num) + len(r.den) > 2 * MAX_LITERAL_DIGITS + 1 or r.den == "0":
        raise ValueError("invalid rational literal")
    return Fraction(int(r.num), int(r.den))


def _wire_record(cls, values):
    obj = cls(*values)
    if isinstance(obj, IndexTy) and not obj.indices:
        raise ValueError("empty type indices")
    if isinstance(obj, Rat) and _rat(_fraction(obj)) != obj:
        raise ValueError("noncanonical rational")
    if isinstance(obj, (Apply, FnTy)):
        entries = obj.bindings if isinstance(obj, Apply) else obj.params
        if not entries or len({e.role for e in entries}) != len(entries):
            raise ValueError("empty or repeated role vector")
    if isinstance(obj, Apply) and not isinstance(obj.fn, Term):
        raise ValueError("a proposition cannot be applied as a function")
    return obj


def _decode(kind, raw):
    tasks = [("read", kind, raw, 0)]
    results = []
    while tasks:
        action, kind, raw, depth = tasks.pop()
        if action == "build":
            count = raw
            values = results[-count:] if count else []
            if count:
                del results[-count:]
            if kind in ("array", "edges"):
                if kind == "edges" and any(len(e) != 2 for e in values):
                    raise ValueError("expected ordered pair")
                results.append(tuple(values))
            else:
                results.append(_wire_record(_RECORDS[kind][0], values))
            continue
        if depth > 8 * MAX_NESTING + 16:
            raise _Failure(E.LIMIT)
        if kind.endswith("?"):
            if raw is None:
                results.append(None)
                continue
            kind = kind[:-1]
        if kind == "Edges" or kind.endswith("*"):
            if type(raw) is not list:
                raise ValueError("expected array")
            tasks.append(("build", "edges" if kind == "Edges" else "array", len(raw), depth))
            item_kind = "str*" if kind == "Edges" else kind[:-1]
            tasks.extend(("read", item_kind, v, depth + 1) for v in reversed(raw))
        elif kind in _ENUMS:
            results.append(_ENUMS[kind](raw))
        elif kind in {"str", "bool", "int", "uint"}:
            if type(raw) is not {"str": str, "bool": bool, "int": int, "uint": int}[kind]:
                raise ValueError("invalid " + kind)
            if kind == "uint" and not 0 <= raw <= 0xFFFFFFFF:
                raise ValueError("invalid u32")
            if kind == "str":
                raw.encode("utf-8", "strict")
            results.append(raw)
        else:
            if type(raw) is not dict:
                raise ValueError("expected record: " + kind)
            if kind in _SUMS:
                tag = raw.get("tag")
                if type(tag) is not str or tag not in _SUMS[kind]:
                    raise ValueError("invalid " + kind + " tag")
                kind = tag
            cls, layout = _RECORDS[kind]
            keys = [f.name for f in fields(cls)]
            tagged = kind in _VARIANTS
            if set(raw) != set(keys) | ({"tag"} if tagged else set()):
                raise ValueError("unexpected/missing " + kind + " fields")
            if tagged and raw["tag"] != kind:
                raise ValueError("wrong variant")
            tasks.append(("build", kind, len(keys), depth))
            members = zip(reversed(keys), reversed(layout.split()), strict=True)
            tasks.extend(("read", t, raw[key], depth + 1) for key, t in members)
    return results[0]


def _encode(obj):
    root = [None]
    tasks = [(root, 0, obj, 0)]
    while tasks:
        parent, key, obj, depth = tasks.pop()
        if depth > 8 * MAX_NESTING + 16:
            raise _Failure(E.LIMIT)
        if isinstance(obj, Enum):
            parent[key] = obj.value
        elif type(obj) is tuple:
            result = [None] * len(obj)
            parent[key] = result
            tasks.extend((result, i, v, depth + 1) for i, v in enumerate(obj))
        elif obj is None or type(obj) in (str, int, bool):
            parent[key] = obj
        else:
            name = type(obj).__name__
            if name not in _RECORDS or type(obj) is not _RECORDS[name][0]:
                raise ValueError("invalid wire value")
            record = {"tag": name} if name in _VARIANTS else {}
            parent[key] = record
            tasks.extend((record, f.name, getattr(obj, f.name), depth + 1) for f in reversed(fields(obj)))
    return root[0]


def diagnostic_to_dict(diagnostic: GrammarDiagnostic) -> dict[str, Any]:
    return _encode(diagnostic)


def scope_from_dict(raw: dict[str, Any]) -> Scope:
    return _decode("Scope", raw)


def scope_to_dict(scope: Scope) -> dict[str, Any]:
    return _encode(scope)


def ty_from_dict(raw: dict[str, Any]) -> Ty:
    return _decode("Ty", raw)


def ty_to_dict(ty: Ty) -> dict[str, Any]:
    return _encode(ty)


def expr_from_dict(raw: dict[str, Any]) -> Expr:
    return _decode("Expr", raw)


def expr_to_dict(expr: Expr) -> dict[str, Any]:
    return _encode(expr)


def phase4b_decl_from_dict(raw: dict[str, Any]) -> InductiveDecl | FunctionDecl:
    return _decode("Phase4b", raw)


def phase4b_decl_to_dict(decl: InductiveDecl | FunctionDecl) -> dict[str, Any]:
    return _encode(decl)


def load_golden_json(text: str) -> dict[str, Any]:
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate JSON key: " + key)
            result[key] = value
        return result

    def reject(token):
        raise ValueError("non-JSON number: " + token)

    if type(text) is not str:
        raise ValueError("expected UTF-8 text")
    text.encode("utf-8", "strict")
    obj = json.loads(text, object_pairs_hook=unique, parse_constant=reject)
    if type(obj) is not dict:
        raise ValueError("expected JSON object")
    pending = [obj]
    while pending:
        item = pending.pop()
        if type(item) is str:
            item.encode("utf-8", "strict")
        elif type(item) is list:
            pending.extend(item)
        elif type(item) is dict:
            pending.extend(item)
            pending.extend(item.values())
    return obj


def alpha_equiv(a: Expr, b: Expr) -> bool:
    todo = [(a, b)]
    while todo:
        x, y = todo.pop()
        if type(x) is not type(y):
            return False
        if type(x) is tuple:
            if len(x) != len(y):
                return False
            todo.extend(zip(x, y))
        elif type(x).__name__ in _RECORDS:
            todo.extend((getattr(x, f.name), getattr(y, f.name)) for f in fields(x))
        elif x != y:
            return False
    return True


def _core_op1(request: dict[str, Any]) -> dict[str, Any]:
    return _invoke_module("daoli_core_wasm", 1, _encode_json_no_floats(request), repo_root=_REPO_ROOT)


def _diag_from_wire(err: dict[str, Any]) -> GrammarDiagnostic:
    code = ErrorCode(err.get("code", "E-SYNTAX"))
    sp = err.get("span") or [0, 0]
    span = Span(int(sp[0]), int(sp[1]))
    cands = tuple(
        ConstructionParse(
            ConstructionKind(row[0]),
            str(row[1]),
            RoleSlot(row[2]) if row[2] is not None else None,
            Prop(Global("")),
            PROP,
        )
        for row in err.get("readings", ())
    )
    return GrammarDiagnostic(code, span, (), cands, ())


def validate_scope(scope: Scope) -> tuple[GrammarDiagnostic, ...]:
    try:
        raw = scope_to_dict(scope)
        if not alpha_equiv(scope_from_dict(raw), scope):
            return (_Failure(E.MANIFEST).diag,)
        res = _core_op1({
            "entry": "register",
            "source": "",
            "scope": raw,
            "input": {"declarations": [], "facets": [], "spellings": [], "subtype_edges": []},
        })
        if "error" in res:
            return (_diag_from_wire(res["error"]),)
        return ()
    except _Failure as exc:
        return (exc.diag,)
    except (ValueError, TypeError, UnicodeError, RecursionError) as exc:
        return (_Failure(E.MANIFEST, ORIGIN, str(exc)).diag,)


def register_extension(scope: Scope, ext_dict: dict[str, Any]) -> tuple[Scope | None, GrammarDiagnostic | None]:
    try:
        if "declarations" in ext_dict or set(ext_dict) <= {"facets", "spellings", "subtype_edges"}:
            if set(ext_dict) - {"declarations", "facets", "spellings", "subtype_edges"}:
                raise _Failure(E.MANIFEST)
            updates = dict(ext_dict)
        else:
            updates = {"declarations": [ext_dict]}
        raw = scope_to_dict(scope)
        for key, added in updates.items():
            for item in added:
                if item not in raw[key]:
                    raw[key].append(item)
        extended = scope_from_dict(raw)
        res = _core_op1({"entry": "register", "source": "", "scope": scope_to_dict(scope), "input": updates})
        if "error" in res:
            return None, _diag_from_wire(res["error"])
        problems = validate_scope(extended)
        return (None, problems[0]) if problems else (extended, None)
    except _Failure as exc:
        return None, exc.diag
    except (ValueError, TypeError, KeyError) as exc:
        return None, _Failure(E.MANIFEST, ORIGIN, str(exc)).diag


def elaborate(
    source: str,
    scope: Scope,
    *,
    expected_type: Ty | None = None,
    entry: str = "expr",
) -> tuple[ElaboratedResult | None, GrammarDiagnostic | None]:
    try:
        if type(source) is not str:
            return None, _Failure(E.ENCODING).diag
        raw_bytes = source.encode("utf-8", "strict")
        if len(raw_bytes) > MAX_SOURCE_BYTES:
            return None, _Failure(E.LIMIT).diag
        if entry not in {"expr", "productive"}:
            return None, _Failure(E.SYNTAX, ORIGIN, "unknown entry").diag
        req: dict[str, Any] = {"entry": entry, "source": source, "scope": scope_to_dict(scope)}
        if expected_type is not None:
            req["expected_type"] = ty_to_dict(expected_type)
        res = _core_op1(req)
        if "error" in res:
            return None, _diag_from_wire(res["error"])
        ok = res["ok"]
        ast = expr_from_dict(ok["ast"])
        ty = ty_from_dict(ok["type"])
        advisories = tuple(a for a in CULTURAL_COLLISION_ADVISORIES if a.spelling in source)
        return ElaboratedResult(ast, ty, ok["math"], ok["zh"], ok["ascii"], advisories), None
    except _Failure as exc:
        return None, exc.diag
    except (ValueError, TypeError, UnicodeError) as exc:
        return None, _Failure(E.BINDER_TYPE, ORIGIN, str(exc)).diag


def lower_obligation(
    authored_source: str,
    scope: Scope,
    *,
    target_heading: str | None = None,
    target_obligation: Expr | None = None,
    strict_body_match: bool = True,
) -> tuple[Expr | None, GrammarDiagnostic | None]:
    res = _core_op1({
        "entry": "lower",
        "source": authored_source,
        "scope": scope_to_dict(scope),
        "expected_type": ty_to_dict(PROP),
        "input": {
            "strict_body_match": strict_body_match,
            "target_obligation": None if target_obligation is None else expr_to_dict(target_obligation),
        },
    })
    if "error" in res:
        return None, _diag_from_wire(res["error"])
    return expr_from_dict(res["obligation"]), None


def evaluate_finite(
    expr: Expr,
    scope: Scope,
    valuation: dict[str, Any],
) -> tuple[bool | Rat | None, GrammarDiagnostic | None]:
    res = _core_op1({
        "entry": "evaluate",
        "source": print_ascii(expr, scope),
        "scope": scope_to_dict(scope),
        "input": {"valuation": valuation},
    })
    if "error" in res:
        return None, _diag_from_wire(res["error"])
    val = res["value"]
    if type(val) is dict and val.get("tag") == "Rat":
        return Rat(val["num"], val["den"]), None
    return val, None


_DOMAIN = {
    "exact_summary": (("live", "summary"), ()),
    "agree": (("rel",), ("left", "right")),
    "ctx_eq": (("live",), ("left", "right")),
    "closed": (("step_rel",), ("pred",)),
    "box": (("rel",), ("pred", "subject")),
    "gfp": (("pred",), ("subject",)),
}
_DOMAIN_NAMES = {
    "拟确": "exact_summary", "通": "exact_summary", "同": "agree", "界同": "ctx_eq",
    "闭": "closed", "承": "box", "□": "box", "核": "gfp",
}
_DOMAIN_NAMES.update({key: key for key in _DOMAIN})
_BUILTIN_SPELLINGS = {
    label: Spelling("glyph", label, "core." + key,
                    tuple(map(S, ("summary", "live") if label == "通" else _DOMAIN[key][0])),
                    tuple(map(S, _DOMAIN[key][1])))
    for label, key in _DOMAIN_NAMES.items()
}
_HAN_WORDS = set("之所者可受以于沿自至若则即不非无靡凡有而且或与逾具前拼")
_HAN_WORDS.update("互为充要 即且仅即 于尺 不逾 不及 同于 相通 闭合 不具 确拟".split())
_ASCII_KEYWORDS = {"forall": "∀", "exists": "∃", "pre": "前"}


def _han(c: str) -> bool:
    return "\u3400" <= c <= "\u4dbf" or "\u4e00" <= c <= "\u9fff" or "\U00020000" <= c <= "\U0002a6df"


def _initial(c: str) -> bool:
    return ("A" <= c <= "Z" or "a" <= c <= "z" or c == "_"
            or "Α" <= c <= "Ρ" or "Σ" <= c <= "Ω" or "α" <= c <= "ω")


def _continuation(c: str) -> bool:
    return _initial(c) or "0" <= c <= "9" or "₀" <= c <= "₉" or c == "'"


def _valid_id(text: str) -> bool:
    return bool(text) and all(ord(ch) >= 32 and ch not in "«»" for ch in text)


def _op(expr: Expr) -> str:
    node = expr.node
    return node.fn.node.id if isinstance(node, Apply) and isinstance(node.fn.node, Global) else ""


def _qid(name: str) -> str:
    if not _valid_id(name):
        raise _Failure(E.MANIFEST, ORIGIN, "unprintable identifier")
    return "«" + name + "»"


def _label(name: str) -> str:
    if name and _initial(name[0]) and all(_continuation(c) for c in name[1:]) and name not in _ASCII_KEYWORDS:
        return name
    return _qid(name)


def _drive(gen):
    stack, result = [gen], None
    while stack:
        try:
            child = stack[-1].send(result)
        except StopIteration as done:
            stack.pop()
            result = done.value
        else:
            stack.append(child)
            result = None
    return result


class _World:
    def __init__(self, scope: Scope):
        self.scope = scope
        self.ids = {d.id: d for d in scope.declarations}
        self.names = dict(self.ids)
        self.ops = dict(_BUILTIN_SPELLINGS)
        for decl in scope.declarations:
            for alias in decl.aliases:
                if alias.namespace == "glyph":
                    self.names[alias.spelling] = decl
        for spelling in scope.spellings:
            if spelling.namespace == "glyph":
                self.ops[spelling.text] = spelling

    def call_operator(self, name: str) -> str | None:
        desc = self.ops.get(name)
        if desc and not desc.index_roles:
            return desc.operator
        return {"ExactSummary": "core.exact_summary", "Directed": "core.directed"}.get(name)


class _Printer:
    def __init__(self, scope: Scope, style: str):
        self.world = _World(scope)
        self.style = style
        self.used = set(self.world.names)
        self.next = 0

    def fresh(self) -> str:
        while "v" + str(self.next) in self.used:
            self.next += 1
        v = "v" + str(self.next)
        self.next += 1
        return v

    def _type_text(self, ty: Ty, env):
        if isinstance(ty, NamedTy):
            return _label(ty.id)
        items = []
        if isinstance(ty, IndexTy):
            for index in ty.indices:
                items.append((yield self._text(index, env)))
            return _label(ty.family) + "[" + ", ".join(items) + "]"
        for param in ty.params:
            items.append(param.role.value + ":=" + (yield self._type_text(param.ty, env)))
        items.append("returns:=" + (yield self._type_text(ty.ret, env)))
        return "FnType(" + ", ".join(items) + ")"

    def global_name(self, ident: str) -> str:
        d = self.world.ids.get(ident)
        if self.style == "zh" and d:
            for a in d.aliases:
                w = a.spelling
                if (a.namespace == "glyph" and self.world.names.get(w) == d and w
                        and all(_han(c) for c in w) and not any(k in w for k in _HAN_WORDS)):
                    return w
        return _label(ident)

    def verified(self, candidate: str, expr: Expr, env) -> str | None:
        if candidate and not env:
            res, _ = elaborate(candidate, self.world.scope)
            if res is not None and alpha_equiv(res.ast, expr):
                return candidate
        return None

    def render(self, expr: Expr, env=()) -> str:
        return _drive(self._text(expr, env))

    def _text(self, expr: Expr, env):
        style = self.style
        zh, ascii_mode = style == "zh", style == "ascii"
        n = expr.node
        if isinstance(n, Global):
            return self.global_name(n.id)
        if isinstance(n, Bound):
            if n.index >= len(env):
                raise _Failure(E.SCOPE)
            return env[-1 - n.index][0]
        if isinstance(n, Rat):
            return n.num if n.den == "1" else n.num + "/" + n.den
        if isinstance(n, Quant):
            name = self.fresh()
            domain = yield self._type_text(n.domain, env)
            q = (("凡", "有") if zh else ("forall", "exists") if ascii_mode else ("∀", "∃"))[not n.universal]
            body = yield self._text(n.body, (*env, (name, n.domain)))
            return "(" + q + " " + name + " : " + domain + ("，" if zh else ", ") + body + ")"
        if isinstance(n, Telescope):
            pre = []
            for h in n.premises:
                p = yield self._text(h.proposition, env)
                if h.binds_proof:
                    name = self.fresh()
                    env = (*env, (name, IndexTy("Proof", (h.proposition,))))
                    p = name + ": " + p
                pre.append(p)
            c = yield self._text(n.conclusion, env)
            if zh and pre:
                return "若 " + "，".join(pre) + "，则 (" + c + ")"
            return ("pre[" if ascii_mode else "前[") + "; ".join(pre) + ("] |- (" if ascii_mode else "] ⊩ (") + c + ")"

        args = {b.role.value: b.value for b in n.bindings}
        v = {}
        for role, arg in args.items():
            v[role] = yield self._text(arg, env)
        key = _op(expr).removeprefix("core.") if _op(expr).startswith("core.") else ""

        def operand(role: str) -> str:
            s = v[role]
            if role == "left" and key in {"add", "and", "or"} and _op(args[role]) == "core." + key:
                return s[1:-1]
            return "(" + s + ")" if isinstance(args[role].node, Telescope) else s

        def atom(role: str) -> str:
            s = v[role]
            return s if isinstance(args[role].node, (Global, Bound, Rat)) or s.startswith("(") else "(" + s + ")"

        if key == "not":
            if zh and _op(args["pred"]) == "core.member":
                dom = args["pred"].node.bindings[-1].value
                short = self.verified("非" + (yield self._text(dom, env)), expr, env)
                if short:
                    return short
            return ("非" if zh else "~" if ascii_mode else "¬") + "(" + v["pred"] + ")"
        if key in {"and", "or", "imp", "iff"}:
            symbol = {"and": ("∧", "且", "/\\"), "or": ("∨", "或", "\\/"),
                      "imp": ("→", "即", "->"), "iff": ("↔", "即且仅即", "<->")}[key][("math", "zh", "ascii").index(style)]
            return "(" + operand("left") + " " + symbol + " " + operand("right") + ")"
        if key in {"le", "gt", "lt", "eq", "add", "div"}:
            scale = v.get("scale")
            if zh and key in {"le", "gt", "lt", "eq"}:
                sym = ("于尺 " + atom("scale") + " " if scale else "") + {"le": "不逾", "gt": "逾", "lt": "不及", "eq": "同于"}[key]
            else:
                sym = {"le": "<=" if ascii_mode else "≤", "gt": ">", "lt": "<", "eq": "=", "add": "+", "div": "/"}[key]
                if scale:
                    sym += "[" + scale + "]"
            return "(" + operand("left") + " " + sym + " " + operand("right") + ")"
        if key == "exact_summary":
            if zh:
                return "以 " + atom("summary") + " 确拟 " + atom("live")
            name = "exact_summary" if ascii_mode else "拟确"
            if self.world.ops[name] == _BUILTIN_SPELLINGS[name]:
                return name + "[" + v["live"] + ", " + v["summary"] + "]"
        if key in ("agree", "ctx_eq", "closed"):
            if zh and key == "agree":
                return "(" + atom("left") + " 与 " + atom("right") + " 于 " + atom("rel") + " 相通)"
            if zh and key == "closed":
                return "(" + atom("pred") + " 沿 " + atom("step_rel") + " 闭合)"
            indices, arguments = _DOMAIN[key]
            name = key if ascii_mode else {"agree": "同", "ctx_eq": "界同", "closed": "闭"}[key]
            if self.world.ops[name] == _BUILTIN_SPELLINGS[name]:
                return name + "[" + v[indices[0]] + "] " + " ".join(atom(r) for r in arguments)
        if key == "directed":
            if zh:
                return "(自 " + atom("src") + " 至 " + atom("dst") + ")"
            if self.world.call_operator("Directed") == "core.directed":
                return "Directed(src:=" + v["src"] + ", dst:=" + v["dst"] + ")"
        if zh:
            short = None
            if key.startswith("qual."):
                short = v["mod"] + v["head"]
                if not self.verified(short, expr, env):
                    short = v["mod"] + "之" + v["head"]
            elif key == "object":
                short = v["pred"] + v["patient"]
            elif key.startswith("result."):
                short = v["pred"] + v["result"]
            elif key.startswith("subj."):
                short = v["subject"] + v["pred"]
            elif key == "coord":
                short = v["left"] + v["right"]
            elif key in {"each", "tentative", "intensified"}:
                short = next(iter(v.values())) * 2
            elif key.startswith("select_theme."):
                short = "所" + v["pred"]
            elif key.startswith("select_agent."):
                short = v["pred"] + "者"
            elif key in {"absent", "none_satisfy", "have", "not_pred", "promote_patient", "modal_possible"}:
                short = {"absent": "无", "none_satisfy": "靡", "have": "有", "not_pred": "不",
                         "promote_patient": "受", "modal_possible": "可"}[key] + next(iter(v.values()))
            elif key == "nominalize" and _op(args["body"]).startswith("core.subj."):
                subj, pred = args["body"].node.bindings
                short = (yield self._text(subj.value, env)) + "之" + (yield self._text(pred.value, env))
            if key == "not_pred" and _op(args["pred"]) == "core.have":
                short = "不有" + (yield self._text(args["pred"].node.bindings[0].value, env))
            if short and self.verified(short, expr, env):
                return short
        head = _qid(n.fn.node.id) if isinstance(n.fn.node, Global) else "(" + (yield self._text(n.fn, env)) + ")"
        return head + "(" + ", ".join(r + ":=" + text for r, text in v.items()) + ")"


def print_math(expr: Expr, scope: Scope) -> str:
    return _Printer(scope, "math").render(expr)


def print_zh(expr: Expr, scope: Scope) -> str:
    return _Printer(scope, "zh").render(expr)


def print_ascii(expr: Expr, scope: Scope) -> str:
    return _Printer(scope, "ascii").render(expr)


from daoli.canonical_lexicon import (
    CGG11_TO_KERNEL8,
    CHANG_THREE_WAY_SPLIT,
    CLASSICAL_REDUCTIONS_WALL3,
    CggRoleSlot,
    DANG_THREE_WAY_SPLIT,
    F5_TEMPORAL_LEXICON,
    IDIOM_DRIFT_CRITERIA,
    IDIOM_DRIFT_LEXICON,
    KERNEL8_TO_CGG11,
    KernelRoleSlot,
    KernelStratum,
    RoleSubTag,
    UNMAPPED_YET_FRAMES,
    UNMAPPED_YET_GLYPHS,
    WALL3_ALGEBRA_SPEC,
    Wall3Generator,
    classify_surface_token_rule2,
    embed_kernel8_to_cgg11,
    project_cgg11_to_kernel8,
    restore_role_slot_11,
    role_sub_tag,
    stratum_join_isolated,
    stratum_le,
)

ZH23_TO_CGG11: dict[RoleSlot, CggRoleSlot] = {
    RoleSlot(k.value): v for k, v in _cl.ZH23_TO_CGG11.items()
}


def project_zh23_to_cgg11(slot: RoleSlot | str) -> CggRoleSlot:
    return ZH23_TO_CGG11[slot if isinstance(slot, RoleSlot) else RoleSlot(slot)]


def project_zh23_to_kernel8(slot: RoleSlot | str) -> KernelRoleSlot:
    return project_cgg11_to_kernel8(project_zh23_to_cgg11(slot))


CONSTRUCTION_TO_WALL3_GENERATOR: dict[ConstructionKind, Wall3Generator] = {
    ConstructionKind(k.value): v for k, v in _cl.CONSTRUCTION_TO_WALL3_GENERATOR.items()
}


def classify_wall3_generator(item: Expr | ConstructionKind) -> Wall3Generator:
    """Map a PRC2 ConstructionKind or elaborated Expr onto its converged Wall 3 generator."""
    if isinstance(item, ConstructionKind):
        return CONSTRUCTION_TO_WALL3_GENERATOR[item]
    node = item.node
    if isinstance(node, (Global, Bound, Rat)):
        return Wall3Generator.LEAF
    if isinstance(node, Quant):
        return Wall3Generator.K_1
    if isinstance(node, Telescope):
        return Wall3Generator.K_4
    if isinstance(node, Apply):
        op_id = _op(item)
        if op_id.startswith(("core.qual.", "core.select_theme.", "core.select_agent.")):
            return Wall3Generator.K_2
        if op_id in {"core.coord", "core.and"}:
            return Wall3Generator.K_3
        if op_id in {"core.exact_summary", "core.agree", "core.ctx_eq", "core.nominalize"} or op_id.startswith("core.result."):
            return Wall3Generator.K_4
        if op_id in {"core.closed", "core.box", "core.gfp", "core.each", "core.tentative", "core.intensified"}:
            return Wall3Generator.K_5
        return Wall3Generator.K_1
    return Wall3Generator.LEAF


def audit_everyday_temporal_mix(text: str) -> dict[str, Any]:
    """Audit mixed past/present/future/eternal everyday Chinese clauses via V4 TimeSupport + FW1/FW2."""
    from daoli.canonical_lexicon import TimeAtom, TimeSupport

    raw_clauses = [c.strip() for c in re.split(r"[，。；、！？,;]+", text.strip()) if c.strip()]
    atom_map = {"dao": TimeAtom.DAO, "ji": TimeAtom.JI, "jin": TimeAtom.JIN, "wei": TimeAtom.WEI}
    ts_total = TimeSupport.empty()
    clause_reports: list[dict[str, Any]] = []
    homograph_leaks: list[dict[str, Any]] = []
    tracks: dict[str, list[str]] = {"ji_past_s2": [], "jin_present_live": [], "dao_invariant_s1": [], "wei_future_s3": []}
    has_normative = has_descriptive = False

    for idx, clause in enumerate(raw_clauses):
        found_atoms: list[str] = []
        matched_markers: dict[str, list[str]] = {}
        clause_ts = TimeSupport.empty()
        for atom_key, markers in _cl.TEMPORAL_CLAUSE_MARKERS:
            hits = [m for m in markers if m in clause]
            if hits:
                found_atoms.append(atom_key)
                matched_markers[atom_key] = hits
                clause_ts = clause_ts.join(TimeSupport.singleton(atom_map[atom_key]))
        ts_total = ts_total.join(clause_ts)

        leaks = _cl.detect_unsplit_homographs(clause)
        for lk in leaks:
            homograph_leaks.append({"clause_index": idx, "clause": clause, **lk})

        norm_hits = [m for m in _cl.NORMATIVE_MARKERS if m in clause]
        clause_norm = bool(norm_hits) or any(lk["token"].startswith("当") for lk in leaks)
        if clause_norm:
            has_normative = True
        if clause_ts.has_ji() or clause_ts.has_jin() or clause_ts.has_dao():
            has_descriptive = True
        if clause_ts.has_ji():
            tracks["ji_past_s2"].append(clause)
        if clause_ts.has_jin():
            tracks["jin_present_live"].append(clause)
        if clause_ts.has_dao():
            tracks["dao_invariant_s1"].append(clause)
        if clause_ts.has_wei() or clause_norm:
            tracks["wei_future_s3"].append(clause)

        clause_reports.append({
            "index": idx, "text": clause, "atoms": found_atoms, "matched_markers": matched_markers,
            "time_support": clause_ts.to_dict(), "homograph_leaks": leaks, "normative_markers": norm_hits,
        })

    raw_fw1_leap = ts_total.fw1_past_to_eternal_mix() or ("永证" in text)
    raw_fw2_leap = has_descriptive and has_normative
    meta_denial_hits = [m for m in _cl.META_DENIAL_MARKERS if m in text]
    has_meta_denial = bool(meta_denial_hits) and not homograph_leaks
    fw1_meta_denial, fw2_meta_denial = raw_fw1_leap and has_meta_denial, raw_fw2_leap and has_meta_denial
    fw1_leap, fw2_leap = raw_fw1_leap and not fw1_meta_denial, raw_fw2_leap and not fw2_meta_denial

    return {
        "ok": not homograph_leaks and not fw1_leap and not fw2_leap,
        "clause_count": len(clause_reports),
        "clauses": clause_reports,
        "time_support": ts_total.to_dict(),
        "homograph_leaks": homograph_leaks,
        "fw1_leap_detected": fw1_leap,
        "fw2_leap_detected": fw2_leap,
        "fw1_meta_denial": fw1_meta_denial,
        "fw2_meta_denial": fw2_meta_denial,
        "meta_denial_markers": meta_denial_hits,
        "requires_track_split": ts_total.split_required() or bool(homograph_leaks) or fw1_leap or fw2_leap,
        "recommended_tracks": tracks,
    }
