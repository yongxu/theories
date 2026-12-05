"""Role-typed Chinese construction grammar and three surfaces for the PRC2 core.

The public boundary is immutable. Parsing uses a private, per-invocation cursor.
All coordinates refer to original UTF-8 bytes. No host or backend is invoked.
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass, fields, replace
from enum import Enum
from fractions import Fraction
from typing import Any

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


class Totality(str, Enum):
    TOTAL = "total"
    PARTIAL = "partial"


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


# Closed wire registry; no module lookup or source-dependent class construction.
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
    # Wire nesting includes the Expr wrapper, Apply, vector, and Binding for
    # one language-level edge. Use a separate stack for the wire traversal.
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
            if kind == "uint" and not 0 <= raw <= 0xffffffff:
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
    # JSON escapes can introduce unpaired surrogates even in an ASCII input.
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


CANONICAL_TOKEN_DISAMBIGUATION = tuple(TokenDisambiguationEntry(*row) for row in (
    ("而", "core.and", "relation composition in relation grammar"),
    ("非", "core.not", "relational complement in relation grammar"),
    ("不及", "core.lt", "及 is not a separate reach token here"),
    ("同于", "core.eq", "同[R] and 界同[L] have separate typed signatures"),
    ("不逾", "core.le", "逾 alone is strict greater-than"),
    ("闭", "闭[R] selects core.closed", "bare 闭 selects the scoped concept glyph"),
    ("核", "核[F] selects core.gfp", "bare 核 selects the scoped concept glyph"),
    ("通", "通[summary, live] selects core.exact_summary", "拟确[live, summary] uses canonical role order"),
    ("策", "cmd:策 introduces a policy", "glyph:策 names a concept"),
    ("读", "cmd:读 introduces a reading", "glyph:读 names a concept"),
))
CULTURAL_COLLISION_ADVISORIES = tuple(
    CulturalAdvisory(s, DiagnosticSeverity.WARNING, "Also has an established lexical reading.")
    for s in ("自闭", "机心", "守信", "无常", "折足")
)


def check_cultural_advisories(spellings: tuple[str, ...]) -> tuple[CulturalAdvisory, ...]:
    return tuple(a for a in CULTURAL_COLLISION_ADVISORIES if a.spelling in spellings)


def byte_span_to_line_col(source: str, span: Span) -> dict[str, int]:
    data = source.encode("utf-8")
    if not 0 <= span.start_byte <= span.end_byte <= len(data):
        raise ValueError("invalid UTF-8 span")
    def point(n):
        prefix = data[:n].decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
        return prefix.count("\n") + 1, len(prefix.rsplit("\n", 1)[-1]) + 1
    line, col = point(span.start_byte)
    end_line, end_col = point(span.end_byte)
    return {"start_line": line, "start_col": col, "end_line": end_line, "end_col": end_col}


E = ErrorCode
S = RoleSlot
K = ConstructionKind
RK = RoleKind
ORIGIN = Span(0, 0)
PROP = NamedTy("Prop")
SCALE = NamedTy("Scale")
NUMBER = NamedTy("Rat")


class _Failure(ValueError):
    def __init__(self, code, span=ORIGIN, detail="", candidates=()):
        self.diag = GrammarDiagnostic(code, span, (), candidates, (detail,) if detail else ())
        super().__init__(code.value + " " + detail)


def _digits(s):
    return bool(s) and all("0" <= ch <= "9" for ch in s)


def _fraction(r):
    for component in (r.num.removeprefix("-"), r.den):
        if len(component) > MAX_LITERAL_DIGITS:
            raise _Failure(E.LIMIT)
        if not _digits(component):
            raise ValueError("invalid rational")
    if int(r.den) == 0:
        raise _Failure(E.DIV_ZERO)
    return Fraction(int(r.num), int(r.den))


def _rat(value):
    if max(abs(value.numerator).bit_length(), value.denominator.bit_length()) > 3402:
        raise _Failure(E.LIMIT)
    r = Rat(str(value.numerator), str(value.denominator))
    if max(len(r.num.lstrip("-")), len(r.den)) > MAX_LITERAL_DIGITS:
        raise _Failure(E.LIMIT)
    return r


def _wrap(node, ty):
    return Prop(node) if ty == PROP else Term(node)


@dataclass(frozen=True, slots=True)
class _Partial:
    fn: Expr
    frame: FnTy
    bindings: tuple[Binding, ...]


@dataclass(frozen=True, slots=True)
class _Typed:
    ast: Expr
    ty: Ty
    span: Span
    decl: ConceptDecl | None = None
    partial: _Partial | None = None


def _global(ident, ty, span=ORIGIN, decl=None):
    return _Typed(_wrap(Global(ident), ty), ty, span, decl)


def _constructed(op, args, ty, span, decl=None):
    bindings = tuple(Binding(S(role), value.ast) for role, value in args)
    return _Typed(_wrap(Apply(Term(Global(op)), bindings), ty), ty, span, decl)


def _params(ty):
    return {p.role: p.ty for p in ty.params} if isinstance(ty, FnTy) else {}


def _pred(domain):
    return FnTy((Param(S.SUBJECT, domain),), PROP)


def _carrier(ty):
    if isinstance(ty, NamedTy) and ty.id.startswith("Class."):
        return NamedTy("Obj." + ty.id[6:])
    return ty


def _classifier(ty):
    return isinstance(ty, NamedTy) and ty.id.startswith("Class.")


def _class_of(ty):
    if not isinstance(ty, NamedTy) or not ty.id.startswith("Obj."):
        raise _Failure(E.PARTICLE_TYPE)
    return NamedTy("Class." + ty.id[4:])


def _residual(ty, roles):
    remaining = tuple(p for p in ty.params if p.role not in roles)
    return FnTy(remaining, ty.ret) if remaining else ty.ret


# Index and argument roles are intentionally separate even when their sorts agree.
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


@dataclass(frozen=True, slots=True)
class _BinderHole:
    key: int
    lift: int  # number of intervening binders since the domain's definition


class _World:
    def __init__(self, scope):
        self.holes = {}
        self.next_hole = 0
        self.families = {"Quantity", "Qty", "Proof", "Pair"}
        self.scope = scope
        self.ids = {d.id: d for d in scope.declarations}
        self.names = dict(self.ids)
        self.ops = dict(_BUILTIN_SPELLINGS)
        self.call_views = {s.text: s for s in scope.spellings if s.namespace == "call"}
        for decl in scope.declarations:
            for alias in decl.aliases:
                if alias.namespace == "glyph":
                    self.names[alias.spelling] = decl
        for spelling in scope.spellings:
            if spelling.namespace == "glyph":
                self.ops[spelling.text] = spelling
        self.type_names = {"Prop", "Type", "Scale", "Live", "Summary", "State", "Rel", "Pred", "PredOp",
                           "Nat", "Int", "Rat", "Qty", "Directed", "EventDescription", "Obj.Bearer",
                           "TentativeAction", "IntensifiedState"}
        types = [d.ty for d in scope.declarations]
        types.extend(d.count_domain for d in scope.declarations if d.count_domain)
        types.extend(d.endpoint.carrier for d in scope.declarations if d.endpoint)
        if scope.binder_default:
            types.append(scope.binder_default)
        while types:
            ty = types.pop()
            if isinstance(ty, NamedTy):
                self.type_names.add(ty.id)
                if _classifier(ty):
                    self.type_names.add(_carrier(ty).id)
            elif isinstance(ty, IndexTy):
                self.families.add(ty.family)
            elif isinstance(ty, FnTy):
                types.append(ty.ret)
                types.extend(p.ty for p in ty.params)
        self.type_names.update(d.id for d in scope.declarations if d.ty == NamedTy("Type"))
        self.parents = {}
        for sub, sup in scope.subtype_edges:
            self.type_names.update((sub, sup))
            self.parents.setdefault(sub, set()).add(sup)

    def call_operator(self, name):
        desc = self.ops.get(name)
        if desc and not desc.index_roles:
            return desc.operator
        return {"ExactSummary": "core.exact_summary", "Directed": "core.directed"}.get(name)

    def resolved(self, ty):
        if isinstance(ty, _BinderHole) and ty.key in self.holes:
            return _map_bounds(self.holes[ty.key], ty.lift)
        return ty

    def fits(self, ty, want):
        ty, want = self.resolved(ty), self.resolved(want)
        if isinstance(ty, _BinderHole) and want is not None and not isinstance(want, _BinderHole):
            # Store each constraint in the same outer context as the domain.
            self.holes[ty.key] = _map_bounds(want, -ty.lift)
            return True
        if want is None or ty == want:
            return True
        if not isinstance(ty, NamedTy) or not isinstance(want, NamedTy):
            return False
        seen = set()
        todo = [ty.id]
        while todo:
            here = todo.pop()
            if here == want.id:
                return True
            if here not in seen:
                seen.add(here)
                todo.extend(self.parents.get(here, ()))

        return False


def _valid_id(text):
    return bool(text) and all(ord(ch) >= 32 and ch not in "«»" for ch in text)


def _check_ty(ty, world, env):
    if isinstance(ty, NamedTy):
        if not _valid_id(ty.id) or ty.id not in world.type_names:
            raise _Failure(E.BINDER_TYPE, detail="unknown type: " + ty.id)
    elif isinstance(ty, FnTy):
        if not ty.params or len(_params(ty)) != len(ty.params):
            raise _Failure(E.ROLE_DUP)
        for p in ty.params:
            _check_ty(p.ty, world, env)
        _check_ty(ty.ret, world, env)
    elif isinstance(ty, IndexTy):
        if not _valid_id(ty.family) or ty.family not in world.families or not ty.indices:
            raise _Failure(E.BINDER_TYPE)
        required = {"Quantity": SCALE, "Qty": SCALE, "Proof": PROP}.get(ty.family)
        if required is not None and len(ty.indices) != 1:
            raise _Failure(E.ARITY)
        for index in ty.indices:
            if ty.family == "Pair" and isinstance(index.node, Global):
                if not isinstance(index, Term) or index.node.id not in world.type_names:
                    raise _Failure(E.BINDER_TYPE)
                continue
            value = _infer_tree(index, world, env)
            if required and not world.fits(value.ty, required):
                raise _Failure(E.BINDER_TYPE)
    else:
        raise _Failure(E.MANIFEST)


def validate_scope(scope: Scope) -> tuple[GrammarDiagnostic, ...]:
    try:
        if not alpha_equiv(scope_from_dict(scope_to_dict(scope)), scope):
            raise _Failure(E.MANIFEST)
        aliases = {}
        ids = set()
        genera = {d.genus for d in scope.declarations}
        for d in scope.declarations:
            if d.id in ids:
                raise _Failure(E.ALIAS_CONFLICT, detail=d.id)
            if not _valid_id(d.id) or d.id.startswith("core."):
                raise _Failure(E.MANIFEST, detail=d.id)
            ids.add(d.id)
            slots = _params(d.ty)
            if (d.head_interface is not None and (not _valid_id(d.head_interface) or not _classifier(d.ty))
                    or d.genus is not None and not _valid_id(d.genus)
                    or d.count_domain is not None and (not _classifier(d.ty) or _carrier(d.ty) != d.count_domain)
                    or d.gradable and d.kind not in (RK.STATE, RK.RESULT_STATE)
                    or d.kind in (RK.STATE, RK.RESULT_STATE) and isinstance(d.ty, FnTy) and not _unary_prop(d.ty)
                    or d.kind == RK.PROPOSITION and d.ty != PROP
                    or d.endpoint and (not _valid_id(d.endpoint.axis) or d.kind not in (RK.ACTION, RK.RESULT_STATE))
                    or d.coord and not all(map(_valid_id, (d.coord.family, d.coord.member)))):
                raise _Failure(E.MANIFEST, detail="incompatible capabilities on " + d.id)
            if (d.theme and d.theme not in slots
                    or any(r not in slots or r not in (S.SUBJECT, S.AGENT, S.PATIENT) for r in d.subject_views)
                    or len(d.subject_views) != len(set(d.subject_views))
                    or d.changes_patient and S.PATIENT not in slots
                    or d.coord and d.coord.pole not in (-1, 0, 1)):
                raise _Failure(E.MANIFEST, detail=d.id)
            for a in (*d.aliases, Alias("glyph", d.id)):
                key = (a.namespace, a.spelling)
                if not all(_valid_id(s) for s in key) or aliases.setdefault(key, d.id) != d.id:
                    raise _Failure(E.ALIAS_CONFLICT, detail=a.spelling)
        facets = {}
        for f in scope.facets:
            if (not f.id or facets.setdefault(f.id, f) != f
                    or f.head_genus not in genera or f.modifier_genus not in genera):
                raise _Failure(E.MANIFEST, detail=f.id)
        seen = {}
        for spec in scope.spellings:
            signature = (spec.operator, spec.index_roles, spec.arg_roles)
            key = (spec.namespace, spec.text)
            if (not all(map(_valid_id, key)) or seen.setdefault(key, signature) != signature
                    or key in aliases and not spec.index_roles and aliases[key] != spec.operator
                    and isinstance(next(d.ty for d in scope.declarations if d.id == aliases[key]), FnTy)):
                raise _Failure(E.ALIAS_CONFLICT, detail=spec.text)
            roles = spec.index_roles + spec.arg_roles
            if len(set(roles)) != len(roles):
                raise _Failure(E.MANIFEST, detail=spec.text)
            known_roles = _DOMAIN.get(spec.operator.removeprefix("core."))
            fixed_roles = {"core.directed": ("src", "dst"), "core.div": ("left", "right"),
                           "core.add": ("scale", "left", "right")}
            if known_roles and spec.operator.startswith("core."):
                allowed = set(map(S, known_roles[0] + known_roles[1]))
            elif spec.operator in fixed_roles:
                allowed = set(map(S, fixed_roles[spec.operator]))
            elif spec.operator in ids:
                allowed = set(_params(next(d.ty for d in scope.declarations if d.id == spec.operator)))
            else:
                raise _Failure(E.MANIFEST, detail=spec.operator)
            if set(roles) != allowed:
                raise _Failure(E.MANIFEST, detail=spec.operator)
            # A nominal callable exposes one typed receiver and its remaining
            # arguments. Elaboration retains that receiver in the canonical call.
            if spec.namespace == "call":
                decl = next((d for d in scope.declarations if d.id == spec.operator), None)
                if (not decl or len(spec.index_roles) != 1 or not spec.arg_roles
                        or _params(decl.ty).get(spec.index_roles[0]) != NamedTy(spec.text)
                        or tuple(p.role for p in decl.ty.params if p.role not in spec.index_roles) != spec.arg_roles):
                    raise _Failure(E.MANIFEST, detail="invalid callable view " + spec.text)
        world = _World(scope)
        for sub, sup in scope.subtype_edges:
            if world.fits(NamedTy(sup), NamedTy(sub)):
                raise _Failure(E.MANIFEST, detail="cyclic hierarchy")
        for d in scope.declarations:
            _check_ty(d.ty, world, ())
            if d.endpoint:
                _check_ty(d.endpoint.carrier, world, ())
        if scope.binder_default is not None:
            _check_ty(scope.binder_default, world, ())
        if scope.topic is not None:
            _infer_tree(scope.topic, world, ())
        return ()
    except _Failure as exc:
        return (exc.diag,)
    except (ValueError, TypeError, UnicodeError, RecursionError) as exc:
        return (_Failure(E.MANIFEST, detail=str(exc)).diag,)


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
        problems = validate_scope(extended)
        return (None, problems[0]) if problems else (extended, None)
    except _Failure as exc:
        return None, exc.diag
    except (ValueError, TypeError, KeyError) as exc:
        return None, _Failure(E.MANIFEST, detail=str(exc)).diag



def _derived_decl(ty, kind, theme=None):
    views = (theme,) if theme is not None else ()
    return ConceptDecl("", kind, ty, (), None, None, None, False, False,
                       theme, views, None, None)


def _unary_prop(ty):
    return isinstance(ty, FnTy) and len(ty.params) == 1 and ty.ret == PROP


def _candidates(world, left, right, span, *, explicit_zhi=False):
    a, b = left.decl, right.decl
    readings = []

    def add(kind, witness, focus, op, args, ty, decl=None):
        result = _constructed(op, args, ty, span, decl)
        readings.append((ConstructionParse(kind, witness, focus, result.ast, ty), result))

    if _classifier(right.ty):
        def qualify(witness, focus=None):
            add(K.MODIFY, witness, focus, "core.qual." + witness,
                (("head", right), ("mod", left)), right.ty, b)

        if a and b:
            for facet in world.scope.facets:
                if (a.genus, b.genus) == (facet.modifier_genus, facet.head_genus):
                    qualify(facet.id)
        if _unary_prop(left.ty) and (a is None or a.kind in {RK.STATE, RK.RESULT_STATE}):
            if world.fits(_carrier(right.ty), left.ty.params[0].ty):
                qualify("property", left.ty.params[0].role)
        if a and a.kind == RK.ACTION and b and b.head_interface:
            qualify(b.head_interface)
        if a and a.changes_patient and world.fits(_carrier(right.ty), _params(left.ty)[S.PATIENT]):
            qualify("affected_patient", S.PATIENT)
        if explicit_zhi and _classifier(left.ty) and (
            world.fits(left.ty, right.ty) or world.fits(right.ty, left.ty)
        ):
            qualify("intersect")

    patient = _params(left.ty).get(S.PATIENT)
    if patient and (a is None or a.kind in (RK.ACTION, RK.RELATION)) and world.fits(_carrier(right.ty), patient):
        ty = _residual(left.ty, (S.PATIENT,))
        remaining = None
        if a and isinstance(ty, FnTy):
            remaining = replace(a, ty=ty, changes_patient=False,
                                theme=a.theme if a.theme in _params(ty) else None,
                                subject_views=tuple(r for r in a.subject_views if r in _params(ty)))
        add(K.OBJECT, "patient", S.PATIENT, "core.object",
            (("pred", left), ("patient", right)), ty, remaining)

    if isinstance(right.ty, FnTy) and right.ty.ret == PROP:
        views = b.subject_views if b else tuple(p.role for p in right.ty.params if _unary_prop(right.ty))
        for role in views:
            slots = _params(right.ty)
            others = set(slots) - {role}
            if others <= {S.PATIENT, S.AGENT} and len(others) <= 1 and world.fits(_carrier(left.ty), slots[role]):
                add(K.SUBJECT_PRED, role.value, role, "core.subj." + role.value,
                    (("subject", left), ("pred", right)), PROP)

    if a and b and a.kind == RK.ACTION and b.kind == RK.RESULT_STATE and a.endpoint and b.endpoint:
        if (a.endpoint.axis == b.endpoint.axis and world.fits(a.endpoint.carrier, b.endpoint.carrier)
                and _unary_prop(right.ty) and world.fits(a.endpoint.carrier, right.ty.params[0].ty)):
            add(K.RESULTATIVE, a.endpoint.axis, None, "core.result." + a.endpoint.axis,
                (("pred", left), ("result", right)), left.ty, a)

    if a and b and a.coord and b.coord:
        ca, cb = a.coord, b.coord
        if (ca.family == cb.family and ca.member != cb.member and ca.pole == -cb.pole
                and a.kind == b.kind and left.ty == right.ty):
            ty = IndexTy("Pair", tuple(Term(Global(v.ty.id)) if isinstance(v.ty, NamedTy) else v.ast
                                       for v in (left, right)))
            add(K.COORDINATE, ca.family, None, "core.coord", (("left", left), ("right", right)), ty)
    return readings


def _dup(value, span):
    d = value.decl
    options = []
    if d and d.count_domain:
        ty = FnTy((Param(S.PRED, _pred(d.count_domain)),), PROP)
        options.append(("core.each", "domain", ty))
    if d and d.kind == RK.ACTION:
        options.append(("core.tentative", "pred", NamedTy("TentativeAction")))
    if d and d.gradable and d.kind in (RK.STATE, RK.RESULT_STATE):
        options.append(("core.intensified", "pred", NamedTy("IntensifiedState")))
    if len(options) != 1:
        raise _Failure(E.DUP_ASPECT, span)
    op, role, ty = options[0]
    return _constructed(op, ((role, value),), ty, span)


def _choose(world, readings, expected, span):
    unique = {}
    for d, result in readings:
        unique[(d.kind.value, d.witness, d.focus.value if d.focus else "", d.value)] = (d, result)
    choices = sorted(unique.values(), key=lambda pair: (pair[0].kind.value, pair[0].witness,
                                                        pair[0].focus.value if pair[0].focus else ""))
    candidates = tuple(d for d, _ in choices)
    if not choices:
        raise _Failure(E.CONSTR_ILL_TYPED, span)
    if not any(world.fits(d.ty, expected) for d in candidates):
        raise _Failure(E.HEAD_KIND_MISMATCH, span, candidates=candidates)
    if len(choices) > 1:
        raise _Failure(E.CONSTR_AMBIG, span, candidates=candidates)
    return choices[0][1]


def _particle(world, op, v, span):
    ty, d = v.ty, v.decl
    slots = _params(ty)
    arg = (("pred", v),)
    if op == "不" and isinstance(ty, FnTy) and ty.ret == PROP:
        return _constructed("core.not_pred", arg, ty, span, d)
    if op in ("可", "受") and S.PATIENT in slots and ty.ret == PROP:
        new_ty = _pred(slots[S.PATIENT])
        name = "core.modal_possible" if op == "可" else "core.promote_patient"
        return _constructed(name, arg, new_ty, span, _derived_decl(new_ty, RK.STATE, S.SUBJECT))
    if op in ("所", "者") and isinstance(ty, FnTy) and ty.ret == PROP:
        if op == "所":
            role = d.theme if d else ty.params[0].role if len(slots) == 1 else None
        else:
            role = S.AGENT if S.AGENT in slots else S.SUBJECT
        if role in slots and set(slots) - {role} <= {S.AGENT, S.PATIENT}:
            name = "core.select_theme." if op == "所" else "core.select_agent."
            return _constructed(name + role.value, arg, _class_of(slots[role]), span)
    if op == "靡" and _unary_prop(ty):
        return _constructed("core.none_satisfy", arg, PROP, span)
    if op == "有" and _classifier(ty):
        new_ty = _pred(NamedTy("Obj.Bearer"))
        return _constructed("core.have", (("patient", v),), new_ty, span,
                            _derived_decl(new_ty, RK.STATE, S.SUBJECT))
    if op == "无" and _classifier(ty):
        return _constructed("core.absent", (("domain", v),), PROP, span)
    if op in ("非", "¬"):
        if not world.fits(ty, PROP):
            if op == "¬" or not isinstance(ty, NamedTy):
                raise _Failure(E.PARTICLE_TYPE, v.span)
            if world.scope.topic is None:
                raise _Failure(E.CONTEXT_REQUIRED, span)
            topic = _infer_tree(world.scope.topic, world, ())
            if _classifier(ty):
                v = _builtin(world, "core.member", {"subject": topic, "domain": v}, span)
            else:
                v = _builtin(world, "core.eq", {"left": topic, "right": v}, span)
        return _constructed("core.not", (("pred", v),), PROP, span)
    raise _Failure(E.PARTICLE_TYPE, v.span)


def _zhi(world, left, right, span):
    readings = _candidates(world, left, right, span, explicit_zhi=True)
    if _classifier(right.ty):
        return _choose(world, [p for p in readings if p[0].kind == K.MODIFY], None, span)
    clause = _choose(world, [p for p in readings if p[0].kind == K.SUBJECT_PRED], PROP, span)
    return _constructed("core.nominalize", (("body", clause),), NamedTy("EventDescription"), span)


def _scale_of(ty):
    if isinstance(ty, IndexTy) and ty.family in ("Qty", "Quantity") and len(ty.indices) == 1:
        return ty.indices[0]
    return None


def _is_numeric(ty):
    return _scale_of(ty) is not None or ty in (NUMBER, NamedTy("Qty"), NamedTy("Nat"), NamedTy("Int"))


def _builtin(world, op, values, span):
    """Type-check every surface, including explicitly quoted witness applications."""
    key = op.removeprefix("core.")

    def ordered(*roles):
        extras = set(values) - set(roles)
        if extras:
            raise _Failure(E.ROLE_UNKNOWN, span, min(extras))
        if set(roles) - set(values):
            raise _Failure(E.ROLE_MISSING, span)
        return tuple((r, values[r]) for r in roles)

    def require(value, ty):
        if not world.fits(value.ty, ty):
            raise _Failure(E.ROLE_TYPE, value.span, str(ty))

    if key in {"quantity", "qty"}:
        args = ordered("scale", "value")
        require(values["scale"], SCALE)
        if _scale_of(values["value"].ty) != values["scale"].ast:
            require(values["value"], NUMBER)
        family = "Quantity" if key == "quantity" else "Qty"
        return _constructed(op, args, IndexTy(family, (values["scale"].ast,)), span)
    if key in {"and", "or", "imp", "iff", "not", "nominalize"}:
        args = ordered(*({"not": ("pred",), "nominalize": ("body",)}.get(key, ("left", "right"))))
        for _, value in args:
            require(value, PROP)
        return _constructed(op, args, NamedTy("EventDescription") if key == "nominalize" else PROP, span)
    if key in {"le", "lt", "gt", "eq", "add", "div"}:
        args = ordered(*(("scale",) if "scale" in values and key != "div" else ()), "left", "right")
        x, y = values["left"], values["right"]
        scale = values.get("scale")
        if scale:
            require(scale, SCALE)
        indices = [z for z in (scale.ast if scale else None, _scale_of(x.ty), _scale_of(y.ty)) if z is not None]
        if indices and any(z != indices[0] for z in indices):
            raise _Failure(E.SCALE, span)
        numeric = _is_numeric(x.ty) and _is_numeric(y.ty)
        if not numeric and (key != "eq" or x.ty != y.ty or scale):
            raise _Failure(E.ROLE_TYPE, span)
        if key not in ("eq", "div") and not indices:
            scales = [d for d in world.scope.declarations if d.ty == SCALE]
            if len(scales) == 1:
                indices.append(Term(Global(scales[0].id)))
            elif key != "add":
                raise _Failure(E.SCALE, span)
        if indices:
            args = tuple((r, replace(v, ast=_attach_scale(v.ast, indices[0]))) if r in ("left", "right") else (r, v)
                         for r, v in args)
        if key != "div" and indices and not scale:
            args = (("scale", _Typed(indices[0], SCALE, span)),) + args
        ty = PROP if key not in {"add", "div"} else IndexTy("Quantity", (indices[0],)) if indices else NUMBER
        return _constructed(op, args, ty, span)
    if key in {"exact_summary", "agree", "ctx_eq", "closed", "box", "gfp", "directed", "member"}:
        if key == "directed":
            args = ordered("src", "dst")
            require(values["dst"], values["src"].ty)
            return _constructed(op, args, NamedTy("Directed"), span)
        if key == "member":
            args = ordered("subject", "domain")
            domain = values["domain"]
            carrier = _carrier(domain.ty) if _classifier(domain.ty) else NamedTy("State") if domain.ty == NamedTy("Pred") else (
                domain.ty.params[0].ty if _unary_prop(domain.ty) else None)
            if carrier is None:
                raise _Failure(E.ROLE_TYPE, domain.span)
            require(values["subject"], carrier)
            return _constructed(op, args, PROP, span)
        roles = _DOMAIN[key][0] + _DOMAIN[key][1]
        if key in ("box", "gfp") and "subject" not in values:
            roles = tuple(r for r in roles if r != "subject")
        if key == "box" and "pred" not in values and "subject" not in values:
            roles = ("rel",)
        args = ordered(*roles)
        expected = {"live": "Live", "summary": "Summary", "left": "State", "right": "State",
                    "rel": "Rel", "step_rel": "Rel", "pred": "PredOp" if key == "gfp" else "Pred",
                    "subject": "State"}
        decl = world.ids.get(op)
        signature = _params(decl.ty) if decl else {}
        for role, value in values.items():
            want = signature.get(S(role), NamedTy(expected[role]))
            if want == NamedTy("Pred") and value.ty == _pred(NamedTy("State")):
                continue
            require(value, want)
        if key == "box" and "pred" not in values:
            ty = FnTy((Param(S.PRED, NamedTy("Pred")), Param(S.SUBJECT, NamedTy("State"))), PROP)
        elif key in ("box", "gfp") and "subject" not in values:
            ty = _pred(NamedTy("State"))
        else:
            ty = PROP
        return _constructed(op, args, ty, span)
    if key in {"each", "tentative", "intensified"}:
        role = "domain" if key == "each" else "pred"
        ordered(role)
        result = _dup(values[role], span)
    elif key in {"have", "absent", "not_pred", "promote_patient", "modal_possible", "none_satisfy"} or key.startswith(("select_theme.", "select_agent.")):
        role = {"have": "patient", "absent": "domain"}.get(key, "pred")
        ordered(role)
        particle = {"have": "有", "absent": "无", "not_pred": "不", "promote_patient": "受",
                    "modal_possible": "可", "none_satisfy": "靡",
                    "select_theme": "所", "select_agent": "者"}[key.split(".")[0]]
        result = _particle(world, particle, values[role], span)
    else:
        if key.startswith("qual."):
            ordered("head", "mod")
            a, b = values["mod"], values["head"]
        elif key == "object":
            ordered("pred", "patient")
            a, b = values["pred"], values["patient"]
        elif key.startswith("subj."):
            ordered("subject", "pred")
            a, b = values["subject"], values["pred"]
        elif key.startswith("result."):
            ordered("pred", "result")
            a, b = values["pred"], values["result"]
        elif key == "coord":
            ordered("left", "right")
            a, b = values["left"], values["right"]
        else:
            raise _Failure(E.UNKNOWN_NAME, span, op)
        for _, candidate in _candidates(world, a, b, span, explicit_zhi=True):
            if candidate.ast.node.fn.node.id == op:
                return candidate
        raise _Failure(E.CONSTR_ILL_TYPED, span, op)
    if result.ast.node.fn.node.id != op:
        raise _Failure(E.PARTICLE_TYPE, span)
    return result



@dataclass(frozen=True, slots=True)
class _Token:
    k: str
    text: str
    span: Span
    parts: tuple[str, ...] = ()


def _han(c):
    return "\u3400" <= c <= "\u4dbf" or "\u4e00" <= c <= "\u9fff" or "\U00020000" <= c <= "\U0002a6df"


def _initial(c):
    return ("A" <= c <= "Z" or "a" <= c <= "z" or c == "_"
            or "Α" <= c <= "Ρ" or "Σ" <= c <= "Ω" or "α" <= c <= "ω")


def _continuation(c):
    return _initial(c) or "0" <= c <= "9" or "₀" <= c <= "₉" or c == "'"


_HAN_WORDS = set("之所者可受以于沿自至若则即不非无靡凡有而且或与逾具前拼")
_HAN_WORDS.update("互为充要 即且仅即 于尺 不逾 不及 同于 相通 闭合 不具 确拟".split())
_SYMBOLS = {
    "<->": "↔", "->": "→", "|-": "⊩", "<=": "≤", "/\\": "∧", "\\/": "∨",
    ":=": ":=", "~": "¬", "，": ",", "；": ";", "（": "(", "）": ")",
}
_SYMBOLS.update({c: c for c in "↔→⊩≤∧∨¬∀∃()[],:;=<>+/"})
_ORDERED_SYMBOLS = sorted(_SYMBOLS, key=len, reverse=True)
_ASCII_KEYWORDS = {"forall": "∀", "exists": "∃", "pre": "前"}


def _lex(source, world, productive=False):
    if not isinstance(source, str):
        raise _Failure(E.ENCODING)
    if len(source) > MAX_SOURCE_BYTES:
        raise _Failure(E.LIMIT)
    try:
        if len(source.encode("utf-8")) > MAX_SOURCE_BYTES:
            raise _Failure(E.LIMIT)
    except UnicodeEncodeError as exc:
        byte = len(source[:exc.start].encode("utf-8"))
        raise _Failure(E.ENCODING, Span(byte, byte)) from None
    offsets = [0]
    for c in source:
        offsets.append(offsets[-1] + len(c.encode("utf-8")))
    tokens = []
    def emit(k, start, end, text=None, parts=()):
        if len(tokens) >= MAX_TOKENS:
            raise _Failure(E.LIMIT, Span(offsets[start], offsets[end]))
        tokens.append(_Token(k, source[start:end] if text is None else text,
                             Span(offsets[start], offsets[end]), parts))

    vocab = _HAN_WORDS | world.names.keys() | world.ops.keys()
    trie = {}
    for word in vocab:
        if word and all(_han(c) for c in word):
            branch = trie
            for c in word:
                branch = branch.setdefault(c, {})
            branch[""] = word
    i, n = 0, len(source)
    while i < n:
        start = i
        c = source[i]
        if c in " \t\n\r":
            i += 1
        elif c == "#" or source.startswith("--", i):
            while i < n and source[i] not in "\n\r":
                i += 1
        elif c == "«":
            parts = []
            while True:
                end = source.find("»", i + 1)
                word = source[i + 1:end] if end >= 0 else ""
                if not word or any(ord(ch) < 32 or ch in "«»" for ch in word):
                    raise _Failure(E.TOKEN, Span(offsets[start], offsets[i + 1]))
                parts.append(word)
                i = end + 1
                if not source.startswith(".«", i):
                    break
                i += 1
            emit("QUOTED", start, i, ".".join(parts))
        elif _han(c):
            while i < n and _han(source[i]):
                i += 1
            run = source[start:i]
            if run in world.names and run not in _HAN_WORDS and not (productive and len(run) > 1):
                emit("NAME", start, i)
                continue
            j, pending = start, []
            def flush():
                if len(pending) == 1:
                    w, lo, hi = pending[0]
                    emit("NAME", lo, hi, w)
                elif len(pending) == 2:
                    emit("COIN", pending[0][1], pending[-1][2], parts=tuple(p[0] for p in pending))
                elif pending:
                    raise _Failure(E.SEGMENTATION, Span(offsets[pending[0][1]], offsets[pending[-1][2]]))
                pending.clear()
            while j < i:
                branch, end, word = trie, j, None
                while end < i and source[end] in branch:
                    branch = branch[source[end]]
                    end += 1
                    if "" in branch and not (productive and j == start and end == i and end - j > 1):
                        word = branch[""]
                if word is None:
                    raise _Failure(E.SEGMENTATION, Span(offsets[j], offsets[i]))
                end = j + len(word)
                if word in _HAN_WORDS:
                    flush()
                    emit(word, j, end)
                else:
                    pending.append((word, j, end))
                j = end
            flush()
        elif _initial(c):
            i += 1
            while i < n and _continuation(source[i]):
                i += 1
            word = source[start:i]
            emit(_ASCII_KEYWORDS.get(word, "NAME"), start, i)
        elif "0" <= c <= "9" or c == "-" and i + 1 < n and "0" <= source[i+1] <= "9":
            i += c == "-"
            for component in range(2):
                lo = i
                while i < n and "0" <= source[i] <= "9":
                    i += 1
                if i - lo > MAX_LITERAL_DIGITS:
                    raise _Failure(E.LIMIT, Span(offsets[start], offsets[i]))
                if component or i + 1 >= n or source[i] != "/" or not "0" <= source[i+1] <= "9":
                    break
                i += 1
            emit("NUMBER", start, i)
        elif c == "□":
            i += 1
            emit("NAME", start, i)
        elif c == ".":
            i += 1
            emit(".", start, i)
        else:
            symbol = next((s for s in _ORDERED_SYMBOLS if source.startswith(s, i)), None)
            if symbol is None:
                raise _Failure(E.TOKEN, Span(offsets[i], offsets[i + 1]), c)
            i += len(symbol)
            emit(_SYMBOLS[symbol], start, i)

    # Resolve paired mixfix operators before precedence parsing; every delimiter
    # level has its own stack of open 与 tokens.
    out, stack, opens = [], [[]], []
    for tok in tokens:
        k = tok.k
        if k in ("(", "["):
            opens.append(tok)
            stack.append([])
            if len(opens) > MAX_NESTING:
                raise _Failure(E.LIMIT, tok.span)
        elif k in (")", "]"):
            if not opens or opens[-1].k != {")":"(", "]":"["}[k] or stack[-1]:
                raise _Failure(E.SYNTAX, tok.span)
            opens.pop()
            stack.pop()
        elif k == "与":
            stack[-1].append(len(out))
        elif k in ("互为充要", "相通"):
            if not stack[-1]:
                raise _Failure(E.SYNTAX, tok.span)
            idx = stack[-1].pop()
            out[idx] = replace(out[idx], k="WITH_IFF" if k == "互为充要" else "WITH_AGREE")
        if k == "而" and out and out[-1].k == ",":
            comma = out.pop()
            tok = replace(tok, k="COMMA_ER", span=Span(comma.span.start_byte, tok.span.end_byte))
        out.append(tok)
    if opens or stack[0]:
        raise _Failure(E.SYNTAX, opens[-1].span if opens else out[stack[0][-1]].span)
    out.append(_Token("EOF", "", Span(offsets[-1], offsets[-1])))
    return out


def _map_bounds(obj, levels, cutoff=0):
    """Weaken free de Bruijn references when looking up an older binder's type."""
    if levels == 0 or isinstance(obj, (Global, Rat, NamedTy)):
        return obj
    if isinstance(obj, _BinderHole):
        return replace(obj, lift=obj.lift + levels)
    if isinstance(obj, Bound):
        if obj.index < cutoff:
            return obj
        if obj.index + levels < cutoff:
            raise _Failure(E.BINDER_TYPE, detail="inferred domain captures a younger binder")
        return Bound(obj.index + levels)
    if isinstance(obj, Quant):
        return Quant(obj.universal, _map_bounds(obj.domain, levels, cutoff),
                     _map_bounds(obj.body, levels, cutoff + 1))
    if isinstance(obj, Telescope):
        premises = []
        for hyp in obj.premises:
            premises.append(Hyp(_map_bounds(hyp.proposition, levels, cutoff), hyp.binds_proof))
            cutoff += hyp.binds_proof
        return Telescope(tuple(premises), _map_bounds(obj.conclusion, levels, cutoff))
    if isinstance(obj, tuple):
        return tuple(_map_bounds(x, levels, cutoff) for x in obj)
    if isinstance(obj, (Term, Prop, Apply, Binding, Param, IndexTy, FnTy)):
        return type(obj)(*(_map_bounds(getattr(obj, f.name), levels, cutoff) for f in fields(obj)))
    return obj


def _callable(world, value):
    if value.ty == NamedTy("Pred"):
        return replace(value, ty=_pred(NamedTy("State")))
    view = world.call_views.get(value.ty.id) if isinstance(value.ty, NamedTy) else None
    if view is None:
        return value
    decl = world.ids[view.operator]
    return _user_call(world, _global(decl.id, decl.ty, value.span, decl),
                      {view.index_roles[0]: value}, value.span)


def _user_call(world, fn, values, span):
    fn = _callable(world, fn)
    if _op(fn.ast) in {"core.box", "core.gfp"} and isinstance(fn.ty, FnTy):
        bound = {b.role.value: b.value for b in fn.ast.node.bindings}
        if set(values) - _params(fn.ty).keys():
            raise _Failure(E.ROLE_UNKNOWN, span)
        # Every primitive role before the optional subject has a fixed sort.
        base_types = {"rel": NamedTy("Rel"), "pred": NamedTy("PredOp") if _op(fn.ast) == "core.gfp" else NamedTy("Pred")}
        args = {r: _Typed(v, base_types[r], span) for r, v in bound.items()}
        args.update((r.value, v) for r, v in values.items())
        return _builtin(world, _op(fn.ast), args, span)
    if not isinstance(fn.ty, FnTy):
        raise _Failure(E.ARITY, span)
    params = _params(fn.ty)
    if set(values) - params.keys():
        raise _Failure(E.ROLE_UNKNOWN, span)
    for role, v in values.items():
        if not world.fits(v.ty, params[role]):
            raise _Failure(E.ROLE_TYPE, v.span)
    if (_unary_prop(fn.ty) and fn.ty.params[0].role == S.SUBJECT and set(values) == {S.SUBJECT}
            and fn.partial is None):
        return _builtin(world, "core.member", {"subject": values[S.SUBJECT], "domain": fn}, span)
    bindings = tuple(Binding(p.role, values[p.role].ast) for p in fn.ty.params if p.role in values)
    if not bindings:
        raise _Failure(E.ROLE_MISSING, span)
    head, frame = fn.ast, fn.ty
    if fn.partial:
        head, frame = fn.partial.fn, fn.partial.frame
        combined = {b.role: b for b in (*fn.partial.bindings, *bindings)}
        bindings = tuple(combined[p.role] for p in frame.params if p.role in combined)
    partial = _Partial(head, frame, bindings) if len(bindings) < len(frame.params) else None
    ty = _residual(fn.ty, values)
    return _Typed(_wrap(Apply(head, bindings), ty), ty, span, partial=partial)


def _infer_tree(expr, world, env):
    node = expr.node
    if isinstance(node, Global):
        d = world.ids.get(node.id)
        if d is None:
            raise _Failure(E.UNKNOWN_NAME, detail=node.id)
        result = _global(d.id, d.ty, decl=d)
    elif isinstance(node, Bound):
        if type(node.index) is not int or not 0 <= node.index < len(env):
            raise _Failure(E.SCOPE)
        ty = world.resolved(_map_bounds(env[-1-node.index][1], node.index + 1))
        result = _Typed(_wrap(node, ty), ty, ORIGIN)
    elif isinstance(node, Rat):
        _fraction(node)
        result = _Typed(Term(node), NUMBER, ORIGIN)
    elif isinstance(node, Apply):
        args = {b.role.value: _infer_tree(b.value, world, env) for b in node.bindings}
        if isinstance(node.fn.node, Global) and node.fn.node.id.startswith("core."):
            result = _builtin(world, node.fn.node.id, args, ORIGIN)
        else:
            result = _user_call(world, _infer_tree(node.fn, world, env),
                                {S(k):v for k,v in args.items()}, ORIGIN)
    elif isinstance(node, Quant):
        _check_ty(node.domain, world, env)
        body = _infer_tree(node.body, world, (*env, ("", node.domain)))
        if body.ty != PROP:
            raise _Failure(E.ROLE_TYPE)
        result = _Typed(Prop(node), PROP, ORIGIN)
    elif isinstance(node, Telescope):
        for h in node.premises:
            if _infer_tree(h.proposition, world, env).ty != PROP:
                raise _Failure(E.ROLE_TYPE)
            if h.binds_proof:
                env = (*env, ("", IndexTy("Proof", (h.proposition,))))
        if _infer_tree(node.conclusion, world, env).ty != PROP:
            raise _Failure(E.ROLE_TYPE)
        result = _Typed(Prop(node), PROP, ORIGIN)
    else:
        raise _Failure(E.MANIFEST)
    if not alpha_equiv(result.ast, expr):
        raise _Failure(E.ROLE_TYPE, detail="noncanonical or forged expression")
    return result



_INFIX = {
    "↔": (10, "iff"), "WITH_IFF": (10, "iff"), "即且仅即": (10, "iff"),
    "→": (20, "imp"), "即": (20, "imp"),
    "∨": (30, "or"), "或": (30, "or"),
    "∧": (40, "and"), "且": (40, "and"), "而": (40, "and"), "COMMA_ER": (40, "and"),
    "≤": (50, "le"), "不逾": (50, "le"), ">": (50, "gt"), "逾": (50, "gt"),
    "<": (50, "lt"), "不及": (50, "lt"), "=": (50, "eq"), "同于": (50, "eq"),
    "于尺": (50, ""), "+": (60, "add"), "/": (70, "div"), "之": (90, "zhi"),
}
_ATOM_START = {"NAME", "QUOTED", "NUMBER", "(", "COIN", "拼", "."}
_QUANT = {"∀", "∃", "凡", "有"}
_WIDE = _QUANT | {"若", "前"}


def _tag_bound_uses(obj, env):
    """Finish Term/Prop wrappers once after solving provisional binder domains."""
    if isinstance(obj, (Term, Prop)) and isinstance(obj.node, Bound):
        return _wrap(obj.node, env[-1 - obj.node.index])
    if isinstance(obj, Quant):
        domain = yield _tag_bound_uses(obj.domain, env)
        env.append(domain)
        body = yield _tag_bound_uses(obj.body, env)
        env.pop()
        return Quant(obj.universal, domain, body)
    if isinstance(obj, Telescope):
        base = len(env)
        premises = []
        for h in obj.premises:
            proposition = yield _tag_bound_uses(h.proposition, env)
            premises.append(Hyp(proposition, h.binds_proof))
            if h.binds_proof:
                env.append(IndexTy("Proof", (proposition,)))
        conclusion = yield _tag_bound_uses(obj.conclusion, env)
        del env[base:]
        return Telescope(tuple(premises), conclusion)
    if isinstance(obj, tuple):
        values = []
        for item in obj:
            values.append((yield _tag_bound_uses(item, env)))
        return tuple(values)
    if isinstance(obj, (Term, Prop, Apply, Binding, Param, IndexTy, FnTy)):
        values = []
        for f in fields(obj):
            values.append((yield _tag_bound_uses(getattr(obj, f.name), env)))
        return type(obj)(*values)
    return obj


def _drive(gen, *, max_frames=8 * MAX_NESTING + 32):
    # Trampoline recursive descent so the Python call-stack limit is not syntax.
    stack, result = [gen], None
    while stack:
        try:
            child = stack[-1].send(result)
        except StopIteration as done:
            stack.pop()
            result = done.value
        else:
            if max_frames is not None and len(stack) > max_frames:
                raise _Failure(E.LIMIT)
            stack.append(child)
            result = None
    return result


class _Parser:
    def __init__(self, tokens, world, expected=None):
        self.toks = tokens
        self.world = world
        self.i = 0
        self.env = []
        self.levels = {}
        self.expected = expected
        self.inferred_prop = False
        self.closing = {}
        opens = []
        for i, tok in enumerate(tokens):
            if tok.k in ("(", "["):
                opens.append(i)
            elif tok.k in (")", "]"):
                self.closing[opens.pop()] = i
        self.expected_ranges = {}
        self.expect_range(0, len(tokens) - 1, expected)

    def expect_range(self, start, end, ty):
        if ty is None or start >= end:
            return
        while self.toks[start].k == "(" and self.closing[start] == end - 1:
            start, end = start + 1, end - 1
            if start >= end:
                return
        span = Span(self.toks[start].span.start_byte, self.toks[end - 1].span.end_byte)
        self.expected_ranges[span] = ty

    def expect_actual(self, ty):
        if ty is None:
            return
        end = self.i
        while self.toks[end].k not in {",", ")", "]", "EOF"}:
            end = self.closing.get(end, end) + 1
        self.expect_range(self.i, end, ty)

    def peek(self, ahead=0):
        return self.toks[min(self.i + ahead, len(self.toks) - 1)]

    def take(self, kind=None):
        tok = self.peek()
        if kind is not None and kind != tok.k:
            raise _Failure(E.SYNTAX, tok.span, "expected " + kind)
        self.i += 1
        return tok

    def endspan(self, start):
        return Span(start, self.toks[self.i - 1].span.end_byte)

    def name(self):
        tok = self.peek()
        if tok.k not in {"NAME", "QUOTED"}:
            raise _Failure(E.SYNTAX, tok.span, "expected name")
        return self.take()

    def bind(self, name, domain):
        self.levels.setdefault(name, []).append(len(self.env))
        self.env.append((name, domain))

    def leave(self, base):
        while len(self.env) > base:
            name, _ = self.env.pop()
            levels = self.levels[name]
            levels.pop()
            if not levels:
                del self.levels[name]

    def lookup(self, tok, *, global_only=False):
        levels = self.levels.get(tok.text)
        if levels and not global_only:
            level = levels[-1]
            i = len(self.env) - level - 1
            ty = self.world.resolved(_map_bounds(self.env[level][1], i + 1))
            return _Typed(_wrap(Bound(i), ty), ty, tok.span)
        decl = (self.world.ids.get(tok.text) if tok.k == "QUOTED" else None) or self.world.names.get(tok.text)
        if decl is None:
            raise _Failure(E.UNKNOWN_NAME, tok.span, tok.text)
        return _global(decl.id, decl.ty, tok.span, decl)

    def proposition(self, v):
        if not self.world.fits(v.ty, PROP):
            raise _Failure(E.ROLE_TYPE, v.span, "expected proposition")
        return Prop(v.ast.node)

    def parse(self):
        value = _drive(self.expression())
        if self.peek().k != "EOF":
            raise _Failure(E.TRAILING, self.peek().span)
        if self.inferred_prop:
            value = replace(value, ast=_drive(_tag_bound_uses(value.ast, [ty for _, ty in self.env])))
        scale = _scale_of(self.expected)
        if scale is not None and value.ty == NUMBER:
            scale_value = _infer_tree(scale, self.world, ())
            scoped = _attach_scale(value.ast, scale)
            if scoped is not value.ast:
                value = replace(_infer_tree(scoped, self.world, ()), span=value.span)
            if value.ty != self.expected:
                op = "core.quantity" if self.expected.family == "Quantity" else "core.qty"
                value = _builtin(self.world, op, {"scale": scale_value, "value": value}, value.span)
        if not self.world.fits(value.ty, self.expected):
            raise _Failure(E.HEAD_KIND_MISMATCH, value.span)
        return value

    def type_expr(self):
        name = self.name().text
        while self.peek().k == ".":
            self.take()
            name += "." + self.name().text
        if name == "FnType" and self.peek().k == "(":
            self.take("(")
            params = []
            while True:
                label = self.name()
                self.take(":=")
                value = yield self.type_expr()
                if label.text == "returns" or label.text == "body" and self.peek().k == ")":
                    self.take(")")
                    if not params:
                        raise _Failure(E.BINDER_TYPE, label.span)
                    return FnTy(tuple(params), value)
                try:
                    role = S(label.text)
                except ValueError:
                    raise _Failure(E.ROLE_UNKNOWN, label.span) from None
                if any(p.role == role for p in params):
                    raise _Failure(E.ROLE_DUP, label.span)
                params.append(Param(role, value))
                self.take(",")
        if self.peek().k == "[":
            self.take()
            if name == "Pair":
                indices = []
                while (self.peek().k in {"NAME", "QUOTED"}
                       and self.peek().text in self.world.type_names
                       and self.peek(1).k in {",", "]"}):
                    indices.append(Term(Global(self.take().text)))
                    if self.peek().k == "]":
                        self.take()
                        return IndexTy(name, tuple(indices))
                    self.take(",")
                others = yield self.expr_list("]")
                return IndexTy(name, (*indices, *(v.ast for v in others)))
            indices = yield self.expr_list("]")
            if not indices:
                raise _Failure(E.BINDER_TYPE, self.peek().span)
            return IndexTy(name, tuple(v.ast for v in indices))
        if name not in self.world.type_names:
            raise _Failure(E.BINDER_TYPE, self.toks[self.i - 1].span, name)
        return NamedTy(name)

    def expr_list(self, end):
        values = []
        if self.peek().k != end:
            while True:
                values.append((yield self.expression()))
                if self.peek().k != ",":
                    break
                self.take()
        self.take(end)
        return values

    def quant(self, stops):
        token = self.take()
        names = [self.name().text]
        while self.peek().k in {"NAME", "QUOTED"}:
            names.append(self.take().text)
        if len(set(names)) != len(names):
            raise _Failure(E.SCOPE, token.span, "duplicate binder")
        if len(self.env) + len(names) > MAX_NESTING:
            raise _Failure(E.LIMIT, token.span)
        if self.peek().k == ":":
            self.take()
            ty = yield self.type_expr()
            _check_ty(ty, self.world, self.env)
        else:
            ty = _BinderHole(self.world.next_hole, 0)
            self.world.next_hole += 1
        self.take(",")
        base = len(self.env)
        for j, name in enumerate(names):
            self.bind(name, _map_bounds(ty, j))
        body = yield self.expression(stops=stops)
        prop = self.proposition(body)
        self.leave(base)
        if isinstance(ty, _BinderHole):
            ty = self.world.holes.get(ty.key, self.world.scope.binder_default)
            if ty is None:
                raise _Failure(E.BINDER_TYPE, token.span, "unconstrained binder")
            _check_ty(ty, self.world, self.env)
            self.inferred_prop |= ty == PROP
        for j in reversed(range(len(names))):
            prop = Prop(Quant(token.k in ("∀", "凡"), _map_bounds(ty, j), prop))
        return _Typed(prop, PROP, self.endspan(token.span.start_byte))

    def telescope(self, stops):
        first = self.take()
        native = first.k == "若"
        if not native:
            self.take("[")
        pre = []
        base = len(self.env)
        separators = {"且", ",", "则"} if native else {";", "]"}
        if native or self.peek().k != "]":
            while True:
                name = None
                if self.peek().k in {"NAME", "QUOTED"} and self.peek(1).k == ":":
                    name = self.take().text
                    self.take(":")
                prop = self.proposition((yield self.expression(stops=separators)))
                pre.append(Hyp(prop, name is not None))
                if name is not None:
                    self.bind(name, IndexTy("Proof", (prop,)))
                if self.peek().k == ("则" if native else "]"):
                    break
                if native:
                    if self.peek().k == ",":
                        self.take()
                        if self.peek().k == "则":
                            break
                        if self.peek().k == "且":
                            self.take()
                    else:
                        self.take("且")
                else:
                    self.take(";")
        if native:
            self.take("则")
        else:
            self.take("]")
            self.take("⊩")
        conclusion = self.proposition((yield self.expression(stops=stops)))
        self.leave(base)
        return _Typed(Prop(Telescope(tuple(pre), conclusion)), PROP, self.endspan(first.span.start_byte))

    def _looks_like_quant(self):
        k1 = self.peek(1).k
        if k1 not in {"NAME", "QUOTED"}:
            return False
        j = 2
        while self.peek(j).k in {"NAME", "QUOTED"}:
            j += 1
        return self.peek(j).k in {":", ","}

    def expression(self, floor=0, stops=()):
        first = self.peek()
        if first.k in _WIDE and floor == 0:
            if first.k in _QUANT:
                if first.k != "有" or self._looks_like_quant():
                    return (yield self.quant(stops))
            else:
                return (yield self.telescope(stops))
        if first.k in {"非", "¬"}:
            self.take()
            operand = yield self.expression(0 if self.peek().k in _WIDE else 80, stops)
            if first.k == "非" and operand.ty != PROP and self.world.scope.topic is None:
                raise _Failure(E.CONTEXT_REQUIRED, first.span)
            value = _particle(self.world, first.k, operand, self.endspan(first.span.start_byte))
        else:
            value = yield self.application()
        used = set()
        while self.peek().k in _INFIX and self.peek().k not in stops:
            tok = self.peek()
            prec, op = _INFIX[tok.k]
            if prec < floor:
                break
            if prec in (10, 50, 90) and prec in used:
                raise _Failure(E.SYNTAX, tok.span, "nonassociative operator")
            used.add(prec)
            self.take()
            values = {}
            if tok.k == "于尺":
                values["scale"] = yield self.atom()
                if self.peek().k not in {"不逾", "逾", "不及", "同于"}:
                    raise _Failure(E.SYNTAX, self.peek().span)
                op = _INFIX[self.take().k][1]
            elif (prec == 50 or op == "add") and self.peek().k == "[":
                self.take()
                values["scale"] = yield self.expression()
                self.take("]")
            right = yield self.expression(prec if op == "imp" else prec + 1, stops)
            if tok.k == "WITH_IFF":
                self.take("互为充要")
            span = self.endspan(first.span.start_byte)
            if op == "zhi":
                value = _zhi(self.world, value, right, span)
            else:
                values.update(left=value, right=right)
                value = _builtin(self.world, "core." + op, values, span)
        return value

    def application(self):
        first = self.peek()
        value = yield self.morph()
        if self.peek().k == "者":
            self.take()
            value = _particle(self.world, "者", value, self.endspan(first.span.start_byte))
        while self.peek().k in _ATOM_START:
            if self.peek().k == "(" and self.peek().span.start_byte == value.span.end_byte:
                value = yield self.call(value, None, first.span.start_byte)
            else:
                value = _callable(self.world, value)
                if not isinstance(value.ty, FnTy):
                    raise _Failure(E.ARITY, self.peek().span)
                arg = yield self.atom()
                value = _user_call(self.world, value, {value.ty.params[0].role: arg}, self.endspan(first.span.start_byte))
        k = self.peek().k
        if k == "WITH_AGREE":
            self.take()
            right = yield self.atom()
            self.take("于")
            rel = yield self.atom()
            self.take("相通")
            return _builtin(self.world, "core.agree", {"rel": rel, "left": value, "right": right},
                            self.endspan(first.span.start_byte))
        if k == "沿":
            self.take()
            rel = yield self.atom()
            self.take("闭合")
            return _builtin(self.world, "core.closed", {"step_rel": rel, "pred": value}, self.endspan(first.span.start_byte))
        if k in {"具", "不具"}:
            self.take()
            dom = yield self.atom()
            span = self.endspan(first.span.start_byte)
            value = _builtin(self.world, "core.member", {"subject": value, "domain": dom}, span)
            if k == "不具":
                value = _particle(self.world, "¬", value, span)
        return value

    def morph(self):
        tok = self.peek()
        if tok.k in {"不", "可", "受", "无", "靡", "所", "有"}:
            self.take()
            if self.peek().k in _INFIX:
                raise _Failure(E.PARTICLE_TYPE, self.peek().span)
            v = yield self.morph()
            return _particle(self.world, tok.k, v, self.endspan(tok.span.start_byte))
        if tok.k in {"自", "以"}:
            self.take()
            first = yield self.atom()
            self.take("至" if tok.k == "自" else "确拟")
            second = yield self.atom()
            if tok.k == "自":
                op, values = "directed", {"src": first, "dst": second}
            else:
                op, values = "exact_summary", {"summary": first, "live": second}
            return _builtin(self.world, "core." + op, values, self.endspan(tok.span.start_byte))
        return (yield self.atom())

    def coin(self, a, b, span):
        expected = self.expected_ranges.get(span)
        if a.ast == b.ast:
            value = _dup(a, span)
            if not self.world.fits(value.ty, expected):
                raise _Failure(E.DUP_ASPECT, span)
            return value
        return _choose(self.world, _candidates(self.world, a, b, span), expected, span)

    def field(self):
        return self.take() if self.peek().k == "NUMBER" and _digits(self.peek().text) else self.name()

    def atom(self):
        value = yield self.primary()
        start = value.span.start_byte
        while self.peek().k == "." and self.peek().span.start_byte == value.span.end_byte:
            self.take()
            field = self.field()
            projection = self.lookup(replace(field, k="QUOTED", text="." + field.text), global_only=True)
            value = _user_call(self.world, projection, {S.SUBJECT: value}, self.endspan(start))
        return value

    def primary(self):
        tok = self.peek()
        if tok.k == "(":
            self.take()
            value = yield self.expression()
            self.take(")")
            return replace(value, span=self.endspan(tok.span.start_byte))
        if tok.k == "NUMBER":
            self.take()
            num, _, den = tok.text.partition("/")
            try:
                r = _rat(_fraction(Rat(num, den or "1")))
            except _Failure as exc:
                raise _Failure(exc.diag.code, tok.span) from None
            return _Typed(Term(r), NUMBER, tok.span)
        if tok.k == "COIN":
            self.take()
            a, b = (self.lookup(replace(tok, k="NAME", text=p)) for p in tok.parts)
            return self.coin(a, b, tok.span)
        if tok.k == "拼":
            self.take()
            self.take("(")
            a = self.lookup(self.name())
            self.take(",")
            b = self.lookup(self.name())
            self.take(")")
            return self.coin(a, b, self.endspan(tok.span.start_byte))
        if tok.k == ".":
            self.take()
            field = self.field()
            return self.lookup(replace(field, k="QUOTED", text="." + field.text, span=self.endspan(tok.span.start_byte)), global_only=True)
        tok = self.name()
        if self.peek().k == "[" and tok.text in self.world.ops:
            desc = self.world.ops[tok.text]
            self.take()
            indices = yield self.expr_list("]")
            if len(indices) != len(desc.index_roles):
                raise _Failure(E.ARITY, self.endspan(tok.span.start_byte))
            args = dict(zip(desc.index_roles, indices))
            for role in desc.arg_roles:
                if self.peek().k not in _ATOM_START:
                    break
                args[role] = yield self.atom()
            span = self.endspan(tok.span.start_byte)
            if desc.operator.startswith("core."):
                return _builtin(self.world, desc.operator, {k.value:v for k,v in args.items()}, span)
            return _user_call(self.world, self.lookup(replace(tok, text=desc.operator), global_only=True), args, span)
        op = self.world.call_operator(tok.text)
        if tok.k == "QUOTED":
            op = None
        if tok.text.startswith("core."):
            op = tok.text
        if self.peek().k == "(" and self.peek().span.start_byte == tok.span.end_byte:
            descriptor = self.world.ops.get(tok.text) if tok.k != "QUOTED" else None
            order = descriptor.arg_roles if descriptor and not descriptor.index_roles else None
            if op and not op.startswith("core."):
                fn = self.lookup(replace(tok, k="QUOTED", text=op), global_only=True)
                return (yield self.call(fn, None, tok.span.start_byte, order))
            return (yield self.call(None if op else self.lookup(tok), op, tok.span.start_byte, order))
        return self.lookup(tok)

    def call(self, fn, op, start, order=None):
        self.take("(")
        args = {}
        if fn:
            fn = _callable(self.world, fn)
        if order is not None:
            roles = order
        elif op == "core.directed":
            roles = (S.SRC, S.DST)
        elif op and op[5:] in _DOMAIN:
            index, extra = _DOMAIN[op[5:]]
            roles = tuple(map(S, index + extra))
        else:
            roles = tuple(_params(fn.ty)) if fn else ()
        if self.peek().k != ")":
            while True:
                label = self.peek()
                if label.k == "NAME" and self.peek(1).k == ":=":
                    self.take()
                    self.take()
                    try:
                        role = S(label.text)
                    except ValueError:
                        raise _Failure(E.ROLE_UNKNOWN, label.span) from None
                else:
                    role = next((r for r in roles if r not in args), None)
                    if role is None:
                        raise _Failure(E.ARITY, label.span)
                if role in args:
                    raise _Failure(E.ROLE_DUP, label.span)
                if fn:
                    self.expect_actual(_params(fn.ty).get(role))
                args[role] = yield self.expression()
                if self.peek().k != ",":
                    break
                self.take()
        self.take(")")
        span = self.endspan(start)
        if op:
            return _builtin(self.world, op, {k.value:v for k,v in args.items()}, span)
        return _user_call(self.world, fn, args, span)



def _op(expr):
    node = expr.node
    if isinstance(node, Apply) and isinstance(node.fn.node, Global):
        return node.fn.node.id
    return ""


def _attach_scale(expr, scale):
    if not isinstance(expr.node, Apply) or _op(expr) not in ("core.add", "core.div"):
        return expr
    node = expr.node
    if any(b.role == S.SCALE for b in node.bindings):
        return expr  # The constructor already propagated its scale to both operands.
    bindings = tuple(Binding(b.role, _attach_scale(b.value, scale)) if b.role != S.SCALE else b
                     for b in node.bindings)
    if _op(expr) == "core.add" and all(b.role != S.SCALE for b in bindings):
        bindings = (Binding(S.SCALE, scale),) + bindings
    return Term(Apply(node.fn, bindings))


def _check_size(expr):
    stack = [(expr, 0)]
    while stack:
        v, depth = stack.pop()
        if depth > MAX_NESTING:
            raise _Failure(E.LIMIT)
        node = v.node
        if isinstance(node, Apply):
            if _op(v) == "core.add" and all(b.role != S.SCALE for b in node.bindings):
                raise _Failure(E.SCALE)
            stack.append((node.fn, depth + 1))
            stack.extend((b.value, depth + 1) for b in node.bindings)
        elif isinstance(node, Quant):
            stack.append((node.body, depth + 1))
        elif isinstance(node, Telescope):
            stack.append((node.conclusion, depth + 1))
            stack.extend((p.proposition, depth + 1) for p in node.premises)


def _qid(name):
    if not _valid_id(name):
        raise _Failure(E.MANIFEST, detail="unprintable identifier")
    return "«" + name + "»"


def _label(name):
    if name and _initial(name[0]) and all(_continuation(c) for c in name[1:]) and name not in _ASCII_KEYWORDS:
        return name
    return _qid(name)


class _Printer:
    def __init__(self, world, style):
        self.world = world
        self.style = style
        self.used = set(world.names)
        self.next = 0

    def fresh(self):
        while "v" + str(self.next) in self.used:
            self.next += 1
        v = "v" + str(self.next)
        self.next += 1
        return v

    def _type_text(self, ty, env):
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

    def global_name(self, ident):
        d = self.world.ids.get(ident)
        if self.style == "zh" and d:
            for a in d.aliases:
                w = a.spelling
                if (a.namespace == "glyph" and self.world.names.get(w) == d and w
                        and all(_han(c) for c in w) and not any(k in w for k in _HAN_WORDS)):
                    return w
        return _label(ident)

    def verified(self, candidate, expr, env):
        if candidate:
            try:
                parser = _Parser(_lex(candidate, self.world), self.world)
                for name, domain in env:
                    parser.bind(name, domain)
                if alpha_equiv(parser.parse().ast, expr):
                    return candidate
            except _Failure:
                pass
        return None

    def render(self, expr, env=()):
        return _drive(self._text(expr, env), max_frames=None)

    def _text(self, expr, env):
        style = self.style
        zh = style == "zh"
        ascii_mode = style == "ascii"
        n = expr.node
        if isinstance(n, Global):
            return self.global_name(n.id)
        if isinstance(n, Bound):
            if n.index >= len(env):
                raise _Failure(E.SCOPE)
            return env[-1-n.index][0]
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

        args = {b.role.value:b.value for b in n.bindings}
        v = {}
        for role, arg in args.items():
            v[role] = yield self._text(arg, env)
        key = _op(expr).removeprefix("core.") if _op(expr).startswith("core.") else ""
        def operand(role):
            s = v[role]
            if role == "left" and key in {"add", "and", "or"} and _op(args[role]) == "core." + key:
                return s[1:-1]  # The surface parses a left spine at this precedence.
            if isinstance(args[role].node, Telescope):
                return "(" + s + ")"
            return s
        def atom(role):
            s = v[role]
            if isinstance(args[role].node, (Global, Bound, Rat)) or s.startswith("("):
                return s
            return "(" + s + ")"

        if key == "not":
            if zh and _op(args["pred"]) == "core.member":
                dom = args["pred"].node.bindings[-1].value
                short = self.verified("非" + (yield self._text(dom, env)), expr, env)
                if short:
                    return short
            return ("非" if zh else "~" if ascii_mode else "¬") + "(" + v["pred"] + ")"
        if key in {"and", "or", "imp", "iff"}:
            symbol = {"and": ("∧", "且", "/\\"), "or": ("∨", "或", "\\/"),
                      "imp": ("→", "即", "->"), "iff": ("↔", "即且仅即", "<->")}[key][("math","zh","ascii").index(style)]
            return "(" + operand("left") + " " + symbol + " " + operand("right") + ")"
        if key in {"le", "gt", "lt", "eq", "add", "div"}:
            scale = v.get("scale")
            if zh and key in {"le", "gt", "lt", "eq"}:
                sym = ("于尺 " + atom("scale") + " " if scale else "") + {
                    "le":"不逾", "gt":"逾", "lt":"不及", "eq":"同于"}[key]
            else:
                sym = {"le":"<=" if ascii_mode else "≤", "gt":">", "lt":"<", "eq":"=", "add":"+", "div":"/"}[key]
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
            name = key if ascii_mode else {"agree":"同", "ctx_eq":"界同", "closed":"闭"}[key]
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
                prefix = {"absent":"无", "none_satisfy":"靡", "have":"有", "not_pred":"不",
                          "promote_patient":"受", "modal_possible":"可"}[key]
                short = prefix + next(iter(v.values()))
                # Open possession needs a predicate context. Its parent proposes
                # the complete native form below before checking it.
            elif key == "nominalize" and _op(args["body"]).startswith("core.subj."):
                subj, pred = args["body"].node.bindings
                short = (yield self._text(subj.value, env)) + "之" + (yield self._text(pred.value, env))
            if key == "not_pred" and _op(args["pred"]) == "core.have":
                short = "不有" + (yield self._text(args["pred"].node.bindings[0].value, env))
            if short and self.verified(short, expr, env):
                return short
        if isinstance(n.fn.node, Global):
            head = _qid(n.fn.node.id)
        else:
            head = "(" + (yield self._text(n.fn, env)) + ")"
        return head + "(" + ", ".join(r + ":=" + text for r,text in v.items()) + ")"


def print_math(expr: Expr, scope: Scope) -> str:
    return _Printer(_World(scope), "math").render(expr)


def print_zh(expr: Expr, scope: Scope) -> str:
    return _Printer(_World(scope), "zh").render(expr)


def print_ascii(expr: Expr, scope: Scope) -> str:
    return _Printer(_World(scope), "ascii").render(expr)


def alpha_equiv(a: Expr, b: Expr) -> bool:
    # Resolved binders already use de Bruijn indices. Compare iteratively to
    # avoid exhausting the host stack on a long legal left-associated tree.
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


def elaborate(source: str, scope: Scope, *, expected_type: Ty | None = None,
              entry: str = "expr") -> tuple[ElaboratedResult | None, GrammarDiagnostic | None]:
    try:
        if entry not in {"expr", "productive"}:
            raise _Failure(E.SYNTAX, detail="unknown entry")
        diagnostics = validate_scope(scope)
        if diagnostics:
            return None, diagnostics[0]
        world = _World(scope)
        if expected_type is not None:
            if not alpha_equiv(ty_from_dict(ty_to_dict(expected_type)), expected_type):
                raise _Failure(E.BINDER_TYPE)
            _check_ty(expected_type, world, ())
        toks = _lex(source, world, entry == "productive")
        if entry == "productive" and not (toks[0].k == "拼" or len(toks) == 2 and toks[0].k == "COIN"):
            raise _Failure(E.CONSTR_ILL_TYPED, Span(toks[0].span.start_byte, toks[-1].span.end_byte))
        value = _Parser(toks, world, expected_type).parse()
        _check_size(value.ast)
        surfaces = [_Printer(world, style).render(value.ast) for style in ("math", "zh", "ascii")]
        warnings = check_cultural_advisories(tuple(t.text for t in toks))
        return ElaboratedResult(value.ast, value.ty, *surfaces, warnings), None
    except _Failure as exc:
        return None, exc.diag
    except RecursionError:
        return None, _Failure(E.LIMIT).diag
    except (ValueError, TypeError):
        return None, _Failure(E.BINDER_TYPE).diag


def lower_obligation(authored_source: str, scope: Scope, *, target_heading: str | None = None,
                     target_obligation: Expr | None = None, strict_body_match: bool = True
                     ) -> tuple[Expr | None, GrammarDiagnostic | None]:
    result, diag = elaborate(authored_source, scope, expected_type=PROP)
    if diag:
        return None, diag
    if strict_body_match and target_obligation is not None and not alpha_equiv(result.ast, target_obligation):
        return None, _Failure(E.BODY_MISMATCH, Span(0, len(authored_source.encode("utf-8"))),
                              target_heading or "").diag
    return result.ast, None


def evaluate_finite(expr: Expr, scope: Scope, valuation: dict[str, Any]) -> tuple[bool | Rat | None, GrammarDiagnostic | None]:
    def evaluate(e):
        n = e.node
        if isinstance(n, Rat):
            return _fraction(n)
        if isinstance(n, Global):
            item = valuation.get(n.id)
            decl = world.ids.get(n.id)
            if decl is None:
                raise _Failure(E.UNKNOWN_NAME, detail=n.id)
            if type(item) is bool:
                if decl.ty != PROP:
                    raise _Failure(E.ROLE_TYPE, detail=n.id)
                return item
            if decl.ty == PROP or not _is_numeric(decl.ty):
                raise _Failure(E.ROLE_TYPE, detail=n.id)
            if type(item) is int:
                return Fraction(item)
            if type(item) is dict:
                return _fraction(_decode("Rat", item))
            raise _Failure(E.UNSUPPORTED_LOWERING, detail=n.id)
        if not isinstance(n, Apply):
            raise _Failure(E.UNSUPPORTED_LOWERING)
        k = _op(e)
        args = {b.role.value:b.value for b in n.bindings}
        if k in {"core.quantity", "core.qty"}:
            return evaluate(args["value"])
        if k == "core.not":
            value = evaluate(args["pred"])
            if type(value) is not bool:
                raise _Failure(E.ROLE_TYPE)
            return not value
        if k not in {"core.and", "core.or", "core.imp", "core.iff", "core.eq", "core.le", "core.gt",
                     "core.lt", "core.add", "core.div"}:
            raise _Failure(E.UNSUPPORTED_LOWERING, detail=k)
        x, y = evaluate(args["left"]), evaluate(args["right"])
        if k in {"core.and", "core.or", "core.imp", "core.iff"}:
            if type(x) is not bool or type(y) is not bool:
                raise _Failure(E.ROLE_TYPE)
            return {"core.and": x and y, "core.or": x or y, "core.imp": not x or y, "core.iff": x == y}[k]
        if type(x) != type(y):
            raise _Failure(E.ROLE_TYPE)
        if k == "core.eq":
            return x == y
        if not isinstance(x, Fraction):
            raise _Failure(E.ROLE_TYPE)
        if k == "core.div":
            if y == 0:
                raise _Failure(E.DIV_ZERO)
            answer = x / y
        elif k == "core.add":
            answer = x + y
        else:
            scale = args.get("scale")
            if scale is None or not isinstance(scale.node, Global):
                raise _Failure(E.SCALE)
            law = scale.node.id
            if law == "natEqScale":
                return x == y if k == "core.le" else False
            if law != "natOrderedScale":
                raise _Failure(E.UNSUPPORTED_LOWERING, detail="unknown finite scale " + law)
            return {"core.le": x <= y, "core.lt": x < y, "core.gt": x > y}[k]
        _rat(answer)
        return answer

    try:
        _check_size(expr)
        world = _World(scope)
        _infer_tree(expr, world, ())
        value = evaluate(expr)
        if isinstance(value, Fraction):
            value = _rat(value)
        return value, None
    except _Failure as exc:
        return None, exc.diag
    except (TypeError, ValueError):
        return None, _Failure(E.ROLE_TYPE).diag
    except RecursionError:
        return None, _Failure(E.LIMIT).diag


# ---------------------------------------------------------------------------
# Wall 3 Bidirectional Fixed-Point Alignment (K_1..K_5 + K_6a/b/c, Role 23->11->8,
# S1 <= S2 <= S3 + isolated U, Rule 2 idiom_drift & unmapped_yet, 当/否则)
# ---------------------------------------------------------------------------


class Wall3Generator(str, Enum):
    LEAF = "leaf"
    K_1 = "K_1"
    K_2 = "K_2"
    K_3 = "K_3"
    K_4 = "K_4"
    K_5 = "K_5"
    K_6A = "K_6a"
    K_6B = "K_6b"
    K_6C = "K_6c"


class CggRoleSlot(str, Enum):
    AGENT = "agent"
    PATIENT = "patient"
    SUBJECT = "subject"
    MEANS = "means"
    TARGET = "target"
    CONTEXT = "context"
    REL = "rel"
    SCALE = "scale"
    DOMAIN = "domain"
    RESULT = "result"
    BODY = "body"


class KernelRoleSlot(str, Enum):
    ANY = "Any"
    PREMISE = "Premise"
    WITNESS = "Witness"
    DOMAIN = "Domain"
    VALUE = "Value"
    PROOF = "Proof"
    MOTIVE = "Motive"
    ELIM = "Elim"


class RoleSubTag(str, Enum):
    PRIMARY = "primary"
    SUBJECT_SUB = "subjectSub"
    REL_SUB = "relSub"
    SCALE_SUB = "scaleSub"


class KernelStratum(str, Enum):
    S1 = "S1"
    S2 = "S2"
    S3 = "S3"
    U = "U"


_KERNEL_STRATUM_RANK: dict[KernelStratum, int] = {
    KernelStratum.S1: 1,
    KernelStratum.S2: 2,
    KernelStratum.S3: 3,
}


def stratum_le(a: KernelStratum | str, b: KernelStratum | str) -> bool:
    """Partial stratum order: S1 <= S2 <= S3 and U <= U, with U strictly isolated."""
    sa = a if isinstance(a, KernelStratum) else KernelStratum(a)
    sb = b if isinstance(b, KernelStratum) else KernelStratum(b)
    if sa is KernelStratum.U or sb is KernelStratum.U:
        return sa is sb
    return _KERNEL_STRATUM_RANK[sa] <= _KERNEL_STRATUM_RANK[sb]


def stratum_join_isolated(a: KernelStratum | str, b: KernelStratum | str) -> KernelStratum | None:
    """Join-semilattice on {S1, S2, S3}; joining U with any non-U returns None."""
    sa = a if isinstance(a, KernelStratum) else KernelStratum(a)
    sb = b if isinstance(b, KernelStratum) else KernelStratum(b)
    if sa is KernelStratum.U and sb is KernelStratum.U:
        return KernelStratum.U
    if sa is KernelStratum.U or sb is KernelStratum.U:
        return None
    return sa if _KERNEL_STRATUM_RANK[sa] >= _KERNEL_STRATUM_RANK[sb] else sb


ZH23_TO_CGG11: dict[RoleSlot, CggRoleSlot] = {
    RoleSlot.SUBJECT: CggRoleSlot.SUBJECT,
    RoleSlot.AGENT: CggRoleSlot.AGENT,
    RoleSlot.PATIENT: CggRoleSlot.PATIENT,
    RoleSlot.MEANS: CggRoleSlot.MEANS,
    RoleSlot.TARGET: CggRoleSlot.TARGET,
    RoleSlot.LIVE: CggRoleSlot.CONTEXT,
    RoleSlot.SUMMARY: CggRoleSlot.RESULT,
    RoleSlot.CTX: CggRoleSlot.CONTEXT,
    RoleSlot.REL: CggRoleSlot.REL,
    RoleSlot.STEP_REL: CggRoleSlot.REL,
    RoleSlot.SRC: CggRoleSlot.AGENT,
    RoleSlot.DST: CggRoleSlot.PATIENT,
    RoleSlot.SCALE: CggRoleSlot.SCALE,
    RoleSlot.LEFT: CggRoleSlot.AGENT,
    RoleSlot.RIGHT: CggRoleSlot.PATIENT,
    RoleSlot.HEAD: CggRoleSlot.SUBJECT,
    RoleSlot.MOD: CggRoleSlot.CONTEXT,
    RoleSlot.PRED: CggRoleSlot.BODY,
    RoleSlot.DOMAIN: CggRoleSlot.DOMAIN,
    RoleSlot.BODY: CggRoleSlot.BODY,
    RoleSlot.ARG: CggRoleSlot.PATIENT,
    RoleSlot.RESULT: CggRoleSlot.RESULT,
    RoleSlot.VALUE: CggRoleSlot.PATIENT,
}

KERNEL8_TO_CGG11: dict[KernelRoleSlot, CggRoleSlot] = {
    KernelRoleSlot.ANY: CggRoleSlot.BODY,
    KernelRoleSlot.PREMISE: CggRoleSlot.CONTEXT,
    KernelRoleSlot.WITNESS: CggRoleSlot.AGENT,
    KernelRoleSlot.DOMAIN: CggRoleSlot.DOMAIN,
    KernelRoleSlot.VALUE: CggRoleSlot.PATIENT,
    KernelRoleSlot.PROOF: CggRoleSlot.MEANS,
    KernelRoleSlot.MOTIVE: CggRoleSlot.TARGET,
    KernelRoleSlot.ELIM: CggRoleSlot.RESULT,
}

CGG11_TO_KERNEL8: dict[CggRoleSlot, KernelRoleSlot] = {
    CggRoleSlot.BODY: KernelRoleSlot.ANY,
    CggRoleSlot.CONTEXT: KernelRoleSlot.PREMISE,
    CggRoleSlot.AGENT: KernelRoleSlot.WITNESS,
    CggRoleSlot.DOMAIN: KernelRoleSlot.DOMAIN,
    CggRoleSlot.PATIENT: KernelRoleSlot.VALUE,
    CggRoleSlot.MEANS: KernelRoleSlot.PROOF,
    CggRoleSlot.TARGET: KernelRoleSlot.MOTIVE,
    CggRoleSlot.RESULT: KernelRoleSlot.ELIM,
    CggRoleSlot.SUBJECT: KernelRoleSlot.DOMAIN,
    CggRoleSlot.REL: KernelRoleSlot.PREMISE,
    CggRoleSlot.SCALE: KernelRoleSlot.DOMAIN,
}


def project_zh23_to_cgg11(slot: RoleSlot | str) -> CggRoleSlot:
    s = slot if isinstance(slot, RoleSlot) else RoleSlot(slot)
    return ZH23_TO_CGG11[s]


def project_cgg11_to_kernel8(slot: CggRoleSlot | str) -> KernelRoleSlot:
    s = slot if isinstance(slot, CggRoleSlot) else CggRoleSlot(slot)
    return CGG11_TO_KERNEL8[s]


def embed_kernel8_to_cgg11(slot: KernelRoleSlot | str) -> CggRoleSlot:
    s = slot if isinstance(slot, KernelRoleSlot) else KernelRoleSlot(slot)
    return KERNEL8_TO_CGG11[s]


def project_zh23_to_kernel8(slot: RoleSlot | str) -> KernelRoleSlot:
    return project_cgg11_to_kernel8(project_zh23_to_cgg11(slot))


def role_sub_tag(slot: CggRoleSlot | str) -> RoleSubTag:
    s = slot if isinstance(slot, CggRoleSlot) else CggRoleSlot(slot)
    if s is CggRoleSlot.SUBJECT:
        return RoleSubTag.SUBJECT_SUB
    if s is CggRoleSlot.REL:
        return RoleSubTag.REL_SUB
    if s is CggRoleSlot.SCALE:
        return RoleSubTag.SCALE_SUB
    return RoleSubTag.PRIMARY


def restore_role_slot_11(kernel_slot: KernelRoleSlot | str, sub_tag: RoleSubTag | str) -> CggRoleSlot:
    k = kernel_slot if isinstance(kernel_slot, KernelRoleSlot) else KernelRoleSlot(kernel_slot)
    tag = sub_tag if isinstance(sub_tag, RoleSubTag) else RoleSubTag(sub_tag)
    if k is KernelRoleSlot.DOMAIN:
        if tag is RoleSubTag.SUBJECT_SUB:
            return CggRoleSlot.SUBJECT
        if tag is RoleSubTag.SCALE_SUB:
            return CggRoleSlot.SCALE
        return KERNEL8_TO_CGG11[k]
    if k is KernelRoleSlot.PREMISE:
        if tag is RoleSubTag.REL_SUB:
            return CggRoleSlot.REL
        return KERNEL8_TO_CGG11[k]
    return KERNEL8_TO_CGG11[k]


CONSTRUCTION_TO_WALL3_GENERATOR: dict[ConstructionKind, Wall3Generator] = {
    ConstructionKind.MODIFY: Wall3Generator.K_2,
    ConstructionKind.OBJECT: Wall3Generator.K_1,
    ConstructionKind.SUBJECT_PRED: Wall3Generator.K_1,
    ConstructionKind.RESULTATIVE: Wall3Generator.K_4,
    ConstructionKind.COORDINATE: Wall3Generator.K_3,
}

WALL3_ALGEBRA_SPEC: dict[str, dict[str, Any]] = {
    "K_1": {
        "name": "Predicative Role-Typed Abstraction & Application",
        "symbol": "Pi / Lam / App (Let derived)",
        "padoa_theorem": "wall3_k1_app_pi_independent",
        "subsumes": ("C5_extract", "C8_valence"),
    },
    "K_2": {
        "name": "Single-Carrier Subtype & Asymmetric Fiber Refinement",
        "symbol": "Subtype / Restrict / Sigma",
        "padoa_theorem": "wall3_k2_sigma_refine_independent",
        "subsumes": ("C1_modify", "C2_fiber", "C5_bearer"),
    },
    "K_3": {
        "name": "Cartesian Product & Conjunction (Swap derived)",
        "symbol": "Prod / Meet / Swap",
        "padoa_theorem": "wall3_k3_prod_sym_independent",
        "subsumes": ("C6_mutual", "COORDINATE"),
    },
    "K_4": {
        "name": "Quotient, Contextual Summary & Fiber-Pin",
        "symbol": "ContextEq / ExactSummary / FiberPin",
        "padoa_theorem": "wall3_k4_quotient_fiber_independent",
        "subsumes": ("C3_quotient_blindness", "C4_frame", "C8_fiber_pin"),
    },
    "K_5": {
        "name": "Inductive / Coinductive Fixed Point (Reach & Box derived)",
        "symbol": "Lfp / Gfp / Box / Reach",
        "padoa_theorem": "wall3_k5_fixpoint_independent",
        "subsumes": ("C7_redup_iter",),
    },
    "K_6a": {
        "name": "Firewall 1 Empirical Finite-Window Gate",
        "symbol": "WindowClosed / finiteWindow",
        "padoa_theorem": "wall3_k6a_fw1_gate_independent",
        "stratum": "S2",
    },
    "K_6b": {
        "name": "Firewall 2 Normative Taint & ParamIndep Gate",
        "symbol": "ParamIndep / TaintEffect / empty_dyn",
        "padoa_theorem": "wall3_k6b_fw2_gate_independent",
        "stratum": "S3",
    },
    "K_6c": {
        "name": "Wall 4 Stratified Meta-Reference Gate",
        "symbol": "Quote_n / L_{n+1} / Level",
        "padoa_theorem": "wall3_k6c_wall4_gate_independent",
        "stratum": "U",
    },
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
        if op_id.startswith("core.qual.") or op_id.startswith("core.select_theme.") or op_id.startswith("core.select_agent."):
            return Wall3Generator.K_2
        if op_id in {"core.object", "core.not", "core.not_pred", "core.have", "core.absent", "core.modal_possible", "core.promote_patient", "core.none_satisfy"} or op_id.startswith("core.subj."):
            return Wall3Generator.K_1
        if op_id in {"core.coord", "core.and"}:
            return Wall3Generator.K_3
        if op_id in {"core.exact_summary", "core.agree", "core.ctx_eq", "core.nominalize"} or op_id.startswith("core.result."):
            return Wall3Generator.K_4
        if op_id in {"core.closed", "core.box", "core.gfp", "core.each", "core.tentative", "core.intensified"}:
            return Wall3Generator.K_5
        return Wall3Generator.K_1
    return Wall3Generator.LEAF


IDIOM_DRIFT_CRITERIA: tuple[tuple[str, str], ...] = (
    ("T1", "Non-compositionality: meaning(AB) != eval(K_k(A, B))"),
    ("T2", "Diachronic irreversibility: historical shift severed synchronic trace"),
    ("T3", "Atomic holistic binding: bound as Term.Const(holistic_id)"),
    ("T4", "Rule 2 & Firewall honesty: explicit idiom_drift tag, never erases unmapped_yet"),
)

IDIOM_DRIFT_LEXICON: dict[str, dict[str, Any]] = {
    "东西": {
        "word": "东西",
        "tag": "idiom_drift",
        "criteria": ("T1", "T2", "T3", "T4"),
        "target_coord": "domain_entity_carrier",
        "literal_parts": ("东", "西"),
    },
    "马上": {
        "word": "马上",
        "tag": "idiom_drift",
        "criteria": ("T1", "T2", "T3", "T4"),
        "target_coord": "temporal_immediate",
        "literal_parts": ("马", "上"),
    },
    "左右": {
        "word": "左右",
        "tag": "idiom_drift_when_approx",
        "criteria": ("T1", "T2", "T3", "T4"),
        "target_coord": "approx_neighborhood",
        "compositional_coord": "chiral_pair",
        "compositional_generator": "K_3",
        "literal_parts": ("左", "右"),
    },
}

UNMAPPED_YET_GLYPHS: frozenset[str] = frozenset({"如"})
UNMAPPED_YET_FRAMES: dict[str, tuple[str, ...]] = {
    "假如": ("假", "如"),
    "如果": ("如", "果"),
    "如何": ("如", "何"),
}

CLASSICAL_REDUCTIONS_WALL3: dict[str, tuple[str, ...]] = {
    "否则": ("不", "然", "则"),
}

DANG_THREE_WAY_SPLIT: dict[str, dict[str, str]] = {
    "当[↔]": {"glyph": "即", "substrate_group": "logic_combinators", "stratum": "S1"},
    "当[now]": {"glyph": "今", "substrate_group": "aspect_and_degree_operators", "stratum": "S1"},
    "当[O]": {"glyph": "应", "substrate_group": "normative_modals_fw2", "stratum": "S3"},
}

CHANG_THREE_WAY_SPLIT: dict[str, dict[str, str]] = {
    "常[恒]": {"glyph": "恒", "substrate_group": "aspect_and_degree_operators", "stratum": "S1", "time_atom": "dao"},
    "常[频]": {"glyph": "频", "substrate_group": "finite_empirical_monitor", "stratum": "S2", "time_atom": "ji"},
    "常[纲]": {"glyph": "纲", "substrate_group": "normative_modals_fw2", "stratum": "S3", "time_atom": "wei"},
}

F5_TEMPORAL_LEXICON: dict[str, dict[str, str]] = {
    "永": {"time_atom": "dao", "stratum": "S1", "role": "eternal_invariant"},
    "恒": {"time_atom": "dao", "stratum": "S1", "role": "constant_invariant"},
    "常@恒": {"time_atom": "dao", "stratum": "S1", "role": "constant_invariant"},
    "始": {"time_atom": "dao", "stratum": "S1", "role": "initial_boundary_t0"},
    "终": {"time_atom": "dao", "stratum": "S1", "role": "terminal_boundary"},
    "尽": {"time_atom": "dao", "stratum": "S1", "role": "exhaustion_bound"},
    "已": {"time_atom": "ji", "stratum": "S2", "role": "closed_past"},
    "既": {"time_atom": "ji", "stratum": "S2", "role": "perfective_past"},
    "曾": {"time_atom": "ji", "stratum": "S2", "role": "experiential_past"},
    "常@频": {"time_atom": "ji", "stratum": "S2", "role": "empirical_frequency"},
    "先": {"time_atom": "ji", "stratum": "S1", "role": "prior_predecessor"},
    "早": {"time_atom": "ji", "stratum": "S1", "role": "early_phase"},
    "仍": {"time_atom": "ji", "stratum": "S2", "role": "persistence_from_past"},
    "今": {"time_atom": "jin", "stratum": "S1", "role": "present_pt_anchor"},
    "当@今": {"time_atom": "jin", "stratum": "S1", "role": "present_pt_anchor"},
    "乃": {"time_atom": "jin", "stratum": "S1", "role": "consequent_transition"},
    "遂": {"time_atom": "jin", "stratum": "S1", "role": "顺势遂行_sequential_now"},
    "渐": {"time_atom": "jin", "stratum": "S1", "role": "continuous_drift"},
    "顿": {"time_atom": "jin", "stratum": "S1", "role": "abrupt_phase_jump"},
    "愈": {"time_atom": "jin", "stratum": "S1", "role": "accelerating_gradient"},
    "将": {"time_atom": "wei", "stratum": "S1", "role": "future_projection"},
    "未": {"time_atom": "wei", "stratum": "S1", "role": "not_yet_open_future"},
    "暂": {"time_atom": "wei", "stratum": "S1", "role": "transient_window"},
    "后": {"time_atom": "wei", "stratum": "S1", "role": "posterior_successor"},
    "晚": {"time_atom": "wei", "stratum": "S1", "role": "late_phase"},
    "待": {"time_atom": "wei", "stratum": "S1", "role": "weak_until_open"},
    "再": {"time_atom": "wei", "stratum": "S1", "role": "recurrence_step"},
    "常@纲": {"time_atom": "wei", "stratum": "S3", "role": "normative_precept"},
}

_DANG_SAFE_WORDS: tuple[str, ...] = (
    "当@即", "当@今", "当@应", "当下", "当前", "当时", "适当", "恰当", "相当", "应当", "当然", "当选", "当做", "当作", "当成", "担当",
)
_CHANG_SAFE_WORDS: tuple[str, ...] = (
    "常@恒", "常@频", "常@纲", "正常", "异常", "非常", "日常", "通常", "寻常", "经常", "常常", "常见", "常用", "常驻", "常态",
)
_TEMPORAL_CLAUSE_MARKERS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("ji", ("过去", "曾经", "以前", "历史", "先前", "去年", "前年", "三年", "多年", "向来", "一向", "早已", "已经", "常@频", "经常", "常常", "陈读", "冻符", "已", "曾", "既")),
    ("jin", ("现在", "当下", "目前", "此刻", "当前", "正在", "如今", "眼前", "今天", "今日", "当@今", "马上", "序读", "活柄", "今")),
    ("wei", ("未来", "以后", "今后", "将来", "即将", "快要", "将会", "当@应", "常@纲", "应当", "应该", "必须", "愿", "将", "未", "暂")),
    ("dao", ("永远", "永恒", "始终", "永不", "一直", "总是", "必然", "必定", "常@恒", "永证", "恒", "永", "必")),
)
_NORMATIVE_MARKERS: tuple[str, ...] = ("应当", "应该", "必须", "当@应", "常@纲", "愿", "勿", "应")
_META_DENIAL_MARKERS: tuple[str, ...] = (
    "并非", "绝非", "不能说", "不意味着", "推不出", "无法推出", "不等于",
    "并不是", "并不代表", "并不能说明", "不能由", "不能从",
)


def _detect_unsplit_homographs(clause: str) -> list[dict[str, Any]]:
    leaks: list[dict[str, Any]] = []
    masked_dang = clause
    for w in _DANG_SAFE_WORDS:
        masked_dang = masked_dang.replace(w, "")
    if "当且仅当" in masked_dang:
        leaks.append({
            "code": "E-CGG-FW2-DANG-LEAK",
            "token": "当且仅当",
            "allowed_splits": ("当@即", "当@今", "当@应"),
        })
        masked_dang = masked_dang.replace("当且仅当", "")
    if "当" in masked_dang:
        leaks.append({
            "code": "E-CGG-FW2-DANG-LEAK",
            "token": "当",
            "allowed_splits": ("当@即", "当@今", "当@应"),
        })

    masked_chang = clause
    for w in _CHANG_SAFE_WORDS:
        masked_chang = masked_chang.replace(w, "")
    if "常" in masked_chang:
        leaks.append({
            "code": "E-CGG-FW2-CHANG-LEAK",
            "token": "常",
            "allowed_splits": ("常@恒", "常@频", "常@纲"),
        })
    return leaks


def audit_everyday_temporal_mix(text: str) -> dict[str, Any]:
    """Audit mixed past/present/future/eternal everyday Chinese clauses via V4 TimeSupport + FW1/FW2."""
    from daoli.cgg_reference import TimeAtom, TimeSupport

    raw_clauses = [c.strip() for c in re.split(r"[，。；、！？,;]+", text.strip()) if c.strip()]
    atom_map = {
        "dao": TimeAtom.DAO,
        "ji": TimeAtom.JI,
        "jin": TimeAtom.JIN,
        "wei": TimeAtom.WEI,
    }
    ts_total = TimeSupport.empty()
    clause_reports: list[dict[str, Any]] = []
    homograph_leaks: list[dict[str, Any]] = []
    tracks: dict[str, list[str]] = {
        "ji_past_s2": [],
        "jin_present_live": [],
        "dao_invariant_s1": [],
        "wei_future_s3": [],
    }
    has_normative = False
    has_descriptive = False

    for idx, clause in enumerate(raw_clauses):
        found_atoms: list[str] = []
        matched_markers: dict[str, list[str]] = {}
        clause_ts = TimeSupport.empty()
        for atom_key, markers in _TEMPORAL_CLAUSE_MARKERS:
            hits = [m for m in markers if m in clause]
            if hits:
                found_atoms.append(atom_key)
                matched_markers[atom_key] = hits
                clause_ts = clause_ts.join(TimeSupport.singleton(atom_map[atom_key]))
        ts_total = ts_total.join(clause_ts)

        leaks = _detect_unsplit_homographs(clause)
        for lk in leaks:
            homograph_leaks.append({"clause_index": idx, "clause": clause, **lk})

        norm_hits = [m for m in _NORMATIVE_MARKERS if m in clause]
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
            "index": idx,
            "text": clause,
            "atoms": found_atoms,
            "matched_markers": matched_markers,
            "time_support": clause_ts.to_dict(),
            "homograph_leaks": leaks,
            "normative_markers": norm_hits,
        })

    raw_fw1_leap = ts_total.fw1_past_to_eternal_mix() or ("永证" in text)
    raw_fw2_leap = has_descriptive and has_normative
    meta_denial_hits = [m for m in _META_DENIAL_MARKERS if m in text]
    has_meta_denial = bool(meta_denial_hits) and not homograph_leaks
    fw1_meta_denial = raw_fw1_leap and has_meta_denial
    fw2_meta_denial = raw_fw2_leap and has_meta_denial
    fw1_leap = raw_fw1_leap and not fw1_meta_denial
    fw2_leap = raw_fw2_leap and not fw2_meta_denial
    needs_split = ts_total.split_required() or bool(homograph_leaks) or fw1_leap or fw2_leap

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
        "requires_track_split": needs_split,
        "recommended_tracks": tracks,
    }


def classify_surface_token_rule2(token: str, *, context_tag: str = "") -> dict[str, Any]:
    """Classify Rule 2 boundary tokens (idiom_drift, unmapped_yet, 当 split, 否则 expansion)."""
    if token in UNMAPPED_YET_GLYPHS:
        return {
            "token": token,
            "rule2_tag": "unmapped_yet",
            "stratum": "S1",
            "preserved": True,
            "note": "依然未知 (Rule 2: zero hits != deadwood)",
        }
    if token in UNMAPPED_YET_FRAMES:
        return {
            "token": token,
            "rule2_tag": "unmapped_yet_frame",
            "parts": UNMAPPED_YET_FRAMES[token],
            "unmapped_part": "如",
            "stratum": "S1",
        }
    if token in IDIOM_DRIFT_LEXICON:
        entry = dict(IDIOM_DRIFT_LEXICON[token])
        if token == "左右" and context_tag == "chiral_pair":
            return {
                "token": token,
                "rule2_tag": "compositional",
                "algebra_ctor": "K_3",
                "target_coord": "chiral_pair",
                "stratum": "S1",
            }
        return {
            "token": token,
            "rule2_tag": entry["tag"],
            "criteria": entry["criteria"],
            "target_coord": entry["target_coord"],
            "stratum": "S1",
        }
    if token in CLASSICAL_REDUCTIONS_WALL3:
        return {
            "token": token,
            "rule2_tag": "closed_reduction",
            "expansion": CLASSICAL_REDUCTIONS_WALL3[token],
            "lean_anchor": "StructuralBasis.MinimalGenerators.fouze_iff_not_then",
            "stratum": "S1",
        }
    if token == "当":
        if context_tag in DANG_THREE_WAY_SPLIT:
            split = DANG_THREE_WAY_SPLIT[context_tag]
            return {
                "token": token,
                "rule2_tag": "dang_split_resolved",
                "resolved_glyph": split["glyph"],
                "substrate_group": split["substrate_group"],
                "stratum": split["stratum"],
            }
        return {
            "token": token,
            "rule2_tag": "homograph_requires_split",
            "error_code": "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
            "allowed_splits": tuple(DANG_THREE_WAY_SPLIT.values()),
        }
    if token == "常":
        if context_tag in CHANG_THREE_WAY_SPLIT:
            split = CHANG_THREE_WAY_SPLIT[context_tag]
            return {
                "token": token,
                "rule2_tag": "chang_split_resolved",
                "resolved_glyph": split["glyph"],
                "substrate_group": split["substrate_group"],
                "stratum": split["stratum"],
                "time_atom": split["time_atom"],
            }
        return {
            "token": token,
            "rule2_tag": "homograph_requires_split",
            "error_code": "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
            "allowed_splits": tuple(CHANG_THREE_WAY_SPLIT.values()),
        }
    return {"token": token, "rule2_tag": "compositional"}

