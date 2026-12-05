"""Projection-Loss, Discourse Turn-Seam & Situationality Audit Engine (Row PRC3).

Pure Python 3.11+ standard library (`-O`-safe, zero `assert`, zero `float`, zero `eval`,
zero host/subprocess calls — strictly `wasm_pure: true` for Phase 4A Rust->`wasm32`
differential parity with `daoli-core`).

Implements the formal pairing `(X_full, X_verbal = pi_lang(X_full), Loss(pi_lang))`
anchored to the 0-axiom Lean 4 package `ProjectionAudit`:
  1. Exact canonical `Rat` (`{"tag":"Rat","num":"...","den":"..."}`, reduced, `den > 0`,
     unique zero `"0"/"1"` — compatible with `PRC2` & `PRC4` base-2^30 codecs).
  2. Deterministic JSON-AST expression evaluator (`ExprNode`) over finite state spaces.
  3. Paired dual emitter (`project_to_verbal`) producing pure verbal/`文` renderings
     alongside an exhaustively accounted `LossLedger` (`KEPT | COARSENED | DROPPED |
     DEFAULT_FIXED | STRATUM_CROSSED`).
  4. Automated situationality classifier via finite-model fiber splitting & premise ablation
     (`BENIGN_COMPRESSION` / `REDUNDANT_WITHIN_BOUND`, `SITUATIONAL_TYPE_1_PREMISE`,
     `SITUATIONAL_TYPE_2_CROSSED_CONTEXT`, `SITUATIONAL_TYPE_3_EVALUATIVE_F2`) plus
     exportable `0`-axiom Lean 4 split witnesses.
  5. Multi-step discourse & turn (`转折`) seam auditor (`SOUND_SEAM`, `SEAM_LEAK`,
     `GENUINE_REGIME_TURN`, `UNSCOPED_CONTRADICTION`, `FIREWALL2_SMUGGLING_TURN`).
  6. Two-projection real-situation confrontation (`confront_situation`) separating
     `ATTRIBUTION_KER_PI_LANG` (verbal compression mismatch) from
     `ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT` (Firewall 1 empirical model defeat) and
     `ATTRIBUTION_CONSISTENT_NOT_ETERNAL` (Firewall 1: never `VALID`).
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from math import gcd
import re
from typing import Any, Mapping, Sequence

SCHEMA_ID: str = "prc3-projection-audit-v1"
SCHEMA_VERSION: int = 1

# ---------------------------------------------------------------------------
# Unified Verdicts, Stratum Taint Lattice & Exit Codes (PRC1/PRC2/PRC4 aligned)
# ---------------------------------------------------------------------------

VERDICT_REFUTED: str = "REFUTED"
VERDICT_WITNESS_FOUND: str = "WITNESS_FOUND"
VERDICT_UNDECIDED_BOUNDED: str = "UNDECIDED_BOUNDED"
VERDICT_UNBOUNDED_DELEGATE: str = "UNBOUNDED_DELEGATE_TO_LEAN"

ABLATION_ESSENTIAL: str = "SEPARATING_ESSENTIAL"
ABLATION_REDUNDANT: str = "REDUNDANT_WITHIN_BOUND"
ABLATION_UNDECIDED: str = "ABLATION_UNDECIDED"

COMPILE_ERR_SMUGGLE: str = "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN"
COMPILE_ERR_FLOAT: str = "COMPILE_ERROR:FLOAT_FORBIDDEN"
COMPILE_ERR_DIV_ZERO: str = "COMPILE_ERROR:DIV_ZERO"
STRATUM_MISMATCH = "COMPILE_ERROR:STRATUM_MISMATCH"
COMPILE_ERR_SCHEMA: str = "COMPILE_ERROR:SCHEMA_INVALID"

TAMPER_FORGED_VALID: str = "REJECTED_TAMPER:FORGED_ETERNAL_VALID"
TAMPER_SINGLETON: str = "REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER"
TAMPER_S3_ANCHOR: str = "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN"
TAMPER_UNFAITHFUL_LEDGER: str = "REJECTED_TAMPER:UNFAITHFUL_LOSS_LEDGER"

EXIT_CODES_ZERO: frozenset[str] = frozenset({
    VERDICT_WITNESS_FOUND,
    VERDICT_UNDECIDED_BOUNDED,
    VERDICT_UNBOUNDED_DELEGATE,
})
EXIT_CODES_THREE: frozenset[str] = frozenset({VERDICT_REFUTED})


def verdict_exit_code(verdict: str) -> int:
    """Map PRC3 verdict to unified PRC1/PRC4 CLI exit code (0/1/2/3/4)."""
    if verdict.startswith("COMPILE_ERROR:") or verdict.startswith("REJECTED_TAMPER:"):
        return 4
    if verdict in EXIT_CODES_THREE:
        return 3
    if verdict in EXIT_CODES_ZERO:
        return 0
    return 2


class Stratum(str, Enum):
    """Explicit epistemic stratum (no Ord derivation; use `stratum_le`)."""

    S1_0AX = "S1/0ax"
    S1_STD3 = "S1/Std3"
    S2 = "S2"
    S2_AT_V = "S2@V"
    S3 = "S3"
    U = "U"


_STRATUM_RANK: dict[Stratum, int] = {
    Stratum.S1_0AX: 1,
    Stratum.S1_STD3: 1,
    Stratum.S2: 2,
    Stratum.S2_AT_V: 3,
    Stratum.S3: 4,
}


def stratum_le(lhs: Stratum, rhs: Stratum) -> bool:
    """Firewall-2 safe partial order: U is strictly isolated; S1 <= S2 <= S2@V <= S3."""
    if lhs is Stratum.U or rhs is Stratum.U:
        return lhs is rhs
    return _STRATUM_RANK[lhs] <= _STRATUM_RANK[rhs]


def stratum_join_isolated(lhs: Stratum, rhs: Stratum) -> Stratum | None:
    """Firewall-2 isolated join: `U` never mixes with `{S1_0ax, S1_std3, S2, S2@V, S3}`."""
    if lhs is Stratum.U and rhs is Stratum.U:
        return Stratum.U
    if lhs is Stratum.U or rhs is Stratum.U:
        return None
    return lhs if _STRATUM_RANK[lhs] >= _STRATUM_RANK[rhs] else rhs


class RoleSlot(str, Enum):
    """Directional role slots aligned with PRC2 `zh_grammar.RoleSlot`."""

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
    RESULT = "result"
    VALUE = "value"
    STATE = "state"
    ACTION = "action"
    GUARD = "guard"
    RESERVE = "reserve"
    THRESHOLD = "threshold"


WALL3_AUDIT_ROLE_TO_KERNEL8: dict[RoleSlot, str] = {
    RoleSlot.SUBJECT: "Domain",
    RoleSlot.AGENT: "Witness",
    RoleSlot.PATIENT: "Value",
    RoleSlot.MEANS: "Proof",
    RoleSlot.TARGET: "Motive",
    RoleSlot.LIVE: "Domain",
    RoleSlot.SUMMARY: "Domain",
    RoleSlot.CTX: "Premise",
    RoleSlot.REL: "Premise",
    RoleSlot.STEP_REL: "Premise",
    RoleSlot.SRC: "Domain",
    RoleSlot.DST: "Motive",
    RoleSlot.SCALE: "Domain",
    RoleSlot.RESULT: "Elim",
    RoleSlot.VALUE: "Value",
    RoleSlot.STATE: "Domain",
    RoleSlot.ACTION: "Any",
    RoleSlot.GUARD: "Premise",
    RoleSlot.RESERVE: "Value",
    RoleSlot.THRESHOLD: "Domain",
}


def project_audit_role_to_kernel8(role: RoleSlot) -> str:
    """Project `projection_audit.RoleSlot` (20) onto `KernelRoleSlot` (8)."""
    return WALL3_AUDIT_ROLE_TO_KERNEL8[role]


class PremiseKind(str, Enum):
    DYNAMIC_PREMISE = "dynamic_premise"
    THRESHOLD = "threshold"
    COUPLING_SEAM = "coupling_seam"
    CONTEXT_INDEX = "context_index"
    QUANTIFIER_ORDER = "quantifier_order"
    OBS_INTERFACE = "obs_interface"
    EVALUATIVE_S3 = "evaluative_s3"


class LossStatus(str, Enum):
    KEPT = "KEPT"
    COARSENED = "COARSENED"
    DROPPED = "DROPPED"
    DEFAULT_FIXED = "DEFAULT_FIXED"
    STRATUM_CROSSED = "STRATUM_CROSSED"


class SituationalClass(str, Enum):
    BENIGN_COMPRESSION = "BENIGN_COMPRESSION"
    SITUATIONAL_TYPE_1_PREMISE = "SITUATIONAL_TYPE_1_PREMISE"
    SITUATIONAL_TYPE_2_CROSSED_CONTEXT = "SITUATIONAL_TYPE_2_CROSSED_CONTEXT"
    SITUATIONAL_TYPE_3_EVALUATIVE_F2 = "SITUATIONAL_TYPE_3_EVALUATIVE_F2"
    ABLATION_UNDECIDED = "ABLATION_UNDECIDED"


class TurnKind(str, Enum):
    THEREFORE = "therefore"
    HOWEVER = "however"
    UNLESS = "unless"
    THEREFORE_OUGHT = "therefore_ought"


class TurnAuditClass(str, Enum):
    SOUND_SEAM = "SOUND_SEAM"
    SEAM_DEFICIT_ONLY = "SEAM_DEFICIT_ONLY"
    TURN_EVIDENCE_UNDECIDED = "TURN_EVIDENCE_UNDECIDED"
    SEAM_LEAK = "SEAM_LEAK"
    GENUINE_REGIME_TURN = "GENUINE_REGIME_TURN"
    UNSCOPED_CONTRADICTION = "UNSCOPED_CONTRADICTION"
    FIREWALL2_SMUGGLING_TURN = "FIREWALL2_SMUGGLING_TURN"


class AttributionClass(str, Enum):
    VISIBLE_PREMISE_MISMATCH = "ATTRIBUTION_VISIBLE_PREMISE_MISMATCH"
    MODEL_PREDICTED_FAILURE = "ATTRIBUTION_MODEL_PREDICTED_FAILURE"
    KER_PI_LANG = "ATTRIBUTION_KER_PI_LANG"
    KER_PI_MODEL_F1_DEFEAT = "ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT"
    CONSISTENT_NOT_ETERNAL = "ATTRIBUTION_CONSISTENT_NOT_ETERNAL"


class AuditError(ValueError):
    """Structured PRC3 audit / tamper error carrying a canonical verdict code."""

    def __init__(self, verdict: str, detail: str) -> None:
        super().__init__(detail)
        self.verdict = verdict
        self.detail = detail


# ---------------------------------------------------------------------------
# Exact Rational Codec (`Rat` — zero float, canonical reduced form)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Rat:
    """Canonical reduced rational (`den > 0`, `gcd(|num|, den) == 1`, zero = `0/1`)."""

    num: str
    den: str

    def to_fraction(self) -> Fraction:
        return Fraction(int(self.num), int(self.den))

    def to_dict(self) -> dict[str, str]:
        return {"tag": "Rat", "num": self.num, "den": self.den}


def rat_from_fraction(value: Fraction) -> Rat:
    if value == 0:
        return Rat("0", "1")
    n = value.numerator
    d = value.denominator
    if d < 0:
        n, d = -n, -d
    g = gcd(abs(n), d)
    return Rat(str(n // g), str(d // g))


def parse_exact_scalar(raw: Any, ctx: str = "value") -> bool | Fraction | str:
    """Parse exact scalar (bool, int, Rat dict, or label str); reject float."""
    if isinstance(raw, bool):
        return raw
    if isinstance(raw, float):
        raise AuditError(COMPILE_ERR_FLOAT, f"Floating-point literal forbidden in {ctx}: {raw!r}")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, Mapping) and raw.get("tag") == "Rat":
        if isinstance(raw.get("num"), float) or isinstance(raw.get("den"), float):
            raise AuditError(COMPILE_ERR_FLOAT, f"Float inside Rat in {ctx}")
        _require(set(raw) == {"tag", "num", "den"} and all(isinstance(raw.get(k), str)
                 and re.fullmatch(r"-?[0-9]+", raw[k]) for k in ("num", "den")), f"Malformed Rat in {ctx}")
        try:
            n = int(raw["num"])
            d = int(raw["den"])
        except (KeyError, ValueError) as exc:
            raise AuditError(COMPILE_ERR_SCHEMA, f"Malformed Rat in {ctx}: {raw!r}") from exc
        if d == 0:
            raise AuditError(COMPILE_ERR_DIV_ZERO, f"Zero denominator in {ctx}")
        if d < 0:
            n, d = -n, -d
        return Fraction(n, d)
    if isinstance(raw, str):
        return raw
    raise AuditError(COMPILE_ERR_SCHEMA, f"Unsupported scalar in {ctx}: {raw!r}")


def reject_floats_deep(obj: Any, path: str = "$") -> None:
    """Reject any JSON floating-point number anywhere in an input payload."""
    if isinstance(obj, float):
        raise AuditError(COMPILE_ERR_FLOAT, f"Floating-point value forbidden at {path}: {obj!r}")
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            reject_floats_deep(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            reject_floats_deep(item, f"{path}[{idx}]")


def canonical_key(val: bool | Fraction | str) -> tuple:
    if isinstance(val, bool):
        return ("bool", val)
    if isinstance(val, Fraction):
        return ("rat", val.numerator, val.denominator)
    if isinstance(val, str):
        return ("str", val)
    raise AuditError(COMPILE_ERR_SCHEMA, "Expected parsed exact scalar")


def encode_exact_scalar(val: bool | Fraction | str) -> Any:
    if isinstance(val, bool) or isinstance(val, str):
        return val
    return rat_from_fraction(val).to_dict()


# ---------------------------------------------------------------------------
# Pure Deterministic JSON-AST Expression Evaluator (Zero `eval()`)
# ---------------------------------------------------------------------------

def _as_bool(val: Any, op: str) -> bool:
    if not isinstance(val, bool):
        raise AuditError(COMPILE_ERR_SCHEMA, f"Operator {op!r} expects bool, got {val!r}")
    return val


def _as_frac(val: Any, op: str) -> Fraction:
    if isinstance(val, bool) or not isinstance(val, Fraction):
        raise AuditError(COMPILE_ERR_SCHEMA, f"Operator {op!r} expects exact number, got {val!r}")
    return val


def eval_expr(node: Mapping[str, Any], env: Mapping[str, bool | Fraction | str]) -> bool | Fraction | str:
    """Evaluate a pure JSON-AST `ExprNode` deterministically over exact scalars."""
    op = node.get("op")
    if op == "var":
        name = node.get("name")
        if not isinstance(name, str) or name not in env:
            raise AuditError(COMPILE_ERR_SCHEMA, f"Unbound variable in ExprNode: {name!r}")
        return env[name]
    if op == "const":
        return parse_exact_scalar(node.get("value"), "const")
    if op == "rat":
        return parse_exact_scalar({"tag": "Rat", "num": node.get("num"), "den": node.get("den")}, "rat")
    if op == "not":
        return not _as_bool(eval_expr(node["arg"], env), "not")
    if op == "and":
        args = node.get("args", ())
        return all(_as_bool(eval_expr(a, env), "and") for a in args)
    if op == "or":
        args = node.get("args", ())
        return any(_as_bool(eval_expr(a, env), "or") for a in args)
    if op == "imp":
        lhs = _as_bool(eval_expr(node["left"], env), "imp")
        rhs = _as_bool(eval_expr(node["right"], env), "imp")
        return (not lhs) or rhs
    if op == "iff":
        lhs = _as_bool(eval_expr(node["left"], env), "iff")
        rhs = _as_bool(eval_expr(node["right"], env), "iff")
        return lhs == rhs
    if op in {"eq", "ne"}:
        lhs = eval_expr(node["left"], env)
        rhs = eval_expr(node["right"], env)
        if type(lhs) is not type(rhs):
            raise AuditError(COMPILE_ERR_SCHEMA, f"Type mismatch in {op}: {lhs!r} vs {rhs!r}")
        return (lhs == rhs) if op == "eq" else (lhs != rhs)
    if op in {"le", "lt", "ge", "gt"}:
        lhs = _as_frac(eval_expr(node["left"], env), op)
        rhs = _as_frac(eval_expr(node["right"], env), op)
        if op == "le":
            return lhs <= rhs
        if op == "lt":
            return lhs < rhs
        if op == "ge":
            return lhs >= rhs
        return lhs > rhs
    if op in {"add", "sub", "mul", "min", "max"}:
        if "args" in node:
            vals = [_as_frac(eval_expr(a, env), op) for a in node["args"]]
            if not vals:
                raise AuditError(COMPILE_ERR_SCHEMA, f"Empty args in {op}")
            if op == "add":
                total = Fraction(0, 1)
                for v in vals:
                    total += v
                return total
            if op == "mul":
                prod = Fraction(1, 1)
                for v in vals:
                    prod *= v
                return prod
            if op == "min":
                return min(vals)
            if op == "max":
                return max(vals)
            raise AuditError(COMPILE_ERR_SCHEMA, f"Operator {op!r} requires left/right")
        lhs = _as_frac(eval_expr(node["left"], env), op)
        rhs = _as_frac(eval_expr(node["right"], env), op)
        if op == "add":
            return lhs + rhs
        if op == "sub":
            return lhs - rhs
        if op == "mul":
            return lhs * rhs
        if op == "min":
            return lhs if lhs <= rhs else rhs
        return lhs if lhs >= rhs else rhs
    raise AuditError(COMPILE_ERR_SCHEMA, f"Unknown ExprNode op: {op!r}")


# ---------------------------------------------------------------------------
# Frozen Core ADTs (`X_full`, `LossLedger`, `VerbalRendering`, Reports)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class VarDecl:
    name: str
    role: RoleSlot
    stratum: Stratum
    in_verbal: bool
    verbal_gloss: str = ""


@dataclass(frozen=True, slots=True)
class PremiseDecl:
    id: str
    kind: PremiseKind
    stratum: Stratum
    expr: Mapping[str, Any]
    formal_text: str
    verbal_status: LossStatus
    verbal_text: str = ""
    attenuation_note: str = ""


@dataclass(frozen=True, slots=True)
class LossEntry:
    item_id: str
    item_category: str  # "variable" | "premise" | "turn"
    status: LossStatus
    stratum: Stratum
    formal_text: str
    verbal_text: str
    attenuation_note: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "item_id": self.item_id,
            "item_category": self.item_category,
            "status": self.status.value,
            "stratum": self.stratum.value,
            "formal_text": self.formal_text,
            "verbal_text": self.verbal_text,
            "attenuation_note": self.attenuation_note,
        }


@dataclass(frozen=True, slots=True)
class ResolvedProjection:
    resolved_verbal_keys: tuple[str, ...]
    premise_statuses: Mapping[str, LossStatus]
    profile: str
    verbal_text: str
    loss_ledger: tuple[LossEntry, ...]
    kept_ids: tuple[str, ...]
    attenuated_ids: tuple[str, ...]
    dropped_ids: tuple[str, ...]
    stratum_crossed_ids: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "resolved_verbal_keys": list(self.resolved_verbal_keys),
            "profile": self.profile,
            "verbal_text": self.verbal_text,
            "kept_ids": list(self.kept_ids),
            "attenuated_ids": list(self.attenuated_ids),
            "dropped_ids": list(self.dropped_ids),
            "stratum_crossed_ids": list(self.stratum_crossed_ids),
            "loss_ledger": [e.to_dict() for e in self.loss_ledger],
        }


# ---------------------------------------------------------------------------
# Schema Hygiene & Tamper Guards
# ---------------------------------------------------------------------------

def _require(condition, message):
    if not condition:
        raise AuditError(COMPILE_ERR_SCHEMA, message)


def _names(items, field):
    _require(isinstance(items, list) and all(isinstance(item, str) and item for item in items), field)
    _require(len(items) == len(set(items)), f"Duplicate {field}")
    return items


def _records(case, key, identity):
    items = case.get(key, [])
    _require(isinstance(items, list) and all(isinstance(item, dict) for item in items), key)
    _names([item.get(identity) for item in items], key)
    return items


def _children(node):
    if "args" in node:
        return node["args"]
    return [node[key] for key in ("arg", "left", "right") if key in node]


def validate_expr_node(node, declared_vars):
    _require(isinstance(node, dict) and isinstance(node.get("op"), str), "Expected expression operator")
    op = node["op"]
    if op == "var":
        keys = {"name"}
        _require(isinstance(node.get("name"), str) and node["name"] in declared_vars, "Undeclared variable")
    elif op == "const":
        keys = {"value"}
        parse_exact_scalar(node.get("value"))
    elif op == "rat":
        keys = {"num", "den"}
        parse_exact_scalar({"tag": "Rat", "num": node.get("num"), "den": node.get("den")})
    elif op == "not":
        keys = {"arg"}
    elif op in {"and", "or"} or (op in {"add", "mul", "min", "max"} and "args" in node):
        keys = {"args"}
        _require(isinstance(node.get("args"), list) and node["args"], f"Expected nonempty {op} operands")
    elif op in {"imp", "iff", "eq", "ne", "le", "lt", "ge", "gt", "add", "sub", "mul", "min", "max"}:
        keys = {"left", "right"}
    else:
        raise AuditError(COMPILE_ERR_SCHEMA, f"Unknown operator {op!r}")
    _require(set(node) == keys | {"op"}, f"Wrong fields for {op}")
    for child in _children(node):
        validate_expr_node(child, declared_vars)


def _expr_type(node, types):
    op = node["op"]
    if op == "var":
        return types[node["name"]]
    if op == "const":
        return type(parse_exact_scalar(node["value"]))
    if op == "rat":
        return Fraction
    operands = {_expr_type(child, types) for child in _children(node)} - {None}
    if op in {"eq", "ne"}:
        _require(len(operands) <= 1, f"Incompatible operands for {op}")
        return bool
    boolean = op in {"and", "or", "not", "imp", "iff"}
    _require(operands <= {bool if boolean else Fraction}, f"Wrong operand type for {op}")
    return bool if boolean or op in {"lt", "le", "gt", "ge"} else Fraction


def infer_expr_stratum(node, var_strata):
    if node["op"] == "var":
        return var_strata[node["name"]]
    levels = [infer_expr_stratum(child, var_strata) for child in _children(node)]
    bound = None
    for level in levels:
        if level is None:
            continue
        if bound is None or stratum_le(bound, level):
            bound = level
        elif not stratum_le(level, bound):
            raise AuditError(STRATUM_MISMATCH, "U cannot be joined to another stratum")
    return bound


def _check_level(level, bound):
    if level is not None and not stratum_le(level, bound):
        raise AuditError(COMPILE_ERR_SMUGGLE if level is Stratum.S3 else STRATUM_MISMATCH,
                         f"{level.value} expression exceeds {bound.value}")


def _validate_case(case, profile):
    _require(isinstance(case, Mapping) and isinstance(case.get("id"), str) and case["id"], "Missing case id")
    reject_floats_deep(case)
    _validate_firewall2_and_hygiene(case)
    mode = case.get("mode")
    if mode == "tamper_check":
        mode = case.get("inner_mode", "situational_audit")
    _require(mode in ("situational_audit", "discourse_chain_audit", "situation_confrontation"), "Unknown audit mode")
    _require(profile in ("wen_compact", "zh_prose", "en_prose", "l2_lossless"), "Unknown projection profile")
    templates = case.get("verbal_templates", {})
    _require(isinstance(templates, dict) and all(isinstance(text, str) for text in templates.values()), "Expected verbal templates")
    level = Stratum(case.get("stratum", Stratum.S1_0AX))
    variables = _records(case, "variables", "name")
    strata = {var["name"]: Stratum(var["stratum"]) for var in variables}
    for var in variables:
        RoleSlot(var["role"])
        _require(type(var["in_verbal"]) is bool and type(var.get("coarsened_in_verbal", False)) is bool, "Projection flags must be boolean")
    if "verbal_keys" in case:
        keys = _names(case["verbal_keys"], "verbal_keys")
        _require(set(keys) == {var["name"] for var in variables if var["in_verbal"]}, "Inconsistent verbal keys")
    f2 = case.get("firewall2_check", {})
    crossed = case.get("crossed_context_check", {})
    specialized = [key for key in ("firewall2_check", "crossed_context_check", "unbounded_carrier")
                   if key in case and (key != "unbounded_carrier" or case[key] is True)]
    _require(len(specialized) <= 1 and (not specialized or mode == "situational_audit"), "Conflicting audit modes")
    if mode == "situation_confrontation":
        observations = _observations(case)
        raw = [item["observed_situation"] for item in observations]
    else:
        raw = f2.get("states", case.get("states", []))
    _require(isinstance(raw, list), "Expected state array")
    states = _parse_states(raw, allow_empty=mode == "situation_confrontation" or bool(specialized and not f2))
    _require(all(set(state) == set(strata) for state in states), "State does not match declared variables")
    types = {key: type(states[0][key]) if states else None for key in strata}

    def check(node, bound):
        validate_expr_node(node, strata)
        _check_level(infer_expr_stratum(node, strata), bound)
        _require(_expr_type(node, types) in (bool, None), "Expected predicate")

    for prem in _records(case, "premises", "id"):
        prem_level = Stratum(prem.get("stratum", level))
        if not (mode == "discourse_chain_audit" and level is Stratum.S2_AT_V and
                prem_level is Stratum.S3 and prem["kind"] == "evaluative_s3" and
                prem["verbal_status"] == "STRATUM_CROSSED"):
            _check_level(prem_level, level)
        PremiseKind(prem["kind"])
        LossStatus(prem["verbal_status"])
        check(prem["expr"], prem_level)
    if "conclusion_expr" in case or mode == "situation_confrontation" or (mode == "situational_audit" and not specialized):
        bound = Stratum(case.get("conclusion_stratum", level))
        _check_level(bound, level)
        check(case["conclusion_expr"], bound)
    steps = _records(case, "steps", "id")
    turns = _records(case, "turns", "id")
    _require(mode == "discourse_chain_audit" or not (steps or turns), "Steps outside a chain")
    if mode == "discourse_chain_audit":
        _require(steps and len(turns) == len(steps) - 1, "Expected one turn per adjacent pair")
        adjacent = {(left["id"], right["id"]) for left, right in zip(steps, steps[1:])}
        _require({(turn["from_step"], turn["to_step"]) for turn in turns} == adjacent, "Misdirected or duplicate turn")
    for step in steps:
        bound = Stratum(step.get("stratum", level))
        if level is not Stratum.S2_AT_V or bound is not Stratum.S3:
            _check_level(bound, level)
        for key in ("pre_expr", "post_expr"):
            check(step[key], bound)
    for turn in turns:
        TurnKind(turn["turn_kind"])
        if "dropped_seam_premises" in turn:
            _names(turn["dropped_seam_premises"], "dropped_seam_premises")
        bound = Stratum(turn.get("stratum", level))
        _check_level(bound, level)
        for key in ("gate_expr", "turn_conclusion_expr"):
            if key in turn:
                check(turn[key], bound)
        if "dynamics_keys" in turn:
            _require(set(_names(turn["dynamics_keys"], "dynamics_keys")) <= strata.keys(), "Unknown dynamics key")
    if "firewall2_check" in case:
        _require(level is Stratum.S2_AT_V, "Firewall 2 refutation requires S2@V")
        dyn = _names(f2["dynamics_keys"], "dynamics_keys")
        val = f2["evaluative_key"]
        _require(strata.get(val) is Stratum.S3 and val not in dyn and set(dyn) <= strata.keys(), "Invalid F2 keys")
        for key in dyn:
            _check_level(strata[key], Stratum.S2)
        check(f2["law_expr"], Stratum.S2)
        check(f2["target_expr"], Stratum.S3)
        def references(node):
            return node.get("name") == val or any(references(child) for child in _children(node))
        _require(references(f2["target_expr"]), "Target must reference evaluative key")
    if "crossed_context_check" in case:
        contexts = _names(crossed["contexts"], "contexts")
        options = _names(crossed["options"], "options")
        live = crossed["live"]
        _require(isinstance(live, dict) and set(live) == set(contexts) and all(
            isinstance(row, dict) and set(row) == set(options) and all(type(v) is bool for v in row.values())
            for row in live.values()), "Expected complete Boolean live table")


def _observations(case):
    rows = case.get("world_observations", [])
    _require(isinstance(rows, list), "Expected world_observations array")
    observations = [case, *rows]
    if "observed_twin" in case:
        observations.append(case["observed_twin"])
    for item in observations:
        _require(isinstance(item, Mapping) and isinstance(item.get("observed_situation"), dict), "Missing model image")
        _require(type(item.get("real_holds")) is bool or (item is case and item.get("real_holds") is None), "Invalid observation outcome")
    return observations


def _validate_firewall2_and_hygiene(case: Mapping[str, Any]) -> None:
    """Enforce Firewall 1 (no forged VALID), Firewall 2 (S3 lock), and non-degeneracy."""
    expected = case.get("expected_verdict")
    if expected == "VALID" or case.get("claimed_eternal_valid") is True:
        raise AuditError(
            TAMPER_FORGED_VALID,
            "Firewall 1 forbids certifying eternal VALID from finite situational checks.",
        )

    stratum_raw = case.get("stratum", Stratum.S1_0AX.value)
    try:
        case_stratum = Stratum(stratum_raw)
    except ValueError as exc:
        raise AuditError(COMPILE_ERR_SCHEMA, f"Unknown stratum: {stratum_raw!r}") from exc

    lean_anchors = case.get("lean_anchors", ())
    if case_stratum is Stratum.S3 and lean_anchors:
        raise AuditError(
            TAMPER_S3_ANCHOR,
            "Firewall 2 forbids Stratum-3 normative offers from declaring Lean dynamics anchors.",
        )

    for offer in case.get("offers", ()):
        if offer.get("lean_anchors"):
            raise AuditError(
                TAMPER_S3_ANCHOR,
                f"Stratum-3 offer {offer.get('id')!r} cannot declare lean_anchors.",
            )

    if case_stratum in {Stratum.S1_0AX, Stratum.S1_STD3}:
        for prem in case.get("premises", ()):
            p_stratum = Stratum(prem.get("stratum", case_stratum.value))
            if not stratum_le(p_stratum, case_stratum):
                raise AuditError(
                    COMPILE_ERR_SMUGGLE if p_stratum is Stratum.S3 else STRATUM_MISMATCH,
                    f"Stratum-1 law cannot import higher-stratum premise {prem.get('id')!r} ({p_stratum.value}).",
                )
        concl_stratum = Stratum(case.get("conclusion_stratum", case_stratum.value))
        if concl_stratum is Stratum.S3:
            raise AuditError(
                COMPILE_ERR_SMUGGLE,
                "Firewall 2 (Evaluative Independence): Stratum-1 law cannot claim a Stratum-3 normative conclusion.",
            )


def _parse_states(raw_states: Sequence[Mapping[str, Any]], *, allow_empty: bool = False) -> list[dict[str, bool | Fraction | str]]:
    if not allow_empty and len(raw_states) < 2:
        raise AuditError(
            TAMPER_SINGLETON,
            f"Degenerate finite carrier of size {len(raw_states)}; at least 2 distinct states required.",
        )
    parsed: list[dict[str, bool | Fraction | str]] = []
    for idx, st in enumerate(raw_states):
        if not isinstance(st, Mapping):
            raise AuditError(COMPILE_ERR_SCHEMA, f"State {idx} must be an object")
        parsed.append({k: parse_exact_scalar(v, f"state[{idx}].{k}") for k, v in st.items()})
    if parsed:
        shape = {key: type(value) for key, value in parsed[0].items()}
        for state in parsed:
            _require({key: type(value) for key, value in state.items()} == shape, "Inconsistent state shape or scalar type")
        distinct = {_verbal_key_tuple(state, sorted(shape)) for state in parsed}
        if not allow_empty and len(distinct) < 2:
            raise AuditError(TAMPER_SINGLETON, "Fewer than two distinct canonical states")
    return parsed


# ---------------------------------------------------------------------------
# Dual Emitter: `X_full` -> `(X_verbal, LossLedger)`
# ---------------------------------------------------------------------------

def project_to_verbal(case: Mapping[str, Any], profile: str = "wen_compact") -> ResolvedProjection:
    """Emit pure verbal/`文` surface AND complete exhaustive `LossLedger` from `X_full`."""
    try:
        _validate_case(case, profile)
    except AuditError:
        raise
    except (KeyError, TypeError, AttributeError, ValueError) as exc:
        raise AuditError(COMPILE_ERR_SCHEMA, f"Malformed case: {exc}") from exc
    vars_raw = case.get("variables", ())
    prems_raw = case.get("premises", ())
    ledger: list[LossEntry] = []
    kept_ids: list[str] = []
    attenuated_ids: list[str] = []
    dropped_ids: list[str] = []
    stratum_crossed_ids: list[str] = []

    compact_keys = tuple(case.get("verbal_keys", [var["name"] for var in vars_raw if var["in_verbal"]]))
    full_keys = tuple(var["name"] for var in vars_raw)
    verbal_keys = full_keys if profile == "l2_lossless" else compact_keys
    statuses = {}
    var_names: set[str] = set()
    for v in vars_raw:
        name = str(v["name"])
        var_names.add(name)
        stratum = Stratum(v.get("stratum", Stratum.S1_0AX.value))
        in_verbal = name in verbal_keys
        status = LossStatus.KEPT if in_verbal else LossStatus.DROPPED
        if not in_verbal and v.get("coarsened_in_verbal"):
            status = LossStatus.COARSENED
        entry = LossEntry(
            item_id=f"var:{name}",
            item_category="variable",
            status=status,
            stratum=stratum,
            formal_text=f"{name}:{v.get('role', 'value')}",
            verbal_text=str(v.get("verbal_gloss", name if status is LossStatus.KEPT else "")),
            attenuation_note=str(v.get("attenuation_note", "" if status is LossStatus.KEPT else "projected out of pure verbal surface")),
        )
        ledger.append(entry)
        if status is LossStatus.KEPT:
            kept_ids.append(entry.item_id)
        elif status in {LossStatus.COARSENED, LossStatus.DEFAULT_FIXED}:
            attenuated_ids.append(entry.item_id)
        elif status is LossStatus.STRATUM_CROSSED:
            stratum_crossed_ids.append(entry.item_id)
        else:
            dropped_ids.append(entry.item_id)

    for p in prems_raw:
        pid = str(p["id"])
        stratum = Stratum(p.get("stratum", Stratum.S1_0AX.value))
        raw_status = LossStatus.KEPT if profile == "l2_lossless" else LossStatus(p.get("verbal_status", LossStatus.DROPPED.value))
        statuses[pid] = raw_status
        entry = LossEntry(
            item_id=f"prem:{pid}",
            item_category="premise",
            status=raw_status,
            stratum=stratum,
            formal_text=str(p.get("formal_text", pid)),
            verbal_text=str(p.get("verbal_text", "")),
            attenuation_note=str(p.get("attenuation_note", "")),
        )
        ledger.append(entry)
        if raw_status is LossStatus.KEPT:
            kept_ids.append(entry.item_id)
        elif raw_status in {LossStatus.COARSENED, LossStatus.DEFAULT_FIXED}:
            attenuated_ids.append(entry.item_id)
        elif raw_status is LossStatus.STRATUM_CROSSED:
            stratum_crossed_ids.append(entry.item_id)
        else:
            dropped_ids.append(entry.item_id)

    # Verify explicit lossless-claim fidelity (anti-tamper guard).
    if case.get("claimed_lossless") is True and (dropped_ids or attenuated_ids or stratum_crossed_ids):
        raise AuditError(
            TAMPER_UNFAITHFUL_LEDGER,
            f"Projection claims lossless=True while LossLedger records non-kept items: "
            f"dropped={dropped_ids}, attenuated={attenuated_ids}, crossed={stratum_crossed_ids}",
        )

    # Verify every variable present in verbal_keys is declared in X_full variables.
    for vk in verbal_keys:
        if var_names and vk not in var_names:
            raise AuditError(
                TAMPER_UNFAITHFUL_LEDGER,
                f"verbal_key {vk!r} missing from X_full variable declarations.",
            )

    templates = case.get("verbal_templates", {})
    if profile in templates:
        verbal_text = str(templates[profile])
    elif profile == "l2_lossless":
        prem_parts = [str(p.get("formal_text", p["id"])) for p in prems_raw]
        concl_text = str(case.get("conclusion_formal_text", "C"))
        verbal_text = f"[{'; '.join(prem_parts)}] |- {concl_text}"
    else:
        kept_phrases = [e.verbal_text for e in ledger if e.status is LossStatus.KEPT and e.verbal_text]
        concl_verbal = str(case.get("conclusion_verbal_text", ""))
        verbal_text = "；".join(kept_phrases + ([concl_verbal] if concl_verbal else []))

    return ResolvedProjection(
        resolved_verbal_keys=verbal_keys,
        premise_statuses=statuses,
        profile=profile,
        verbal_text=verbal_text,
        loss_ledger=tuple(ledger),
        kept_ids=tuple(kept_ids),
        attenuated_ids=tuple(attenuated_ids),
        dropped_ids=tuple(dropped_ids),
        stratum_crossed_ids=tuple(stratum_crossed_ids),
    )


# ---------------------------------------------------------------------------
# Zero-Axiom Case-Specific Lean 4 Split Witness Emitter (`Fin N`)
# ---------------------------------------------------------------------------

def _lean_nat_lt_proof(i: int, n: int) -> str:
    """Pure 0-axiom proof term for `i < n` (zero `decide`, zero `propext`)."""
    if i == 0:
        return f"Nat.zero_lt_succ {n - 1}"
    return f"Nat.succ_lt_succ ({_lean_nat_lt_proof(i - 1, n - 1)})"


def _lean_nat_ne_proof(a: int, b: int) -> str:
    """Pure 0-axiom proof term for `a ≠ b` on concrete `Nat`s (zero `decide`, zero `propext`)."""
    steps = min(a, b)
    expr = "h"
    for _ in range(steps):
        expr = f"Nat.succ.inj ({expr})"
    return f"fun h => Nat.noConfusion ({expr})"


def _lean_match_nat(var: str, values: Sequence[int]) -> str:
    arms = [f"  | {i} => {v}" for i, v in enumerate(values[:-1])]
    arms.append(f"  | _ => {values[-1]}")
    return f"match {var}.1 with\n" + "\n".join(arms)


def _lean_match_prop(var: str, values: Sequence[bool]) -> str:
    arms = [f"  | {i} => {'True' if v else 'False'}" for i, v in enumerate(values[:-1])]
    arms.append(f"  | _ => {'True' if values[-1] else 'False'}")
    return f"match {var}.1 with\n" + "\n".join(arms)


def _lean_match_bool_matrix(c_var: str, o_var: str, rows: Sequence[Sequence[bool]]) -> str:
    row_exprs = []
    for ci, row in enumerate(rows):
        inner = [f"    | {oi} => {'True' if val else 'False'}" for oi, val in enumerate(row[:-1])]
        inner.append(f"    | _ => {'True' if row[-1] else 'False'}")
        pat = str(ci) if ci < len(rows) - 1 else "_"
        row_exprs.append(f"  | {pat} =>\n    match {o_var}.1 with\n" + "\n".join(inner))
    return f"match {c_var}.1 with\n" + "\n".join(row_exprs)


def emit_lean_type1_witness(
    case_id: str,
    n_states: int,
    verbal_ids: Sequence[int],
    dropped_ids: Sequence[int],
    holds_table: Sequence[bool],
    idx_holds: int,
    idx_fails: int,
) -> str:
    """Emit a case-specific 0-axiom Lean 4 `Fin N` fiber-split theorem for Type I situationality."""
    safe_id = "c_" + re.sub(r"[^a-z0-9_]", "_", case_id.lower())
    p_holds = _lean_nat_lt_proof(idx_holds, n_states)
    p_fails = _lean_nat_lt_proof(idx_fails, n_states)
    ne_proof = _lean_nat_ne_proof(dropped_ids[idx_holds], dropped_ids[idx_fails])
    return (
        f"import ProjectionAudit.Core\n\n"
        f"def verbal_{safe_id} (x : Fin {n_states}) : Nat :=\n"
        f"{_lean_match_nat('x', verbal_ids)}\n\n"
        f"def dropped_{safe_id} (x : Fin {n_states}) : Nat :=\n"
        f"{_lean_match_nat('x', dropped_ids)}\n\n"
        f"def holds_{safe_id} (x : Fin {n_states}) : Prop :=\n"
        f"{_lean_match_prop('x', holds_table)}\n\n"
        f"theorem witness_{safe_id}_situational :\n"
        f"    ProjectionAudit.Situational verbal_{safe_id} holds_{safe_id} ∧\n"
        f"    ¬ ProjectionAudit.VerbalInvariant verbal_{safe_id} holds_{safe_id} ∧\n"
        f"    dropped_{safe_id} ⟨{idx_holds}, {p_holds}⟩ ≠ dropped_{safe_id} ⟨{idx_fails}, {p_fails}⟩ :=\n"
        f"  have hSit : ProjectionAudit.Situational verbal_{safe_id} holds_{safe_id} :=\n"
        f"    ⟨⟨{idx_holds}, {p_holds}⟩, ⟨{idx_fails}, {p_fails}⟩, rfl, trivial, fun h => h⟩\n"
        f"  ⟨hSit, ProjectionAudit.situational_not_verbalInvariant hSit, {ne_proof}⟩\n"
    )


def emit_lean_type2_witness(
    case_id: str,
    n_ctx: int,
    n_opt: int,
    live_rows: Sequence[Sequence[bool]],
    ci: int,
    di: int,
    ai: int,
    bi: int,
) -> str:
    """Emit a case-specific 0-axiom Lean 4 `Fin C × Fin S` crossed-context witness for Type II."""
    safe_id = "c_" + re.sub(r"[^a-z0-9_]", "_", case_id.lower())
    pc = _lean_nat_lt_proof(ci, n_ctx)
    pd = _lean_nat_lt_proof(di, n_ctx)
    pa_lt = _lean_nat_lt_proof(ai, n_opt)
    pb_lt = _lean_nat_lt_proof(bi, n_opt)
    return (
        f"import ProjectionAudit.TwoProjections\n\n"
        f"def live_{safe_id} (c : Fin {n_ctx}) (s : Fin {n_opt}) : Prop :=\n"
        f"{_lean_match_bool_matrix('c', 's', live_rows)}\n\n"
        f"theorem witness_{safe_id}_crossed (le : Fin {n_opt} → Fin {n_opt} → Prop)\n"
        f"    (hTotal : ∀ x y, le x y ∨ le y x) :\n"
        f"    ¬ Becoming.Kernel.Enriched.SafeOrder live_{safe_id} le :=\n"
        f"  ProjectionAudit.crossed_contexts_force_scalar_verbal_situational\n"
        f"    live_{safe_id} le hTotal\n"
        f"    (c := ⟨{ci}, {pc}⟩) (d := ⟨{di}, {pd}⟩)\n"
        f"    (a := ⟨{ai}, {pa_lt}⟩) (b := ⟨{bi}, {pb_lt}⟩)\n"
        f"    trivial (fun h => h) trivial (fun h => h)\n"
    )


def emit_lean_type3_witness(
    case_id: str,
    n_dyn: int,
    n_val: int,
    law_by_dyn: Sequence[bool],
    target_rows: Sequence[Sequence[bool]],
    di: int,
    vi_pos: int,
    vi_neg: int,
) -> str:
    """Emit a case-specific 0-axiom Lean 4 `Fin D × Fin V` Firewall-2 witness for Type III."""
    safe_id = "c_" + re.sub(r"[^a-z0-9_]", "_", case_id.lower())
    pd = _lean_nat_lt_proof(di, n_dyn)
    pv_pos = _lean_nat_lt_proof(vi_pos, n_val)
    pv_neg = _lean_nat_lt_proof(vi_neg, n_val)
    return (
        f"import ProjectionAudit.TwoProjections\n\n"
        f"def law_{safe_id} (d : Fin {n_dyn}) (_ : Fin {n_val}) : Prop :=\n"
        f"{_lean_match_prop('d', law_by_dyn)}\n\n"
        f"def target_{safe_id} (d : Fin {n_dyn}) (v : Fin {n_val}) : Prop :=\n"
        f"{_lean_match_bool_matrix('d', 'v', target_rows)}\n\n"
        f"theorem witness_{safe_id}_f2 :\n"
        f"    ¬ (∀ d v, law_{safe_id} d v → target_{safe_id} d v) :=\n"
        f"  (ProjectionAudit.evaluative_turn_smuggling_refuted\n"
        f"    (law := law_{safe_id}) (Target := target_{safe_id})\n"
        f"    (fun _ _ _ h => h)\n"
        f"    (d := ⟨{di}, {pd}⟩) (v := ⟨{vi_pos}, {pv_pos}⟩) (v₀ := ⟨{vi_neg}, {pv_neg}⟩)\n"
        f"    trivial (fun h => h)).2\n"
    )


# ---------------------------------------------------------------------------
# Mode 1: Automated Situationality & Premise Ablation Audit
# ---------------------------------------------------------------------------

def _verbal_key_tuple(state: Mapping[str, bool | Fraction | str], verbal_keys: Sequence[str]) -> tuple[Any, ...]:
    return tuple(canonical_key(state[k]) for k in verbal_keys)


def audit_situationality(case: Mapping[str, Any]) -> dict[str, Any]:
    """Run paired verbal projection + finite-model fiber-split & premise ablation audit."""
    profile = str(case.get("profile", "wen_compact"))
    proj = project_to_verbal(case, profile=profile)

    if case.get("unbounded_carrier") is True:
        return {
            "id": case["id"],
            "mode": "situational_audit",
            "verdict": VERDICT_UNBOUNDED_DELEGATE,
            "exit_code": verdict_exit_code(VERDICT_UNBOUNDED_DELEGATE),
            "situational_class": SituationalClass.ABLATION_UNDECIDED.value,
            "projection": proj.to_dict(),
            "firewall1_note": "Unbounded domain delegated to Lean 4 (`ProjectionAudit`); never certified VALID.",
        }

    # Type II crossed-context check when explicit contexts/options/live_table are provided.
    if "crossed_context_check" in case:
        cc = case["crossed_context_check"]
        contexts = list(cc["contexts"])
        options = list(cc["options"])
        live_table = cc["live"]  # dict[ctx][opt] -> bool
        if len(contexts) < 2 or len(options) < 2:
            raise AuditError(TAMPER_SINGLETON, "Crossed-context check requires >= 2 contexts and >= 2 options.")
        for ci, c in enumerate(contexts):
            for di, d in enumerate(contexts):
                if c == d:
                    continue
                for ai, a in enumerate(options):
                    for bi, b in enumerate(options):
                        if a == b:
                            continue
                        if (
                            live_table[c][a] is True
                            and live_table[c][b] is False
                            and live_table[d][b] is True
                            and live_table[d][a] is False
                        ):
                            live_rows = [[bool(live_table[cx][ox]) for ox in options] for cx in contexts]
                            snippet = emit_lean_type2_witness(
                                case["id"], len(contexts), len(options), live_rows, ci, di, ai, bi
                            )
                            return {
                                "id": case["id"],
                                "mode": "situational_audit",
                                "verdict": VERDICT_REFUTED,
                                "exit_code": verdict_exit_code(VERDICT_REFUTED),
                                "situational_class": SituationalClass.SITUATIONAL_TYPE_2_CROSSED_CONTEXT.value,
                                "ablation_status": ABLATION_ESSENTIAL,
                                "projection": proj.to_dict(),
                                "crossed_witness": {"c": c, "d": d, "a": a, "b": b},
                                "lean_witness_snippet": snippet,
                                "firewall1_note": "Refutes every context-free total verbal ranking (K4 total_refutes_crossed_relations).",
                            }
        return {
            "id": case["id"],
            "mode": "situational_audit",
            "verdict": VERDICT_UNDECIDED_BOUNDED,
            "exit_code": verdict_exit_code(VERDICT_UNDECIDED_BOUNDED),
            "situational_class": SituationalClass.BENIGN_COMPRESSION.value,
            "ablation_status": ABLATION_REDUNDANT,
            "projection": proj.to_dict(),
            "firewall1_note": "Contexts are nested on the tested finite set (`total_safe_iff_nested`); never eternal VALID.",
        }

    # Type III Firewall-2 ParamIndep check when evaluative_param is provided.
    if "firewall2_check" in case:
        f2 = case["firewall2_check"]
        states = _parse_states(f2["states"])
        dyn_keys = list(f2["dynamics_keys"])
        val_key = str(f2["evaluative_key"])
        law_expr = f2["law_expr"]
        target_expr = f2["target_expr"]
        laws = {}
        cells = {}
        groups = {}
        for state in states:
            dynamics = _verbal_key_tuple(state, dyn_keys)
            orientation = canonical_key(state[val_key])
            cell = dynamics, orientation
            law = _as_bool(eval_expr(law_expr, state), "law")
            target = _as_bool(eval_expr(target_expr, state), "target")
            _require(laws.setdefault(dynamics, law) == law, "Law varies on fixed dynamics")
            _require(cells.setdefault(cell, target) == target, "Contradictory targets on the same (d,v)")
            groups.setdefault(dynamics, {})[orientation] = state
        for dynamics, observed in groups.items():
            if not laws[dynamics]:
                continue
            orientations = list(observed)
            for vi_neg, orientation in enumerate(orientations):
                if cells[dynamics, orientation]:
                    continue
                holding = observed[orientations[0]]
                negative = observed[orientation]
                row = [cells[dynamics, val] for val in orientations]
                return {
                    "id": case["id"], "mode": "situational_audit", "verdict": VERDICT_REFUTED,
                    "exit_code": verdict_exit_code(VERDICT_REFUTED),
                    "situational_class": SituationalClass.SITUATIONAL_TYPE_3_EVALUATIVE_F2.value,
                    "projection": proj.to_dict(),
                    "firewall2_witness": {
                        "same_dynamics": {key: encode_exact_scalar(holding[key]) for key in dyn_keys},
                        "holding_orientation": encode_exact_scalar(holding[val_key]),
                        "rival_orientation": encode_exact_scalar(negative[val_key]),
                        "di": 0, "vi_any": 0, "vi_neg": vi_neg,
                    },
                    "lean_witness_snippet": emit_lean_type3_witness(
                        case["id"], 1, len(row), [laws[dynamics]], [row], 0, 0, vi_neg),
                }
        return {
            "id": case["id"],
            "mode": "situational_audit",
            "verdict": VERDICT_UNDECIDED_BOUNDED,
            "exit_code": verdict_exit_code(VERDICT_UNDECIDED_BOUNDED),
            "situational_class": SituationalClass.BENIGN_COMPRESSION.value,
            "projection": proj.to_dict(),
        }

    # Type I finite-model fiber split & per-premise ablation.
    states = _parse_states(case.get("states", ()))
    verbal_keys = proj.resolved_verbal_keys
    prems = list(case.get("premises", ()))
    concl_expr = case["conclusion_expr"]

    kept_prems = [p for p in prems if proj.premise_statuses[p["id"]] is LossStatus.KEPT]
    non_kept_prems = [p for p in prems if proj.premise_statuses[p["id"]] is not LossStatus.KEPT]

    def holds_kept(st: Mapping[str, bool | Fraction | str]) -> bool:
        return all(_as_bool(eval_expr(p["expr"], st), p["id"]) for p in kept_prems)

    def holds_concl(st: Mapping[str, bool | Fraction | str]) -> bool:
        return _as_bool(eval_expr(concl_expr, st), "conclusion")

    # Group states (with original Fin indices) by verbal surface key.
    fibers: dict[tuple[Any, ...], list[tuple[int, dict[str, bool | Fraction | str]]]] = {}
    for idx, st in enumerate(states):
        fibers.setdefault(_verbal_key_tuple(st, verbal_keys), []).append((idx, st))

    # Check if any fiber splits on conclusion (restricted to states satisfying kept verbal premises).
    split_witness: dict[str, Any] | None = None
    split_indices: tuple[int, int] | None = None
    for vkey, group in fibers.items():
        kept_group = [(idx, st) for idx, st in group if holds_kept(st)]
        pos = [(idx, st) for idx, st in kept_group if holds_concl(st)]
        neg = [(idx, st) for idx, st in kept_group if not holds_concl(st)]
        if pos and neg:
            (idx1, s1), (idx2, s2) = pos[0], neg[0]
            diff_vars = sorted(k for k in s1.keys() if k in s2 and s1[k] != s2[k])
            split_indices = (idx1, idx2)
            split_witness = {
                "shared_verbal": {k: encode_exact_scalar(s1[k]) for k in verbal_keys},
                "state_holds": {k: encode_exact_scalar(v) for k, v in s1.items()},
                "state_fails": {k: encode_exact_scalar(v) for k, v in s2.items()},
                "state_holds_index": idx1,
                "state_fails_index": idx2,
                "localized_dropped_vars": diff_vars,
            }
            break

    # Run per-premise ablation on every non-kept premise.
    ablation_report: list[dict[str, Any]] = []
    essential_premises: list[str] = []
    for p in non_kept_prems:
        pid = str(p["id"])
        found_pair: dict[str, Any] | None = None
        for _, group in fibers.items():
            kept_group = [st for _, st in group if all(
                _as_bool(eval_expr(other["expr"], st), other["id"])
                for other in prems if other["id"] != pid)]
            p_yes_c_yes = [
                st for st in kept_group
                if _as_bool(eval_expr(p["expr"], st), pid) and holds_concl(st)
            ]
            p_no_c_no = [
                st for st in kept_group
                if (not _as_bool(eval_expr(p["expr"], st), pid)) and (not holds_concl(st))
            ]
            if p_yes_c_yes and p_no_c_no:
                s1, s2 = p_yes_c_yes[0], p_no_c_no[0]
                found_pair = {
                    "state_holds": {k: encode_exact_scalar(v) for k, v in s1.items()},
                    "state_fails": {k: encode_exact_scalar(v) for k, v in s2.items()},
                    "differing_vars": sorted(k for k in s1.keys() if k in s2 and s1[k] != s2[k]),
                }
                break
        if found_pair is not None:
            essential_premises.append(pid)
            ablation_report.append({
                "premise_id": pid,
                "ablation_status": ABLATION_ESSENTIAL,
                "situational_class": SituationalClass.SITUATIONAL_TYPE_1_PREMISE.value,
                "witness": found_pair,
            })
        else:
            ablation_report.append({
                "premise_id": pid,
                "ablation_status": ABLATION_REDUNDANT,
                "situational_class": SituationalClass.BENIGN_COMPRESSION.value,
                "witness": None,
            })

    if split_witness is not None and split_indices is not None:
        vkey_to_id: dict[tuple[Any, ...], int] = {}
        dkey_to_id: dict[tuple[Any, ...], int] = {}
        dropped_keys = sorted(k for k in states[0].keys() if k not in set(verbal_keys))
        verbal_ids: list[int] = []
        dropped_ids: list[int] = []
        holds_table: list[bool] = []
        for st in states:
            vk = _verbal_key_tuple(st, verbal_keys)
            if vk not in vkey_to_id:
                vkey_to_id[vk] = len(vkey_to_id)
            dk = _verbal_key_tuple(st, dropped_keys)
            if dk not in dkey_to_id:
                dkey_to_id[dk] = len(dkey_to_id)
            verbal_ids.append(vkey_to_id[vk])
            dropped_ids.append(dkey_to_id[dk])
            holds_table.append(holds_concl(st))
        snippet = emit_lean_type1_witness(
            case["id"],
            len(states),
            verbal_ids,
            dropped_ids,
            holds_table,
            split_indices[0],
            split_indices[1],
        )
        return {
            "id": case["id"],
            "mode": "situational_audit",
            "verdict": VERDICT_REFUTED,
            "exit_code": verdict_exit_code(VERDICT_REFUTED),
            "situational_class": SituationalClass.SITUATIONAL_TYPE_1_PREMISE.value,
            "ablation_status": ABLATION_ESSENTIAL if essential_premises else ABLATION_UNDECIDED,
            "essential_dropped_premises": essential_premises,
            "projection": proj.to_dict(),
            "fiber_split_witness": split_witness,
            "ablation_report": ablation_report,
            "lean_witness_snippet": snippet,
            "firewall1_note": "Verbal invariance refuted by witnessed fiber split; widening by localized dropped vars heals split.",
        }

    return {
        "id": case["id"],
        "mode": "situational_audit",
        "verdict": VERDICT_UNDECIDED_BOUNDED,
        "exit_code": verdict_exit_code(VERDICT_UNDECIDED_BOUNDED),
        "situational_class": SituationalClass.BENIGN_COMPRESSION.value,
        "ablation_status": ABLATION_REDUNDANT,
        "essential_dropped_premises": [],
        "projection": proj.to_dict(),
        "fiber_split_witness": None,
        "ablation_report": ablation_report,
        "firewall1_note": "No fiber split found over bounded finite model (`REDUNDANT_WITHIN_BOUND`; Firewall 1 forbids eternal VALID).",
    }


# ---------------------------------------------------------------------------
# Mode 2: Multi-Step Discourse Chain & Turn (`转折`) Seam Audit
# ---------------------------------------------------------------------------

def audit_discourse_chain(case: Mapping[str, Any]) -> dict[str, Any]:
    """Audit every reasoning step, verbal seam, and `转折` turn against `X_full`."""
    profile = str(case.get("profile", "wen_compact"))
    proj = project_to_verbal(case, profile=profile)
    states = _parse_states(case.get("states", ()))
    verbal_keys = proj.resolved_verbal_keys
    steps = list(case.get("steps", ()))
    turns = list(case.get("turns", ()))
    if not steps:
        raise AuditError(COMPILE_ERR_SCHEMA, "discourse_chain_audit requires at least 1 step.")

    step_by_id = {str(s["id"]): s for s in steps}
    step_audits: list[dict[str, Any]] = []
    for st_spec in steps:
        sid = str(st_spec["id"])
        pre_expr = st_spec["pre_expr"]
        post_expr = st_spec["post_expr"]
        step_counter = None
        for st in states:
            if _as_bool(eval_expr(pre_expr, st), f"{sid}.pre") and not _as_bool(eval_expr(post_expr, st), f"{sid}.post"):
                step_counter = {k: encode_exact_scalar(v) for k, v in st.items()}
                break
        step_audits.append({
            "step_id": sid,
            "verbal_text": str(st_spec.get("verbal_text", "")),
            "stratum": str(st_spec.get("stratum", Stratum.S1_0AX.value)),
            "sound_on_model": step_counter is None,
            "counterexample": step_counter,
        })

    turn_audits: list[dict[str, Any]] = []
    any_refuted = any(not sa["sound_on_model"] for sa in step_audits)

    for t in turns:
        tid = str(t["id"])
        tkind = TurnKind(t["turn_kind"])
        src_id = str(t["from_step"])
        dst_id = str(t["to_step"])
        s1 = step_by_id[src_id]
        s2 = step_by_id[dst_id]

        # Firewall-2 check on `therefore_ought` or S1/S2 -> S3 turn.
        s1_stratum = Stratum(s1.get("stratum", Stratum.S1_0AX.value))
        s2_stratum = Stratum(s2.get("stratum", Stratum.S1_0AX.value))
        if tkind is TurnKind.THEREFORE_OUGHT or (
            s1_stratum in {Stratum.S1_0AX, Stratum.S1_STD3, Stratum.S2} and s2_stratum is Stratum.S3
        ):
            val_key = str(t.get("evaluative_key", "orientation"))
            dyn_keys = list(t.get("dynamics_keys", verbal_keys))
            by_dyn: dict[tuple[Any, ...], list[dict[str, bool | Fraction | str]]] = {}
            for st in states:
                by_dyn.setdefault(_verbal_key_tuple(st, dyn_keys), []).append(st)
            f2_witness = None
            for _, group in by_dyn.items():
                p1 = [st for st in group if _as_bool(eval_expr(s1["post_expr"], st), f"{src_id}.post")]
                pos = [st for st in p1 if _as_bool(eval_expr(s2["post_expr"], st), f"{dst_id}.post")]
                neg = [st for st in p1 if not _as_bool(eval_expr(s2["post_expr"], st), f"{dst_id}.post")]
                if pos and neg:
                    f2_witness = {
                        "state_agrees": {k: encode_exact_scalar(v) for k, v in pos[0].items()},
                        "state_rival": {k: encode_exact_scalar(v) for k, v in neg[0].items()},
                        "evaluative_key": val_key,
                    }
                    break
            any_refuted = True
            turn_audits.append({
                "turn_id": tid,
                "turn_kind": tkind.value,
                "from_step": src_id,
                "to_step": dst_id,
                "verbal_connective": str(t.get("verbal_connective", "故当")),
                "audit_class": TurnAuditClass.FIREWALL2_SMUGGLING_TURN.value,
                "witness": f2_witness,
                "dropped_seam_premises": list(t.get("dropped_seam_premises", ())),
            })
            continue

        # Regime turn (`however` / `unless`) check: genuine StructuralTurn vs UnscopedContradiction.
        if tkind in {TurnKind.HOWEVER, TurnKind.UNLESS}:
            gate_expr = t.get("gate_expr")
            concl_expr = t.get("turn_conclusion_expr", s1["post_expr"])
            fibers = {}
            for state in states:
                fibers.setdefault(_verbal_key_tuple(state, verbal_keys), []).append(state)
            witness = None
            def endpoint(state, own, opposite, positive):
                return (eval_expr(own["pre_expr"], state) and eval_expr(own["post_expr"], state)
                        and not eval_expr(opposite["post_expr"], state)
                        and eval_expr(concl_expr, state) is positive
                        and (gate_expr is None or eval_expr(gate_expr, state) is positive))
            for group in fibers.values():
                before = next((state for state in group if endpoint(state, s1, s2, True)), None)
                after = next((state for state in group if endpoint(state, s2, s1, False)), None)
                if before is not None and after is not None:
                    witness = {key: {name: encode_exact_scalar(val) for name, val in state.items()}
                               for key, state in (("regime_before_turn", before), ("regime_after_turn", after))}
                    break
            classification = TurnAuditClass.TURN_EVIDENCE_UNDECIDED
            if witness is not None:
                classification = (TurnAuditClass.UNSCOPED_CONTRADICTION if gate_expr is None
                                  else TurnAuditClass.GENUINE_REGIME_TURN)
            any_refuted |= classification is TurnAuditClass.UNSCOPED_CONTRADICTION
            turn_audits.append({"turn_id": tid, "turn_kind": tkind.value, "from_step": src_id,
                                "to_step": dst_id, "audit_class": classification.value, "witness": witness,
                                "verbal_connective": t.get("verbal_connective", "然而"),
                                "dropped_seam_premises": list(t.get("dropped_seam_premises", ()))})
            continue

        # Standard compositional seam (`therefore`): check SeamAligned vs SeamLeak.
        leak_witness = None
        deficit_witness = None
        end_failure = False
        for st in states:
            pre1 = _as_bool(eval_expr(s1["pre_expr"], st), f"{src_id}.pre")
            post1 = _as_bool(eval_expr(s1["post_expr"], st), f"{src_id}.post")
            pre2 = _as_bool(eval_expr(s2["pre_expr"], st), f"{dst_id}.pre")
            post2 = _as_bool(eval_expr(s2["post_expr"], st), f"{dst_id}.post")
            end_failure |= pre1 and not post2
            if post1 and not pre2 and deficit_witness is None:
                deficit_witness = {k: encode_exact_scalar(v) for k, v in st.items()}
            if pre1 and post1 and (not pre2) and (not post2):
                leak_witness = {k: encode_exact_scalar(v) for k, v in st.items()}
                break

        if leak_witness is not None or deficit_witness is not None:
            any_refuted = True
            turn_audits.append({
                "turn_id": tid,
                "turn_kind": tkind.value,
                "from_step": src_id,
                "to_step": dst_id,
                "verbal_connective": str(t.get("verbal_connective", "故")),
                "surface_match": bool(t.get("surface_match", True)),
                "audit_class": (TurnAuditClass.SEAM_LEAK if leak_witness is not None else
                                TurnAuditClass.TURN_EVIDENCE_UNDECIDED if end_failure else
                                TurnAuditClass.SEAM_DEFICIT_ONLY).value,
                "seam_leak_witness": leak_witness,
                "seam_deficit_witness": deficit_witness,
                "dropped_seam_premises": list(t.get("dropped_seam_premises", ())),
            })
        else:
            turn_audits.append({
                "turn_id": tid,
                "turn_kind": tkind.value,
                "from_step": src_id,
                "to_step": dst_id,
                "verbal_connective": str(t.get("verbal_connective", "故")),
                "surface_match": bool(t.get("surface_match", True)),
                "audit_class": TurnAuditClass.SOUND_SEAM.value,
                "seam_leak_witness": None,
                "seam_deficit_witness": None,
                "dropped_seam_premises": list(t.get("dropped_seam_premises", ())),
            })

    undecided = any(turn["audit_class"] == TurnAuditClass.TURN_EVIDENCE_UNDECIDED.value for turn in turn_audits)
    verdict = VERDICT_REFUTED if any_refuted else VERDICT_UNDECIDED_BOUNDED if undecided else VERDICT_WITNESS_FOUND
    return {
        "id": case["id"],
        "mode": "discourse_chain_audit",
        "verdict": verdict,
        "exit_code": verdict_exit_code(verdict),
        "projection": proj.to_dict(),
        "step_audits": step_audits,
        "turn_audits": turn_audits,
        "firewall1_note": "Chain & turn audit evaluates exact finite seams/thresholds; passing bounded checks never certifies eternal VALID.",
    }


# ---------------------------------------------------------------------------
# Mode 3: Real-Situation Confrontation & Two-Projection Attribution
# ---------------------------------------------------------------------------

def confront_situation(case: Mapping[str, Any]) -> dict[str, Any]:
    """Lift `X_verbal` through `LossLedger` against real situation `Σ` (`Ker(π_lang)` vs `Ker(π_model)`)."""
    profile = str(case.get("profile", "wen_compact"))
    proj = project_to_verbal(case, profile=profile)
    obs_raw = case["observed_situation"]
    obs_state = {k: parse_exact_scalar(v, f"observed_situation.{k}") for k, v in obs_raw.items()}
    real_holds = case.get("real_holds")
    if real_holds is not None and not isinstance(real_holds, bool):
        raise AuditError(COMPILE_ERR_SCHEMA, "real_holds must be bool or null")

    prems = list(case.get("premises", ()))
    concl_expr = case["conclusion_expr"]

    failed_kept: list[dict[str, Any]] = []
    failed_hidden: list[dict[str, Any]] = []
    passed_prems: list[str] = []

    for p in prems:
        pid = str(p["id"])
        status = proj.premise_statuses[pid]
        ok = _as_bool(eval_expr(p["expr"], obs_state), pid)
        if ok:
            passed_prems.append(pid)
        else:
            item = {
                "premise_id": pid,
                "loss_status": status.value,
                "formal_text": str(p.get("formal_text", pid)),
                "attenuation_note": str(p.get("attenuation_note", "")),
            }
            if status is LossStatus.KEPT:
                failed_kept.append(item)
            else:
                failed_hidden.append(item)

    model_holds = _as_bool(eval_expr(concl_expr, obs_state), "conclusion")
    all_prems_hold = (not failed_kept) and (not failed_hidden)

    outcomes = {}
    for world in _observations(case):
        if world.get("real_holds") is not None:
            image = {key: parse_exact_scalar(raw) for key, raw in world["observed_situation"].items()}
            outcomes.setdefault(_verbal_key_tuple(image, sorted(image)), set()).add(world["real_holds"])
    split = any(len(values) == 2 for values in outcomes.values())
    if failed_kept:
        attribution, verdict = AttributionClass.VISIBLE_PREMISE_MISMATCH, VERDICT_REFUTED
        action = "A visible premise fails; the verbal claim does not apply."
    elif failed_hidden:
        attribution, verdict = AttributionClass.KER_PI_LANG, VERDICT_REFUTED
        action = "Re-expose the failed hidden premises."
    elif all_prems_hold and model_holds and real_holds is False:
        attribution, verdict = AttributionClass.KER_PI_MODEL_F1_DEFEAT, VERDICT_REFUTED
        action = "The observed outcome refutes this model prediction."
    elif all_prems_hold and not model_holds and real_holds is False:
        attribution, verdict = AttributionClass.MODEL_PREDICTED_FAILURE, VERDICT_WITNESS_FOUND
        action = "The model predicted the observed failure."
    else:
        attribution, verdict = AttributionClass.CONSISTENT_NOT_ETERNAL, VERDICT_UNDECIDED_BOUNDED
        action = "No observed counterexample to the forward prediction."
    if split:
        action += " Equal model images have opposite outcomes; no verbal refinement inside this model can distinguish them."

    return {
        "id": case["id"],
        "mode": "situation_confrontation",
        "verdict": verdict,
        "exit_code": verdict_exit_code(verdict),
        "attribution": attribution.value,
        "projection": proj.to_dict(),
        "observed_situation": {k: encode_exact_scalar(v) for k, v in obs_state.items()},
        "model_fiber_split_witnessed": split,
        "model_holds": model_holds,
        "real_holds": real_holds,
        "all_formal_premises_hold": all_prems_hold,
        "passed_premises": passed_prems,
        "failed_kept_premises": failed_kept,
        "failed_hidden_premises": failed_hidden,
        "recommended_action": action,
    }


# ---------------------------------------------------------------------------
# Unified Case Entrypoint (Deterministic Stage -1 Differential Oracle API)
# ---------------------------------------------------------------------------

def audit_case(case: Mapping[str, Any]) -> dict[str, Any]:
    """Run any PRC3 audit case (`situational_audit`, `discourse_chain_audit`, `situation_confrontation`, `tamper_check`)."""
    cid = str(case.get("id", "unknown")) if isinstance(case, Mapping) else "unknown"
    try:
        _require(isinstance(case, Mapping), "Case must be an object")
        mode = str(case.get("mode", "situational_audit"))
        if mode == "situational_audit":
            return audit_situationality(case)
        if mode == "discourse_chain_audit":
            return audit_discourse_chain(case)
        if mode == "situation_confrontation":
            return confront_situation(case)
        if mode == "tamper_check":
            # Execute the underlying audit; a well-formed tamper case MUST raise AuditError.
            inner_mode = str(case.get("inner_mode", "situational_audit"))
            if inner_mode == "discourse_chain_audit":
                res = audit_discourse_chain(case)
            elif inner_mode == "situation_confrontation":
                res = confront_situation(case)
            else:
                res = audit_situationality(case)
            return res
        raise AuditError(COMPILE_ERR_SCHEMA, f"Unknown PRC3 mode: {mode!r}")
    except AuditError as err:
        return {
            "id": cid,
            "mode": str(case.get("mode", "unknown")) if isinstance(case, Mapping) else "unknown",
            "verdict": err.verdict,
            "exit_code": verdict_exit_code(err.verdict),
            "error_detail": err.detail,
        }


def run_golden_corpus(corpus: Mapping[str, Any]) -> dict[str, Any]:
    """Verify a full `prc3-projection-audit-v1` golden corpus and return differential summary."""
    _require(isinstance(corpus, Mapping) and type(corpus.get("version")) is int, "Malformed corpus")
    if corpus.get("schema_id") != SCHEMA_ID or corpus.get("version") != SCHEMA_VERSION:
        raise AuditError(
            COMPILE_ERR_SCHEMA,
            f"Expected schema_id={SCHEMA_ID!r} version={SCHEMA_VERSION}, got "
            f"{corpus.get('schema_id')!r} / {corpus.get('version')!r}",
        )
    results: list[dict[str, Any]] = []
    mismatches: list[dict[str, Any]] = []
    cases = _records(corpus, "cases", "id")
    _require(cases, "Expected nonempty cases")
    for case in cases:
        _require(case.get("mode") in ("situational_audit", "discourse_chain_audit", "situation_confrontation", "tamper_check")
                 and case.get("wasm_pure") is True and case.get("host_lean_only") is False
                 and isinstance(case.get("expected_verdict"), str) and case["expected_verdict"]
                 and type(case.get("expected_exit_code")) is int and case["expected_exit_code"] in range(5),
                 "Malformed golden case envelope")
        if "expected_turn_classes" in case:
            _require(isinstance(case["expected_turn_classes"], list) and all(isinstance(label, str)
                     for label in case["expected_turn_classes"]), "Malformed expected turn classes")
        for key in ("expected_attribution", "expected_situational_class"):
            _require(key not in case or isinstance(case[key], str), "Malformed expected class")
        _require("expected_model_fiber_split_witnessed" not in case or type(case["expected_model_fiber_split_witnessed"]) is bool, "Malformed expected split flag")
        out = audit_case(case)
        exp_verdict = case["expected_verdict"]
        exp_exit = int(case["expected_exit_code"])
        ok = (out["verdict"] == exp_verdict) and (out["exit_code"] == exp_exit)
        if "expected_situational_class" in case:
            ok = ok and (out.get("situational_class") == case["expected_situational_class"])
        if "expected_model_fiber_split_witnessed" in case:
            ok = ok and out.get("model_fiber_split_witnessed") is case["expected_model_fiber_split_witnessed"]
        if "expected_attribution" in case:
            ok = ok and (out.get("attribution") == case["expected_attribution"])
        if "expected_turn_classes" in case:
            got_turns = [t["audit_class"] for t in out.get("turn_audits", ())]
            ok = ok and (got_turns == list(case["expected_turn_classes"]))
        if not ok:
            mismatches.append({
                "id": case["id"],
                "expected_verdict": exp_verdict,
                "got_verdict": out["verdict"],
                "expected_exit_code": exp_exit,
                "got_exit_code": out["exit_code"],
                "output": out,
            })
        results.append(out)
    return {
        "schema_id": SCHEMA_ID,
        "version": SCHEMA_VERSION,
        "total": len(results),
        "passed": len(results) - len(mismatches),
        "failed": len(mismatches),
        "mismatches": mismatches,
        "results": results,
    }
