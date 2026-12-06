"""Offline finite search, independent model replay, and bounded premise ablation.

A query names a schema and supplies its finite tables, directly or in "model".
Systems contribute carrier, relations and predicates. Laws contribute premises
and conclusion. In modal synthesis an omitted R or P is a search variable.
"""

from __future__ import annotations

import re
import shutil
import subprocess
from collections import deque
from collections.abc import Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
from typing import Any, Protocol

from . import lean_witness
from . import prc_ir as ir
from .prc_ir import PrcBundle, RunMonitorDecl
from .structural_cases import verify_lean_anchors_detailed
from .trajectory_audit import ANTI_GREEN_LIGHT_CERTIFICATION


@dataclass(frozen=True)
class SmtResult:
    status: str
    model: dict[str, Any] | None
    reason: str | None
    raw_output: str = ""


class SolverBackend(Protocol):
    name: str
    reason_unavailable: str | None

    def check_sat(self, smt2_script: str, timeout_ms: int = 5000) -> SmtResult: ...


class SmtLib2SubprocessBackend:
    """Run a local solver and read its get-value response for finite cells."""

    def __init__(self, preferred: str | None = None) -> None:
        self.name = "none"
        self.path = None
        names = ("z3", "cvc5", "yices-smt2")
        if preferred == "yices":
            preferred = "yices-smt2"
        if preferred and preferred not in names:
            raise ValueError("unknown local solver")
        for name in (preferred,) if preferred else names:
            path = shutil.which(name)
            if path:
                self.path, self.name = path, name
                break
        self.reason_unavailable = None if self.path else "smt_backend_absent"

    def check_sat(self, smt2_script: str, timeout_ms: int = 5000) -> SmtResult:
        if not self.path:
            return SmtResult("unavailable", None, self.reason_unavailable)
        flags = {"z3": ["-in", "-smt2"], "cvc5": ["--lang=smt2"], "yices-smt2": []}
        try:
            proc = subprocess.run(
                [self.path, *flags[self.name]], input=smt2_script, text=True,
                capture_output=True, timeout=max(1, timeout_ms) / 1000, check=False,
            )
        except subprocess.TimeoutExpired:
            return SmtResult("timeout", None, "smt_timeout")
        except OSError as exc:
            return SmtResult("unavailable", None, str(exc))
        out = proc.stdout.strip()
        lines = out.splitlines()
        status = lines[0].strip() if lines else ""
        if status == "unsat":
            return SmtResult(status, None, None, out)
        if proc.returncode or status not in {"sat", "unknown"}:
            return SmtResult("unknown", None, proc.stderr.strip() or "smt_error", out)
        if status == "unknown":
            return SmtResult(status, None, "smt_unknown", out)
        try:
            model = _smt_values(" ".join(lines[1:]))
        except (ValueError, ZeroDivisionError):
            return SmtResult("sat", None, "malformed_smt_model", out)
        return SmtResult("sat", model, None, out)


def _smt_values(raw):
    """Decode scalar get-value cells, including signed exact rationals."""
    groups = [[]]
    for token in re.findall(r"\(|\)|[^()\s]+", raw):
        if token == "(":
            groups.append([])
        elif token == ")":
            if len(groups) < 2:
                raise ValueError("unbalanced solver response")
            group = groups.pop()
            groups[-1].append(group)
        else:
            groups[-1].append(token)
    if len(groups) != 1 or len(groups[0]) != 1 or not isinstance(groups[0][0], list):
        raise ValueError("expected get-value response")

    def scalar(expr):
        if isinstance(expr, str):
            if expr in {"true", "false"}:
                return expr == "true"
            value = Fraction(expr)
            return int(value) if value.denominator == 1 else value
        if len(expr) == 2 and expr[0] == "-":
            value = scalar(expr[1])
            if type(value) is not bool:
                return -value
        if len(expr) == 3 and expr[0] == "/":
            a, b = scalar(expr[1]), scalar(expr[2])
            if b and not any(type(v) is bool for v in (a, b)):
                return Fraction(a, b)
        raise ValueError("unsupported SMT value")

    model = {}
    for cell in groups[0][0]:
        if not isinstance(cell, list) or len(cell) != 2 or not isinstance(cell[0], str) or cell[0] in model:
            raise ValueError("malformed or duplicate SMT cell")
        model[cell[0]] = scalar(cell[1])
    return model



class _Reject(ValueError):
    def __init__(self, verdict: str, detail: str):
        super().__init__(detail)
        self.verdict = verdict


def _result(verdict, **fields):
    return ir.json_safe({"verdict": verdict, "exit_code": ir.verdict_exit_code(verdict), **fields})


def _pick(d, *keys, default=None):
    for key in keys:
        if key in d:
            return d[key]
    return default


def _seq(value):
    if not isinstance(value, (list, tuple)):
        raise ValueError("expected an array")
    return value


def _index(value, size):
    i = ir.to_exact_int(value, "index")
    if not 0 <= i < size:
        raise _Reject(ir.TAMPER_BOUNDS, f"index {i} outside Fin {size}")
    return i


def _bits(values, n):
    values = _seq(values)
    if len(values) != n or any(type(v) is not bool for v in values):
        raise ValueError(f"expected {n} Boolean entries")
    return tuple(values)


def _members(values, n):
    values = _seq(values)
    if any(type(v) is bool for v in values):
        return {i for i, v in enumerate(_bits(values, n)) if v}
    return {_index(i, n) for i in values}


def _table(values, n=None):
    rows = _seq(values)
    if not rows:
        raise ValueError("empty table")
    width = len(_seq(rows[0])) if n is None else n
    if width < 1:
        raise ValueError("empty row")
    return [_bits(row, width) for row in rows]


def _edges(values, n):
    if isinstance(values, Mapping):
        values = _pick(values, "edges", "pairs", "table")
    rows = _seq(values)
    if rows and all(isinstance(r, (list, tuple)) and r and type(r[0]) is bool for r in rows):
        if len(rows) != n:
            raise ValueError("incomplete relation")
        return {(s, t) for s, row in enumerate(_table(rows, n)) for t, bit in enumerate(row) if bit}
    result = set()
    for row in rows:
        s, t = _seq(row)
        result.add((_index(s, n), _index(t, n)))
    return result


def _key(value):
    return re.sub(r"[\s_.-]", "", str(value)).casefold()


_OBLIGATION_SELECTORS = {
    "law_id": ir.LawDecl, "claim_id": ir.ClaimDecl, "target_claim_id": ir.ClaimDecl,
}


def _select_target_obligation(bundle):
    return ir.select_obligation_decl(bundle)


def _decl(bundle, kind, *keys, require_unique=True):
    selected = ir.validate_bundle_selectors(bundle)
    for key in keys:
        if key in selected:
            return selected[key]
    items = [d for d in bundle.declarations if isinstance(d, kind)]
    if require_unique and len(items) > 1 and kind in (ir.PairDecl, ir.RunMonitorDecl):
        raise ValueError("Ambiguous target: provide an explicit selector")
    return items[0] if len(items) == 1 else None


def _check_pair_fields(fields, declared, *, overlay):
    for key, expected in declared.items():
        if key not in fields and (overlay or key in {"bound", "scale"}):
            continue
        value = fields.get(key)
        if key == "weights":
            if value is not None:
                value = tuple(ir.to_exact_fraction(v, key) for v in _seq(value))
            elif overlay and expected is None:
                raise ValueError("query adds undeclared pair weights")
        elif key in {"bound_R", "bound"} and value is not None:
            value = ir.to_nonneg_frac(value, key)
        if not _identical(value, expected):
            raise ValueError(f"query changes declared pair {key}")


_SYS_PROTECTED_KEYS = (
    "env", "carrier", "scale_sort", "scale", "extra_scales", "ops", "clocks", "clock", "C",
    "detect", "switch", "deplete", "lockout", "self_blind",
    "tau_detect", "tau_switch", "tau_deplete", "tau_lockout", "tau_self_blind",
    "τ_detect", "τ_switch", "τ_deplete", "τ_lockout", "τ_self_blind",
    "storage", "draw", "supply", "out", "n_inputs", "n_outputs", "step", "steps",
    "s0", "initial", "initial_state", "targets", "g", "live", "contexts", "J",
    "le", "F", "center", "boundaries", "actions", "action", "n_actions",
    "trap", "Trap", "n", "n_states", "size", "action_labels", "summary", "q", "obs",
    "way", "dao", "«道»", "P", "R", "edges", "relation", "relations", "predicates",
    "action_count", "is_unbounded_diagonal", "moves_present",
    "is_continuous_periphery", "higher_order_nonmonotone_gfp",
)
_CLOCK_ALIASES = ("clocks", "clock", "C")
_CLOCK_KEYS = ("detect", "switch", "deplete", "lockout", "self_blind")
_CLOCK_DECL_KEYS = _CLOCK_ALIASES + tuple(
    prefix + name for prefix in ("", "tau_", "τ_") for name in _CLOCK_KEYS
)


def _clock_equivalence(law, system):
    if not law or not system or system.carrier.get("kind") != "CompetingClocks" or law.premises or "expr" in law.raw:
        return False
    conc = law.conclusion
    if not isinstance(conc, Mapping) or set(conc) != {"op", "left", "right"} or conc["op"] != "iff":
        return False
    sides = (conc.get("left"), conc.get("right"))
    if not all(isinstance(s, Mapping) and set(s) == {"op", "clocks"} and s["clocks"] == system.id for s in sides):
        return False
    return {side.get("op") for side in sides} == {"exists_escape", "window_open"}


def _is_bg_clock_equivalence_law(law_decl, sys_decl, query_map, explicit_law):
    return (
        not explicit_law and isinstance(law_decl, ir.LawDecl) and law_decl.id == "clocks_iff"
        and _clock_equivalence(law_decl, sys_decl)
        and _key(_pick(query_map, "schema", "query_kind", "kind", "family", default=""))
        in {"competingclocks", "clocks"}
        and _key(query_map.get("goal")) == "existsescape"
    )


def _goal_matches_conclusion(goal, conclusion):
    return _identical(goal, conclusion, proposition=True) or (
        isinstance(goal, str) and isinstance(conclusion, Mapping)
        and isinstance(conclusion.get("op"), str)
        and not any(k in conclusion for k in (
            "left", "right", "arg", "args", "premises", "conclusion",
            "scale", "scale_sort", "expr", "value",
        ))
        and _key(goal) == _key(conclusion["op"])
    )


def _check_goal_overlays(bundle, law, sys):
    sources = ir.query_selector_sources(bundle)
    explicit = any(src.keys() & _OBLIGATION_SELECTORS.keys() for src in sources)
    # Clock witness queries select one side of the declared clock equivalence.
    clock_goal = _is_bg_clock_equivalence_law(law, sys, bundle.query, explicit) or (
        isinstance(law, ir.ClaimDecl) and _clock_equivalence(law, sys)
        and _key(bundle.query.get("kind")) == "competingclocks"
        and _key(bundle.query.get("goal")) in {"windowopen", "existsescape"})
    authored = law.raw if law else (sys.raw if sys else {})
    goals = [src[field] for src in sources for field in ("expr", "conclusion", "goal")
             if field in src and not (clock_goal and src is bundle.query and field == "goal")]
    if not goals:
        return
    body = authored.get("conclusion")
    if body in (None, {}):
        body = authored.get("expr")
    if body in (None, {}) and sys and sys.ops:
        if len(sys.raw_ops) != 1:
            raise ValueError("Query cannot replace multiple system operations")
        body = sys.raw_ops[0]
        if "expr" in body and "op" not in body:
            body = body["expr"]
    expected = goals[0] if body in (None, {}) else body
    for goal in goals:
        if _goal_matches_conclusion(goal, expected) or _goal_matches_conclusion(expected, goal):
            continue
        bound = ir.declaration_bound_names(law or sys)
        try:
            matches = ir.same_ir(ir.parse_authored_expr(goal, bound=bound),
                                 ir.parse_authored_expr(expected, bound=bound), proposition=True)
        except ir.PrcCompileError as exc:
            raise ValueError("Incompatible query goal") from exc
        if not matches:
            raise ValueError("Query changes the authored goal")


def _check_clock_overlays(overlays, declared):
    sort, values = _clock_values(declared)
    for fields in overlays:
        for alias in _CLOCK_ALIASES:
            if alias in fields and _clock_values({"scale_sort": sort, alias: fields[alias]}) != (sort, values):
                raise ValueError(f"query changes declared clock alias {alias!r}")
        clock_fields = [fields, *(fields[a] for a in _CLOCK_ALIASES if isinstance(fields.get(a), Mapping))]
        for source in clock_fields:
            for index, name in enumerate(_CLOCK_KEYS):
                for key in (name, "tau_" + name, "τ_" + name):
                    if key in source and _number(source[key], sort) != values[index]:
                        raise ValueError(f"query changes declared clock {key!r}")


def _consistent(values, role):
    """Read a role once, requiring agreement between all supplied spellings."""
    values = iter(values)
    first = next(values, None)
    if any(not _identical(value, first) for value in values):
        raise ValueError(f"conflicting values for {role!r}")
    return first


def _family(keys, sources, normalize=None):
    return _consistent(
        (normalize(k, source[k]) if normalize else source[k]
         for source in sources for k in keys if k in source), keys[0],
    )


def _resolve_field(key, value, sys, obs, run):
    if not isinstance(value, str):
        return value
    if key == "relation":
        namespace = {**sys.carrier.get("relations", {}), **sys.relations} if sys else {}
    elif key in {"live", "predicate"}:
        namespace = {**sys.carrier.get("predicates", {}), **sys.predicates} if sys else {}
    elif key == "trace":
        namespace = {k: run.raw[k] for k in ("trajectory", "twin_trajectory") if run and k in run.raw}
    elif key == "summary":
        if obs and obs.map_kind == "obs" and obs.mapping is not None and value in {obs.id, "obs"}:
            return obs.mapping
        namespace = sys.raw if sys else {}
    else:
        return value
    if value not in namespace:
        raise ValueError(f"unknown declared {key} reference {value!r}")
    return namespace[value]


def _overlay_schema(overlays, pair, run):
    names = []
    for fields in overlays:
        for key in ("schema", "query_kind", "kind", "family"):
            if key not in fields:
                continue
            value = fields[key]
            if not isinstance(value, str) or not _key(value):
                raise ValueError("invalid query schema")
            name = _key(value)
            if (fields is overlays[0] and key == "kind" and name == "modal"
                    and _key(fields.get("schema")) in _MODAL_KINDS):
                continue
            names.append(name)
    schema = _consistent(names, "query schema")
    if schema in {"refute", "witness", "checkclaim", "ablation", "run", "monitor", "compile"}:
        if run and run.twin_trajectory:
            return "twintrace"
        if pair:
            return "coupledpair"
        return None
    if schema is not None and pair and schema not in {"coupledpair", "weightedcoupledpair"}:
        raise ValueError("query schema conflicts with declared pair")
    if schema is not None and run and run.twin_trajectory and schema not in {"twintrace", "twinprefix"}:
        raise ValueError("query schema conflicts with declared twin trace")
    return schema


def _law_alias_bindings(law) -> list[tuple[str, Any]]:
    return [(name, value) for name, value, _ in ir._alias_bindings(law)]


_FORMULA_OPS = {"not", "and", "or", "iff", "imp", "preimp", "forall", "exists"}
_TERM_FIELD_KEYS = {"x", "y", "s", "t", "at", "state", "index", "src", "source", "dst", "target"}


def _op_key(node):
    return _key(_pick(node, "op", "kind", "atom", "name", default=""))


def _unwrap_term_value(node):
    if isinstance(node, Mapping):
        if _op_key(node) in {"atom", "ident"}:
            return node["name"]
        if _op_key(node) in {"const", "num"}:
            return node["value"]
    return node


_VAR_FIELDS = frozenset({"x", "y", "s", "t", "at", "state", "arg", "args", "index",
                         "src", "source", "dst", "target", "atom"})
_VAR_TOKEN = ir._QUALIFIED_PART_RE


def _quantifier_vars(node):
    return ir.quantifier_vars(node)


def _free_vars(node: Any) -> set[str]:
    if isinstance(node, str):
        return set(_VAR_TOKEN.findall(node))
    if isinstance(node, (list, tuple)):
        return {name for child in node for name in _free_vars(child)}
    if not isinstance(node, Mapping):
        return set()
    if _op_key(node) in {"forall", "exists"}:
        return _free_vars(node.get("body")) - set(_quantifier_vars(node))
    return {name for key, child in node.items()
            if key in _VAR_FIELDS or key == "name" and _op_key(node) in {"atom", "ident"}
            or isinstance(child, (Mapping, list, tuple)) or key in {"body", "expr", "left", "right", "premises", "conclusion"}
            for name in _free_vars(child)}


def _rename_free_var(node: Any, old: str, new: str) -> Any:
    if isinstance(node, str):
        return _VAR_TOKEN.sub(lambda m: new if m.group() == old else m.group(), node)
    if isinstance(node, (list, tuple)):
        return type(node)(_rename_free_var(child, old, new) for child in node)
    if not isinstance(node, Mapping):
        return node
    if _op_key(node) in {"forall", "exists"} and old in _quantifier_vars(node):
        return dict(node)
    return {key: _rename_free_var(child, old, new)
            if key in _VAR_FIELDS or key == "name" and _op_key(node) in {"atom", "ident"}
            or isinstance(child, (Mapping, list, tuple)) or key in {"body", "expr", "left", "right", "premises", "conclusion"}
            else child for key, child in node.items()}


def _expand_law_aliases(node: Any, aliases: list[tuple[str, Any]], params: Mapping[str, Any]) -> Any:
    param_names = set(params or ())
    expanded: dict[str, Any] = {}
    pending = {name for name, _ in aliases}

    def expand_node(n: Any, bound: set[str]) -> Any:
        if isinstance(n, str):
            if n not in bound and n in expanded:
                return expanded[n]
            def substitute(match):
                token = match.group()
                value = _unwrap_term_value(expanded.get(token))
                return str(value) if token not in bound and type(value) in (str, int) else token
            return _VAR_TOKEN.sub(substitute, n)
        if isinstance(n, Mapping):
            op = _op_key(n)
            if op in {"atom", "ident"}:
                name = str(n.get("name", ""))
                if name in bound:
                    return dict(n)
                if name in expanded:
                    val = expanded[name]
                    if isinstance(val, Mapping):
                        return {**val, **({"id": n["id"]} if "id" in n else {})}
                    return val
                if name in pending and name not in param_names:
                    raise ValueError(f"Cyclic or unresolved sequential alias: {name!r}")
                if name not in param_names and name in ir._BOOL_LITERALS:
                    return ir.normalize_prop_ast(n)
                return dict(n)
            if op in ("forall", "exists"):
                q_vars = set(_quantifier_vars(n))
                out = dict(n)
                body = n.get("body")
                refs = _free_vars(body) - bound - q_vars
                free_values = {v for ref in refs if ref in expanded for v in _free_vars(expanded[ref])}
                # Include bound names too: freshness must hold under nested quantifiers.
                occupied = set(_VAR_TOKEN.findall(str((body, expanded, n.get("var_types"))))) | bound | param_names | q_vars
                for var in sorted(q_vars & free_values):
                    fresh = var + "_alias"
                    while fresh in occupied:
                        fresh += "_"
                    occupied.add(fresh)
                    body = _rename_free_var(body, var, fresh)
                    if out.get("var") == var:
                        out["var"] = fresh
                    if "vars" in out:
                        out["vars"] = [fresh if v == var else v for v in out["vars"]]
                    if isinstance(out.get("var_types"), Mapping):
                        out["var_types"] = {fresh if k == var else k: v for k, v in out["var_types"].items()}
                if "body" in out:
                    out["body"] = expand_node(body, bound | set(_quantifier_vars(out)))
                return out
            out = {}
            for k, v in n.items():
                if isinstance(v, Mapping):
                    out[k] = expand_node(v, bound)
                elif isinstance(v, list):
                    out[k] = [expand_node(item, bound) for item in v]
                elif isinstance(v, tuple):
                    out[k] = tuple(expand_node(item, bound) for item in v)
                elif k in _VAR_FIELDS | {"left", "right", "body", "expr", "conclusion"} and isinstance(v, str):
                    out[k] = expand_node(v, bound)
                else:
                    out[k] = v
                if k in _TERM_FIELD_KEYS or k in {"arg", "atom"} and op not in _FORMULA_OPS:
                    out[k] = _unwrap_term_value(out[k])
                elif k == "args" and op in {"r", "rel", "relat", "edge", "relation"}:
                    out[k] = [_unwrap_term_value(a) for a in out[k]]
            return out
        if isinstance(n, list):
            return [expand_node(item, bound) for item in n]
        if isinstance(n, tuple):
            return tuple(expand_node(item, bound) for item in n)
        return n

    for name, value in aliases:
        if isinstance(value, Mapping) and "ref" in value:
            value = value["ref"]
        if isinstance(value, str):
            if value in ir._BOOL_LITERALS or re.fullmatch(r"[^\W\d][\w'.]*", value):
                parsed = {"op": "atom", "name": value}
            else:
                try:
                    parsed = ir.parse_prop_expr(value, bound=frozenset(param_names) | expanded.keys())
                except ValueError:
                    parsed = value
        else:
            parsed = value
        expanded[name] = expand_node(parsed, set())
        pending.discard(name)
    return ir.normalize_prop_ast(expand_node(node, set()), bound=frozenset(param_names))


def _expanded_law_obligation(law) -> tuple[tuple[Any, ...], Any]:
    aliases = _law_alias_bindings(law)
    return (
        tuple(_expand_law_aliases(p_item, aliases, law.params) for p_item in law.premises),
        _expand_law_aliases(law.conclusion, aliases, law.params),
    )


def _schema_matches_law(schema, law, pair, run, background, expanded_conclusion=None, expanded_premises=None):
    raw_conc = law.conclusion if expanded_conclusion is None else expanded_conclusion
    raw_prem = law.premises if expanded_premises is None else expanded_premises
    conc = raw_conc if isinstance(raw_conc, Mapping) else {}
    op = _key(conc.get("op", ""))
    if schema in _MODAL_KINDS | {"refute", "witness", "checkclaim", "continuousperiphery", "diagonal",
                                 "typecheck", "compilertypecheck", "schemacheck"}:
        return True
    if schema in {"gfp", "finitegfp", "modalgfp"}:
        return op in {"gfp", "finitegfp", "modalgfp"} or "F" in law.raw or "expected_set" in law.raw
    if schema in {"competingclocks", "clocks"}:
        sides = (conc.get("left"), conc.get("right"))
        return (background or op in {"competingclocks", "clocks", "existsescape", "windowopen"}
                or op == "iff" and {_key(s.get("op")) for s in sides if isinstance(s, Mapping)}
                == {"existsescape", "windowopen"})
    if schema in _SCALE_SCHEMAS:
        return _is_scale_problem({**law.params, **law.raw, "premises": raw_prem, "conclusion": raw_conc})
    if schema in _PARAM_KINDS:
        return (getattr(law, "param_indep_cert", None) is not None or op in _PARAM_KINDS
                or any(k in law.params or k in conc or k in conc.values() for k in ("d", "v")))
    if schema in {"coupledpair", "weightedcoupledpair"}:
        return pair is not None or op in {"coupledpair", "weightedcoupledpair", "neutral", "neutrality",
                                          "neutralandbounded", "storagewithinbound", "closedstoragebound"}
    if schema in _PROFILE_KINDS:
        adapter = _PROFILE_KINDS[schema]
        if adapter == "rank":
            return op in {"rankpreserveslive", "antiranking"}
        if adapter == "ctx":
            return op in {"contexteq", "modalcontexteq", "ctxeq"}
        return op in {"closed", "subset", "quotientblindness", "exactsummary", "observationfidelity"}
    graph = {"openfuture", "agef", "lasso", "infinitelasso"}
    if schema in graph:
        return op in graph
    standpoint = {"valobj", "standpoint", "crossspecies", "standpointinvariant", "subtrue", "unrestricted"}
    if schema in standpoint:
        return bool(getattr(law, "val_obj_decls", ())) or op in standpoint
    if schema in {"twintrace", "twinprefix"}:
        return run is not None and bool(run.twin_trajectory) and op in {"twintrace", "twinprefix"}
    return bool(op) and op == schema


def _relevant_systems(bundle, law, pair, run):
    systems = [d for d in bundle.declarations if isinstance(d, ir.SysDecl)]
    refs = {source[key] for source in ir.query_selector_sources(bundle) for key in ("system_id", "sys_id")
            if key in source}
    if run:
        refs.add(run.system_id)
        run_pair = bundle.by_id.get(run.pair_id)
        if isinstance(run_pair, ir.PairDecl):
            refs.update((run_pair.left_sys, run_pair.right_sys))
    if pair:
        refs.update((pair.left_sys, pair.right_sys))
    if law:
        adj = {d.id: ir._collect_alias_refs(d, bundle.by_id) for d in bundle.declarations}
        refs.update(ir._transitive_closure(law.id, adj))
        for vo in getattr(law, "val_obj_decls", ()):
            refs.update(vo.get("source", ()))
    relevant = [d for d in systems if d.id in refs]
    if relevant:
        return relevant
    # A closed selected law has no implicit model. A relational obligation may
    # still take its finite tables from the sole system in the bundle.
    if law and any(k in src for src in ir.query_selector_sources(bundle) for k in _OBLIGATION_SELECTORS):
        exp_premises, exp_conclusion = _expanded_law_obligation(law)
        obligation = {**law.raw, "premises": exp_premises, "conclusion": exp_conclusion}
        closed = _is_closed_prop_problem(obligation)
        modal = ("F" in law.raw or "expected_set" in law.raw or any(
            _has_modal_obligation(obligation.get(k), tables_only=closed)
            for k in ("premises", "conclusion", "expr", "prop_expr", "op_check", "ops")))
        if len(systems) != 1 or not modal and (closed or _is_scale_problem(obligation)):
            return []
    return systems


def _add_law_fields(p, law, bundle):
    if law is None:
        return {}
    cert = getattr(law, "param_indep_cert", None)
    law_sources = (law.raw, law.params, cert or {})
    for key, value in law.params.items():
        p.setdefault(key, value)
    declared_law = {"premises": law.premises, "conclusion": law.conclusion}
    if "env" in p and "env" in law.raw and not _identical(p["env"], law.raw["env"]):
        raise ValueError("Conflicting declared environments")
    if "scale_sort_explicit" in law.raw:
        declared_law["scale_sort_explicit"] = law.raw["scale_sort_explicit"]
    if getattr(law, "extra_scales", ()):
        declared_law["extra_scales"] = law.extra_scales
    for key in ("env", "expr", "extra_scales", "target_arity", "theorem", "expected_set", "F",
                "n", "n_states", "size", "x", "arg", "s0", "time_lt",
                "law", "law_table", "Target", "target", "target_table"):
        if any(key in src for src in law_sources):
            declared_law[key] = _family((key,), law_sources)
    scale = law.scale_sort
    if scale is not None:
        declared_law["scale_sort"] = scale
    for vo in getattr(law, "val_obj_decls", ()):
        declared_law["val_obj"] = _pick(vo, "mapping", "table")
        if "source" in vo:
            positions, world = (bundle.by_id[k] for k in vo["source"])
            declared_law.update(center=positions.raw["center"], rel=world.relations["rel"],
                                n_positions=positions.carrier["n"], n_world=world.carrier["n"])
    for var in ("d", "v"):
        domain = law.params.get(var)
        if isinstance(domain, str) and isinstance(bundle.by_id.get(domain), ir.SysDecl):
            declared_law["n_" + var] = bundle.by_id[domain].carrier["n"]
            p.pop(var, None)
    if cert is not None:
        p.update(cert)
        p["schema"] = "ParamIndep"
    declared_law.update({k: p[k] for k in ("n_d", "n_v", "d", "v", "v0") if k in p})
    p.update(declared_law)
    return declared_law


def _check_role_aliases(sys, law, pair, declared_sys, declared_obs, declared_law, fields, schema):
    carrier = sys.carrier if sys else {}
    predicates = declared_sys.get("predicates", {})
    relations = declared_sys.get("relations", {})
    size_sources = [carrier, declared_sys, declared_law, fields]
    if "carrier" in fields:
        if not isinstance(fields["carrier"], Mapping) or sys and not _identical(fields["carrier"], carrier):
            raise ValueError("query changes declared carrier")
        size_sources.append(fields["carrier"])
    _family(("n", "n_states", "size"), size_sources)
    _family(("s0", "initial_state", "initial"), [declared_sys, declared_law, fields])
    graph = ("steps", "step", "edges", "relation", "R")
    _family(graph, [declared_sys, {k: relations[k] for k in graph if k != "relation" and k in relations}, fields])
    _family(("targets", "g"), [declared_sys, predicates, fields],
            lambda k, v: [v] if k == "g" else v)
    _family(("trap", "Trap"), [declared_sys, fields])
    _family(("P", "way", "dao", "«道»"), [declared_sys, predicates, fields])
    observed = _family(("obs", "summary", "q"), [declared_sys, declared_obs, fields])
    for declared in (declared_sys, declared_law):
        _family(("scale_sort", "scale"), (declared, fields))
    labels = None
    if not pair:
        action_sources = [declared_sys, fields]
        counts = ("n_actions", "action_count")
        count = _family(counts, action_sources)
        labels = _family(("action_labels", "actions", "action"), action_sources,
                         lambda k, v: [v] if k == "action" else _seq(v))
        if labels is not None:
            if any(k in s for s in action_sources for k in counts) and not _identical(count, len(labels)):
                raise ValueError("inconsistent action carrier")
            if (any(k in declared_sys for k in counts)
                    and not any(k in declared_sys for k in ("action_labels", "actions", "action"))):
                raise ValueError("query adds undeclared action labels")
    for keys in (("law", "law_table"), ("Target", "target", "target_table")):
        if (getattr(law, "param_indep_cert", None) is not None and fields.keys() & set(keys)
                and not declared_law.keys() & set(keys)):
            raise ValueError(f"query adds undeclared {keys[0]} table")
        _family(keys, [declared_law, fields])
    if any(k in declared_law for k in ("x", "arg", "s0")) or schema in {"gfp", "finitegfp", "modalgfp"}:
        _family(("x", "arg", "s0"), [declared_law, fields])
    return observed, labels


def _problem(bundle):
    query = bundle.query
    raw_overlays = ir.query_selector_sources(bundle)
    sys = _decl(bundle, ir.SysDecl, "system_id", "sys_id")
    law = _select_target_obligation(bundle)
    pair = _decl(bundle, ir.PairDecl, "pair_id")
    run = _decl(bundle, ir.RunMonitorDecl, "monitor_id", "run_id")
    obs = _decl(bundle, ir.MapDecl, "obs_map_id")
    systems = _relevant_systems(bundle, law, pair, run)
    if sys is None and len(systems) == 1:
        sys = systems[0]
    elif sys and sys not in systems:
        sys = None

    _check_goal_overlays(bundle, law, sys)
    sys_raw = sys.raw if sys else {}
    relations = sys.relations if sys else {}
    predicates = sys.predicates if sys else {}
    carrier = sys.carrier if sys else {}
    declared_sys = {k: _resolve_field(k, sys_raw[k], sys, obs, run)
                    for k in _SYS_PROTECTED_KEYS if k in sys_raw}
    p = {**sys_raw, **carrier}
    for key in ("relations", "predicates"):
        tables = {}
        for source in (carrier, sys_raw):
            group = source.get(key, {})
            if not isinstance(group, Mapping):
                raise ValueError(f"{key} must be a table namespace")
            for name, table in group.items():
                if any(name in src and not _identical(src[name], table) for src in (p, carrier, sys_raw)):
                    raise ValueError(f"Conflicting table {name!r}")
                p[name] = tables[name] = table
        if tables:
            p[key] = declared_sys[key] = tables
    if sys:
        p["fixed_relations"] = sys.fixed_relations
        for source in (carrier, sys_raw):
            tables = source.get("fixed_relations")
            if isinstance(tables, Mapping):
                for name, table in tables.items():
                    if name in p and not _identical(table, p[name]):
                        raise ValueError(f"Conflicting fixed relation {name!r}")
                    p[name] = table
        if sys.ops:
            declared_sys["ops"] = list(sys.ops)
        p.update(declared_sys)
    declared_obs = {}
    if obs and obs.map_kind == "obs":
        declared_obs.update({k: obs.raw[k] for k in (
            "map_kind", "source", "target", "attached_to", "revocable_proof", "channel_law",
        ) if k in obs.raw})
        if obs.mapping is not None:
            declared_obs["obs"] = p["obs"] = obs.mapping
        obs_target = bundle.by_id.get(obs.target)
        if isinstance(obs_target, ir.SysDecl) and "n" in obs_target.carrier:
            declared_obs["n_obs"] = p["n_obs"] = obs_target.carrier["n"]

    declared_law = _add_law_fields(p, law, bundle)

    pair_fields = {}
    if pair:
        components = [bundle.by_id[k].raw for k in (pair.left_sys, pair.right_sys)]
        pair_fields = {k: getattr(pair, k) for k in (
            "allowed", "left_sys", "right_sys", "weights", "bound_R", "scale_sort",
            "interchange_proof", "right_cancellative_proof", "step_rel", "desugared_sys_id", "desugared_proc_id",
        )}
        pair_fields.update(components=components, bound=pair.bound_R, scale=pair.scale_sort)
        p.update(pair.raw)
        p.update(pair_fields)
        p["schema"] = "coupledPair"
    declared_run = {}
    if run:
        declared_run = {k: run.raw[k] for k in (
            "system_id", "pair_id", "obs_map_id", "horizon_T", "trajectory", "twin_trajectory",
            "monitor_spec", "premise_inventory", "declared_premises", "lean_proof_ref", "V_set", "imports",
        ) if k in run.raw}
        p.update(run.raw)
        # Lowered monitors can leave optional references null until a system is selected.
        for ref in ("system_id", "pair_id", "obs_map_id"):
            if run.raw.get(ref) is None:
                declared_run.pop(ref, None)
                p.pop(ref, None)
        if run.twin_trajectory:
            p["schema"] = "twin_trace"

    # Resolve references in their declaration namespaces before comparing or merging any overlays.
    schema = _overlay_schema(raw_overlays, pair, run)
    explicit_law = any(k in fields for fields in raw_overlays for k in _OBLIGATION_SELECTORS)
    is_bg_clock_law = _is_bg_clock_equivalence_law(law, sys, query, explicit_law)
    selectors = {"system_id": sys, "sys_id": sys, "pair_id": pair, "obs_map_id": obs,
                 "run_id": run, "monitor_id": run, **dict.fromkeys(_OBLIGATION_SELECTORS, law)}
    for name in relations.keys() & predicates.keys():
        if not _identical(relations[name], predicates[name]):
            raise ValueError(f"relation and predicate have different tables for {name!r}")
    protected = (declared_sys, relations, predicates, declared_obs, declared_run, declared_law, p)
    seen = {}
    for fields in raw_overlays:
        if pair:
            _check_pair_fields(fields, pair_fields, overlay=True)
        for key, raw in fields.items():
            if key in {"schema", "kind", "query_kind", "family", "problem", "model"}:
                continue
            if key in selectors:
                selected = selectors[key]
                if (not isinstance(raw, str) or not raw or selected is None or selected.id != raw
                        or key in _OBLIGATION_SELECTORS and not isinstance(selected, _OBLIGATION_SELECTORS[key])):
                    raise ValueError(f"invalid {key} selector {raw!r}")
            value = _resolve_field(key, raw, sys, obs, run)
            if key not in pair_fields:
                for source in (*protected, seen):
                    if key in source and not _identical(source[key], value, proposition=key in {"premises", "conclusion"}):
                        raise ValueError(f"query changes declared or previously supplied {key!r}")
            seen[key] = value

    observed, labels = _check_role_aliases(sys, law, pair, declared_sys, declared_obs, declared_law, seen, schema)
    if labels is not None:
        p["action_labels"] = labels
    if any(k in declared_sys for k in _CLOCK_DECL_KEYS):
        _check_clock_overlays((declared_sys, seen), sys_raw)
    elif schema in {"competingclocks", "clocks"}:
        _check_clock_overlays((seen,), {**p, **seen})
    p.update(seen)
    if observed is not None:
        p["obs"] = observed
    if law:
        for key in ("premises", "conclusion"):
            if not _identical(p[key], declared_law[key], proposition=True):
                raise ValueError("query changes declared obligation")
        if "expr" in law.raw and any(key in seen for key in (
            "op_check", "left", "right", "ops", "goal",
        )):
            raise ValueError("query substitutes declared expression")
    if law and "prop_expr" in seen:
        text = seen["prop_expr"]
        if not isinstance(text, str) or ir.parse_prop_expr(text, bound=ir.declaration_bound_names(law)) != ir.authored_prop_ast(law):
            raise ValueError("query.prop_expr conflicts with the authored declaration")
    if law and law.conclusion not in (None, {}, ()) and not is_bg_clock_law:
        for key in ("expr", "op_check", "left", "right", "ops"):
            if key in seen and not any(key in source and _identical(seen[key], source[key])
                                       for source in (law.raw, sys_raw)):
                raise ValueError(f"query substitutes declared conclusion with {key!r}")
    if law:
        exp_premises, exp_conclusion = _expanded_law_obligation(law)
        if "expr" in p:
            expr = p["expr"]
            if isinstance(expr, str):
                expr = ir.parse_authored_expr(expr, bound=ir.declaration_bound_names(law))
            expr = _expand_law_aliases(expr, _law_alias_bindings(law), law.params)
            if exp_conclusion and not _identical(exp_conclusion, expr):
                raise ValueError("Law expr conflicts with conclusion")
            p["expr"] = expr
            if not exp_conclusion:
                exp_conclusion = expr
        p["premises"] = exp_premises
        p["conclusion"] = exp_conclusion
        if "prop_expr" in seen:
            goal = exp_conclusion or p.get("expr")
            p["prop_expr"] = ({"op": "pre_imp", "premises": list(exp_premises), "conclusion": goal}
                              if exp_premises else goal)
    else:
        exp_premises, exp_conclusion = (), None
        if "prop_expr" in seen and isinstance(seen["prop_expr"], str) and not _has_scale_string(seen["prop_expr"]):
            p["prop_expr"] = ir.normalize_prop_ast(ir.parse_prop_expr(seen["prop_expr"]))
    schema = schema or p.get("schema")
    if schema is None:
        conclusion = p.get("conclusion")
        if _has_modal_obligation(conclusion, tables_only=True):
            schema = "closed" if isinstance(conclusion, Mapping) and _op_key(conclusion) == "closed" else "modal"
        elif _is_scale_problem(p):
            schema = "scalecheck"
        elif _has_modal_obligation(conclusion):
            schema = "closed" if isinstance(conclusion, Mapping) and _op_key(conclusion) == "closed" else "modal"
        elif isinstance(conclusion, Mapping) and conclusion.get("op"):
            schema = conclusion["op"]
        elif _is_closed_prop_problem(p):
            schema = "checkclaim"
        elif isinstance(p.get("prop_expr"), Mapping):
            schema = _op_key(p["prop_expr"])
        else:
            schema = "modal"
    p["schema"] = _key(schema)
    if law and bundle.stage in {"check_claim", "witness", "refute", "ablation"}:
        if not _schema_matches_law(
            p["schema"],
            law,
            pair,
            run,
            is_bg_clock_law,
            expanded_conclusion=exp_conclusion,
            expanded_premises=exp_premises,
        ):
            raise ValueError(f"query schema {schema!r} incompatible with declared obligation")
    p.pop("_use_query_clock_goal", None)
    if is_bg_clock_law:
        p["_use_query_clock_goal"] = True
    if pair:
        _check_pair_fields(p, pair_fields, overlay=False)
    contexts = [*systems, *([pair] if pair else [])]
    scales = {v for d in contexts for v in d.extra_scales}
    scales.update(d.scale_sort for d in contexts if d.scale_sort_explicit and d.scale_sort)
    unannotated = any(not d.scale_sort_explicit or d.scale_sort is None for d in systems)
    if law:
        adj = {d.id: ir._collect_alias_refs(d, bundle.by_id) for d in bundle.declarations}
        scales, _, unannotated = ir.compute_decl_scale_scope(
            law, bundle.by_id, adj, raw_overlays, {law.id}, (scales, scales, unannotated))
    p.pop("_bundle_scales", None)
    p.pop("_has_unannotated_sys", None)
    if scales:
        ordered = (s for d in bundle.declarations for s in
                   (getattr(d, "scale_sort", None), *getattr(d, "extra_scales", ())) if s in scales)
        p["_bundle_scales"] = tuple(dict.fromkeys(ordered))
    if unannotated:
        p["_has_unannotated_sys"] = True
    p["_system_delegates"] = any(
        (d.is_unbounded_diagonal and d.moves_present) or d.is_continuous_periphery
        or d.higher_order_nonmonotone_gfp or d.scale_sort == "realPeriphery"
        or d.carrier.get("kind") in {"Real", "Complex", "ℝ", "ℂ"} for d in systems
    )
    p["_prop_params"] = tuple(name for name, typ in law.params.items() if typ == "Prop") if law else ()
    p["_bound"] = ir.declaration_bound_names(law or sys)
    p["_systems"] = {ir._name_key(d.id): d.carrier for d in bundle.declarations if isinstance(d, ir.SysDecl)}
    return p


# Modal formulas compile to a finite Boolean circuit. Both the enumerator and
# replay evaluate the circuit on concrete R/P cells. SMT only proposes cells.
def _join(op, args):
    args = tuple(args)
    if op == "not":
        return not args[0] if type(args[0]) is bool else ("not", *args)
    identity = op == "and"
    if any(a is not identity and type(a) is bool for a in args):
        return not identity
    args = tuple(a for a in args if type(a) is not bool)
    if len(args) == 1:
        return args[0]
    return (op, *args) if args else identity


def _term(x, env, n):
    return _index(env.get(x, x), n)


class _UnboundedQuantifier(_Reject):
    def __init__(self, *, symbolic=False):
        super().__init__(ir.VERDICT_UNDECIDED_BOUNDED, "Quantifier domain exceeds finite evidence")
        self.symbolic = symbolic


def _quantifier_domain(typ, n, env):
    systems = env.get("_systems", {})
    if not isinstance(typ, str):
        raise ValueError("Quantifier type must be text")
    typ = typ.strip()
    system = ir._name_key(typ).removesuffix(".State")
    if system in systems:
        carrier = systems[system]
        typ = carrier.get("kind", "")
        if not isinstance(typ, str):
            raise _UnboundedQuantifier()
        if typ == "Fin":
            size = ir.to_exact_int(carrier["n"], "Fin size")
            if size < 0:
                raise ValueError("Fin size must be non-negative")
            return range(size), True
    else:
        finite = re.fullmatch(r"Fin(?:\s+(\d+)|\(\s*(\d+)\s*\))", typ)
        if finite:
            return range(int(finite[1] or finite[2])), True
    if typ in {"", "State", "U", "S"}:
        return range(n), True
    if typ in {"Empty", "PEmpty"}:
        return range(0), True
    if typ in {"Unit", "PUnit"}:
        return range(1), True
    if typ == "Bool":
        return (False, True), True
    if typ in {"Real", "Complex", "ℝ", "ℂ"}:
        raise _Reject(ir.VERDICT_UNBOUNDED_DELEGATE, "Continuous quantifier domain")
    if typ in {"Nat", "ℕ", "Int", "ℤ"}:
        return range(n), False
    raise _UnboundedQuantifier()


def _bool_atom_value(node):
    if type(node) is bool:
        return node
    if isinstance(node, str):
        return ir._BOOL_LITERALS.get(node)
    if isinstance(node, Mapping):
        op = _op_key(node)
        if op == "bool":
            return ir.require_bool(node, "value")
        if op in {"ident", "atom"}:
            return ir._BOOL_LITERALS.get(node.get("name"))
        if "value" not in node:
            return ir._BOOL_LITERALS.get(node.get("op", node.get("kind")))
    return None


def _modal_rel_pred_names(spec):
    indices = spec.get("indices") or ()
    args = spec.get("args") or ()
    rel = _pick(spec, "rel", "relation", default=indices[0] if indices else "R")
    default = args[0] if args and _op_key(spec) == "closed" else indices[1] if len(indices) > 1 else "P"
    pred = _pick(spec, "predicate", "pred", default=default)
    literal = _bool_atom_value(pred)
    return rel, literal if literal is not None else _unwrap_term_value(pred)


def _modal_table(data, name, group):
    fixed = data.get("fixed_relations", ())
    namespace = data.get(group, {})
    if not isinstance(namespace, Mapping):
        raise ValueError(f"{group} must be a table namespace")
    table = data[name] if name in data else namespace.get(name)
    if name in fixed:
        if isinstance(fixed, Mapping):
            if table is not None and not _identical(fixed[name], table):
                raise ValueError(f"Conflicting fixed table {name!r}")
            table = fixed[name]
        if table is None:
            raise ValueError(f"Missing fixed table {name!r}")
    return table


def _formula(spec, n, env=None):
    env = env or {}
    if type(spec) is bool:
        return spec
    if isinstance(spec, str):
        if spec in env:
            return ir.require_bool(env, spec)
        if spec in env.get("_bound", ()):
            raise _Reject(ir.VERDICT_UNDECIDED_BOUNDED, "Unbound proposition")
        literal = _bool_atom_value(spec)
        if literal is not None:
            return literal
        if _has_scale_string(spec):
            default_sort, known_scales = _scale_context(env.get("_tables", {}))
            holds, w, _ = _eval_scale_node(spec, default_sort, known_scales,
                                           bound=env.get("_bound", frozenset()),
                                           env={**env, "_tables": env.get("_tables", {})}, n=n)
            if w and w.get("delegate"):
                raise _Reject(ir.VERDICT_UNBOUNDED_DELEGATE, "Real periphery scale obligation")
            return holds
        s = spec.strip().strip("()").strip()
        m = re.fullmatch(r"([PR])\s*\(?\s*(\w+)(?:[,\s]+(\w+))?\s*\)?", s)
        if m:
            op, x, y = m.groups()
            spec = {"op": op, "x": x, "y": y}
        elif " ∨ " in s:
            spec = {"op": "or", "args": s.split(" ∨ ")}
        elif " ∧ " in s:
            spec = {"op": "and", "args": s.split(" ∧ ")}
        else:
            spec = {"op": s}
    if not isinstance(spec, Mapping):
        raise ValueError("expected a finite formula")
    if "expr" in spec:
        ir.validate_expr_wrapper(spec)
        return _formula(spec["expr"], n, env)
    spec = ir.normalize_prop_ast(spec, bound=frozenset(env).union(env.get("_bound", ())))
    if not isinstance(spec, Mapping):
        return _formula(spec, n, env)
    op = _op_key(spec)
    if op == "atom":
        return _formula(spec["name"], n, env)
    if op in {"true", "false"}:
        return op == "true"
    if op == "bool":
        return ir.require_bool(spec, "value")
    if op == "call" and spec.get("name") in {"P", "R"}:
        args = [_unwrap_term_value(arg) for arg in spec.get("args", ())]
        if spec["name"] == "P" and len(args) == 1:
            return _formula({"op": "at", "state": args[0]}, n, env)
        if spec["name"] == "R" and len(args) == 2:
            return _formula({"op": "R", "args": args}, n, env)
        raise ValueError("Invalid predicate or relation arity")
    if op == "preimp":
        pre = _join("and", (_formula(a, n, env) for a in _seq(spec["premises"])))
        return _join("or", (_join("not", (pre,)), _formula(spec["conclusion"], n, env)))
    if op in {"and", "or", "imp", "iff", "not"}:
        args = spec.get("args")
        if args is None:
            args = [spec["arg"]] if op == "not" else [spec["left"], spec["right"]]
        a = [_formula(child, n, env) for child in args]
        if op == "imp":
            x, y = a
            return _join("or", (_join("not", [x]), y))
        if op == "iff":
            x, y = a
            return _join("or", (_join("and", (x, y)), _join("and", (_join("not", [x]), _join("not", [y])))))
        if op == "not" and len(a) != 1:
            raise ValueError("negation needs one argument")
        return _join(op, a)
    if op in {"forall", "exists"} and "body" in spec:
        q_vars = _quantifier_vars(spec)
        if not q_vars or any(not isinstance(v, str) or not v for v in q_vars):
            raise ValueError("quantifier needs one or more variable names")
        domains = [_quantifier_domain(ir.quantifier_types(spec).get(v, ""), n, env) for v in q_vars]
        result = _join("and" if op == "forall" else "or", (
            _formula(spec["body"], n, {**env, **dict(zip(q_vars, values))})
            for values in product(*(domain for domain, _ in domains))
        ))
        if not all(complete for _, complete in domains) and result is not (op == "exists"):
            raise _UnboundedQuantifier(symbolic=type(result) is not bool)
        return result
    states = range(n)
    data = env.get("_tables", {})
    rel_name, pred_name = _modal_rel_pred_names(spec)
    rel_data = _modal_table(data, rel_name, "relations")
    pred_data = _modal_table(data, pred_name, "predicates")
    if rel_data is None and rel_name != "R" or pred_data is None and pred_name != "P" and type(pred_name) is not bool:
        raise ValueError("Unknown modal relation or predicate")
    other_rel = None if rel_data is None else _edges(rel_data, n)
    other_pred = ((pred_name,) * n if type(pred_name) is bool else
                  None if pred_data is None else _bits(pred_data, n))
    def r(x, y):
        if other_rel is None:
            if "_open_tables" in env:
                env["_open_tables"].add("R")
            return f"r_{x}_{y}"
        if "_fixed_tables" in env:
            env["_fixed_tables"].add(rel_name)
        return (x, y) in other_rel

    def pred(x):
        if other_pred is None:
            if "_open_tables" in env:
                env["_open_tables"].add("P")
            return f"p_{x}"
        if "_fixed_tables" in env and type(pred_name) is not bool:
            env["_fixed_tables"].add(pred_name)
        return other_pred[x]

    def box(x):
        return _join("and", (_join("or", (_join("not", [r(x, y)]), pred(y))) for y in states))
    if op == "subset":
        left = [_formula({"op": "at", "predicate": spec["left"], "state": x}, n, env) for x in states]
        right = [_formula({"op": "at", "predicate": spec["right"], "state": x}, n, env) for x in states]
        return _join("and", (_join("or", (_join("not", [a]), b)) for a, b in zip(left, right)))
    if op in {"p", "pred", "predat", "at", "pat", "predicate"}:
        return pred(_term(_pick(spec, "x", "s", "at", "state", "arg", "index"), env, n))
    if op in {"r", "rel", "relat", "edge", "relation"}:
        x, y = spec.get("args", (_pick(spec, "x", "s", "src", "source"), _pick(spec, "y", "t", "dst", "target")))
        return r(_term(x, env, n), _term(y, env, n))
    if op in {"box", "modalbox", "□"}:
        return box(_term(_pick(spec, "x", "s", "at", "state", "arg"), env, n))
    if op in {"closed", "modalclosed", "closedrp", "闭[r]p"}:
        return _join("and", (_join("or", (_join("not", [pred(x)]), box(x))) for x in states))
    if op in {"irrefl", "irreflexive"}:
        return _join("and", (_join("not", [r(x, x)]) for x in states))
    if op == "serial":
        return _join("and", (_join("or", (r(x, y) for y in states)) for x in states))
    if op in {"asymm", "asymmetric", "asymmetry"}:
        return _join("and", (_join("not", [_join("and", [r(x, y), r(y, x)])])
                            for x in states for y in range(x, n)))
    if op in {"existsp", "exists", "nonemptyp", "∃x,px", "forallp", "forall", "allp", "∀x,px"}:
        return _join("and" if op in {"forallp", "forall", "allp", "∀x,px"} else "or",
                     (pred(x) for x in states))
    if str(spec.get("op", "")) in _SCALE_CMP_MAP:
        default_sort, known_scales = _scale_context(env.get("_tables", {}))
        holds, w, _ = _eval_scale_node(spec, default_sort, known_scales,
                                       bound=env.get("_bound", frozenset()),
                                       env={**env, "_tables": env.get("_tables", {})}, n=n)
        if w and w.get("delegate"):
            raise _Reject(ir.VERDICT_UNBOUNDED_DELEGATE, "Real periphery scale obligation")
        return holds
    raise ValueError(f"unknown finite formula {op!r}")


def _truth(node, cells):
    if type(node) is bool:
        return node
    if isinstance(node, str):
        return cells[node]
    op, *args = node
    if op == "not":
        return not _truth(args[0], cells)
    if op == "and":
        return all(_truth(a, cells) for a in args)
    return any(_truth(a, cells) for a in args)


def _smt_expr(node):
    if type(node) is bool:
        return str(node).lower()
    if isinstance(node, str):
        return node
    return "(" + node[0] + " " + " ".join(map(_smt_expr, node[1:])) + ")"


def _size(p):
    value = _pick(p, "n", "n_states", "size")
    if value is not None and str(value) != "n":
        return ir.to_exact_int(value, "n")
    for key in ("P", "obs", "states"):
        if isinstance(p.get(key), (list, tuple)):
            return len(p[key])
    if isinstance(p.get("live"), (list, tuple)) and p["live"]:
        return len(_seq(p["live"][0]))
    return None


def _modal_specs(p):
    hs = p.get("premises", ())
    c = p.get("conclusion")
    if c is None or c == {}:
        c = p.get("expr", p.get("prop_expr", p.get("goal", {"op": p.get("schema", "modal")})))
        if isinstance(c, Mapping):
            c = {**{k: p[k] for k in ("x", "s", "at", "arg", "state") if k in p}, **c}
    return hs, c


def _modal_nodes(p, n, open_tables=None, fixed_tables=None):
    hs, c = _modal_specs(p)
    base_env = {**(p["env"] if isinstance(p.get("env"), Mapping) else {}), "_tables": p,
                "_systems": p.get("_systems", {}), "_bound": p.get("_bound", ())}
    if open_tables is not None:
        base_env["_open_tables"] = open_tables
    if fixed_tables is not None:
        base_env["_fixed_tables"] = fixed_tables
    return [_formula(h, n, base_env) for h in hs], _formula(c, n, base_env)


def _closed_table_pairs(node):
    if isinstance(node, (tuple, list)):
        for child in node:
            yield from _closed_table_pairs(child)
    elif isinstance(node, Mapping):
        if _op_key(node) in {"closed", "modalclosed", "closedrp"}:
            yield _modal_rel_pred_names(node)
        for key in ("body", "left", "right", "expr", "arg", "args", "premises", "conclusion"):
            if key in node:
                yield from _closed_table_pairs(node[key])
    elif _key(node) in {"closed", "modalclosed", "closedrp"}:
        yield "R", "P"


def _guarded_closed_tables(p):
    fixed = p.get("fixed_relations", ())
    for rel, pred in _closed_table_pairs(_modal_specs(p)):
        if rel in fixed or pred in fixed:
            continue
        # Fully supplied cells are checked as authored, even in a mixed formula.
        if (_modal_table(p, rel, "relations") is not None and
                (type(pred) is bool or _modal_table(p, pred, "predicates") is not None)):
            continue
        yield rel, pred


def _shield(p, n, edges, bits, stage, *, synthesizing=True):
    if n < 2:
        return ir.TAMPER_SINGLETON
    if not edges:
        return ir.TAMPER_EMPTY_REL
    if synthesizing:
        for rel, pred in _guarded_closed_tables(p):
            rel_edges = edges if rel == "R" else _edges(_modal_table(p, rel, "relations"), n)
            values = ((pred,) * n if type(pred) is bool else bits if pred == "P"
                      else _bits(_modal_table(p, pred, "predicates"), n))
            if all(values) or not any(values) or not any(s != t and values[s] for s, t in rel_edges):
                return "REJECTED_TAMPER:DEGENERATE_CLOSED_MODEL"
    return None


def _cell_map(n, edges, bits):
    cells = {f"r_{x}_{y}": (x, y) in edges for x in range(n) for y in range(n)}
    cells.update({f"p_{x}": bits[x] for x in range(n)})
    return cells


def _finite_model(n, edges, bits):
    return {"n": n, "R": [list(e) for e in sorted(edges)], "P": list(bits)}


def _fixed(p, n):
    rel = _modal_table(p, "R", "relations")
    pred = _modal_table(p, "P", "predicates")
    edges = None if rel is None else _edges(rel, n)
    bits = None if pred is None else _bits(pred, n)
    return edges, bits


def _symmetric(p):
    # Only these state-anonymous atoms are invariant under every permutation.
    # In all other cases enumerate all labels, including product coordinates.
    plain = {"schema", "kind", "id", "stratum", "carrier", "scale_sort", "n", "size", "n_states",
             "relation_variables", "predicate_variables", "fixed_relations", "premises", "conclusion",
             "goal", "law_id", "system_id", "sys_id", "bound_n", "bound_k", "smt"}
    carrier = p.get("carrier", {})
    if (set(p) - plain or set(carrier) - {"kind", "n", "size"} or
            _key(carrier.get("kind", "Fin")) != "fin"):
        return False
    hs, c = _modal_specs(p)
    atoms = {"irrefl", "irreflexive", "serial", "asymm", "asymmetric", "closed",
             "modalclosed", "exists", "forall", "existsp", "forallp", "allp", "nonemptyp"}
    for spec in (*hs, c):
        if isinstance(spec, Mapping):
            if (set(spec) - {"op", "id", "rel", "predicate"} or spec.get("rel", "R") != "R"
                    or spec.get("predicate", "P") != "P"):
                return False
            spec = spec["op"]
        if _key(spec) not in atoms:
            return False
    return True


def _relations(n, hs):
    ops = {_key(h.get("op") if isinstance(h, Mapping) else h) for h in hs
           if not isinstance(h, Mapping) or _modal_rel_pred_names(h)[0] == "R"}
    asymm = bool(ops & {"asymm", "asymmetric", "asymmetry"})
    no_loops = asymm or bool(ops & {"irrefl", "irreflexive"})
    rows = []
    for x in range(n):
        targets = [y for y in range(n) if not no_loops or x != y]
        rows.append([ys for width in range(int("serial" in ops), len(targets) + 1)
                     for ys in combinations(targets, width)])
    def extend(x, edges):
        if x == n:
            yield edges
            return
        for ys in rows[x]:
            if asymm and any((y, x) in edges for y in ys):
                continue
            yield from extend(x + 1, edges | {(x, y) for y in ys})
    yield from extend(0, set())


def _models(p, n, stage, required):
    edges, bits = _fixed(p, n)
    if bits is not None:
        predicates = [bits]
    elif n == 4 and edges is None and _symmetric(p):
        # One predicate per orbit, then every relation with those colours.
        predicates = [(False,) * (n - k) + (True,) * k for k in range(n + 1)]
    else:
        predicates = product((False, True), repeat=n)
    guarded = set(_guarded_closed_tables(p)) if (stage != "ablation" and (edges is None or bits is None)) else set()
    closed = ("R", "P") in guarded
    named_guard = bool(guarded - {("R", "P")})
    for pred in predicates:
        if closed and (all(pred) or not any(pred)):
            continue
        rels = [edges] if edges is not None else _relations(n, required)
        for rel in rels:
            if stage != "ablation" and not rel:
                continue
            if closed and not any(s != t and pred[s] for s, t in rel):
                continue
            if named_guard and _shield(p, n, rel, pred, stage):
                continue
            yield rel, pred, _cell_map(n, rel, pred)


def _modal_evidence(p, n, edges, bits, stage):
    model = _finite_model(n, edges, bits)
    kind = None
    _, c = _modal_specs(p)
    spec = c if isinstance(c, Mapping) else {"op": c}
    c_op = _op_key(spec)
    if c_op in {"closed", "modalclosed", "closedrp"}:
        rel_name, pred_name = _modal_rel_pred_names(spec)
        rel = edges if rel_name == "R" else _edges(_modal_table(p, rel_name, "relations"), n)
        pred = ((pred_name,) * n if type(pred_name) is bool else bits if pred_name == "P"
                else _bits(_modal_table(p, pred_name, "predicates"), n))
        model = {**_finite_model(n, rel, pred), "relation_name": rel_name, "predicate_name": pred_name}
        if stage == "refute":
            x, y = next((s, t) for s, t in sorted(rel) if pred[s] and not pred[t])
            model.update(x=x, y=y)
            kind = "modal_closed_refutation"
    elif (stage == "refute" and c_op in {"forall", "forallp", "allp", "∀x,px"} and "body" not in spec
          and spec.get("predicate", "P") == "P" and not all(bits)):
        cells = _cell_map(n, edges, bits)
        if all(_truth(_formula(op, n), cells) for op in ("irrefl", "serial", "asymm", "closed", "existsP")):
            model["full_cutoff"] = True
            kind = "modal_closed_refutation"
    return _found(stage, model, kind)


def _found(stage, witness, template=None):
    result = _result(ir.VERDICT_REFUTED if stage == "refute" else ir.VERDICT_WITNESS_FOUND,
                     witness=witness)
    if template and stage == "refute":
        result["template_kind"] = template
    return result


def _unknown(reason="bound_exhausted"):
    return _result(ir.VERDICT_UNDECIDED_BOUNDED, reason=reason)


def _sizes(p, bound_n):
    n = _size(p)
    if n is None:
        return range(2, min(bound_n, 4) + 1)
    if n == 1:
        raise _Reject(ir.TAMPER_SINGLETON, "singleton carrier")
    if n < 1:
        raise ValueError("empty carrier")
    return (n,) if n <= bound_n else ()


def _modal_search(p, stage, bound_n):
    hs, _ = _modal_specs(p)
    for n in _sizes(p, bound_n):
        fixed_r, fixed_p = _fixed(p, n)
        if fixed_r == set():
            return _result(ir.TAMPER_EMPTY_REL)
        if fixed_r is not None and fixed_p is not None:
            fail = _shield(p, n, fixed_r, fixed_p, stage, synthesizing=False)
            if fail:
                return _result(fail)
        open_tables = set()
        try:
            hypotheses, conclusion = _modal_nodes(p, n, open_tables)
        except _UnboundedQuantifier as exc:
            if not exc.symbolic:
                continue
            # Only a concrete model can settle a sampled witness or counterexample.
            hypotheses, conclusion = None, None
        if hypotheses is not None and not open_tables:
            if all(hypotheses) and conclusion == (stage == "witness"):
                edges = fixed_r if fixed_r is not None else {(0, 1)}
                bits = fixed_p if fixed_p is not None else (True,) + (False,) * (n - 1)
                return _modal_evidence(p, n, edges, bits, stage)
            continue
        if n > 4 and (fixed_r is None or fixed_p is None):
            continue
        for edges, bits, cells in _models(p, n, stage, hs):
            model_hs, model_c = hypotheses, conclusion
            if model_hs is None:
                try:
                    model_hs, model_c = _modal_nodes({**p, **_finite_model(n, edges, bits)}, n)
                except _UnboundedQuantifier:
                    continue
            if all(_truth(h, cells) for h in model_hs) and _truth(model_c, cells) == (stage == "witness"):
                return _modal_evidence(p, n, edges, bits, stage)
    return _unknown()


def _pair_premise_kind(spec):
    if type(spec) is bool:
        return "bool"
    if isinstance(spec, str):
        return _key(spec)
    if isinstance(spec, Mapping):
        return _key(_pick(spec, "op", "kind", "name", "id", default=""))
    raise ValueError("expected a coupled-pair premise")


def _pair_is_structural_axiom(spec):
    kind = _pair_premise_kind(spec)
    return kind in {
        "interchange", "hinterchange", "interchangem",
        "rightcancellative", "hrightcancellative", "rc",
        "dissipative", "hdissipative", "componentsdissipative",
    }


def _scale_le(a, b, sort):
    if sort == "natEqScale":
        return a == b
    return a <= b


def _pair_premise_truth(spec, step_row, p, sort, default_weights, bound):
    spec = ir.normalize_prop_ast(spec)
    literal = _bool_atom_value(spec)
    if literal is not None:
        return literal
    if isinstance(spec, Mapping):
        op = _key(_pick(spec, "op", "kind", "name", "id", default=""))
        if op == "bool":
            return ir.require_bool(spec, "value")
        if op == "not":
            return not _pair_premise_truth(spec["arg"], step_row, p, sort, default_weights, bound)
        if op in {"and", "or", "imp", "iff"}:
            args = [
                _pair_premise_truth(child, step_row, p, sort, default_weights, bound)
                for child in spec.get("args", (spec.get("left"), spec.get("right")))
            ]
            if op == "and":
                return all(args)
            if op == "or":
                return any(args)
            if op == "imp":
                return (not args[0]) or args[1]
            return args[0] == args[1]
    else:
        op = _key(spec)
    if op in {"true", "false"}:
        return op == "true"
    if op in {
        "interchange", "hinterchange", "interchangem",
        "rightcancellative", "hrightcancellative", "rc",
        "dissipative", "hdissipative", "componentsdissipative",
    }:
        return True
    if op in {"storagewithinbound", "storagelebound", "initwithinbound", "hinit", "bound"}:
        return _scale_le(step_row["storage_before"], bound, sort)
    if op in {
        "cyclicneutral", "hcyclicneutral", "weightedcyclicneutral", "hweightedcyclicneutral",
        "neutral", "drawlesupply", "weighteddrawlesupply", "neutralpair", "allowedneutral",
    }:
        if isinstance(spec, Mapping) and spec.get("unweighted") is True:
            w = [Fraction(1), Fraction(1)]
        elif isinstance(spec, Mapping) and "weights" in spec:
            w = [_number(v, sort) for v in _seq(spec["weights"])]
        else:
            w = default_weights
        d_total = sum(wi * di for wi, di in zip(w, step_row["raw_draw"]))
        s_total = sum(wi * si for wi, si in zip(w, step_row["raw_supply"]))
        return _scale_le(d_total, s_total, sort)
    raise ValueError(f"unsupported coupled-pair premise {op!r}")


def _coupled_ablation(p, hs, labels, idx, bound_n, bound_k):
    if "components" not in p or len(_seq(p["components"])) != 2 or "bound_R" not in p:
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="incomplete_pair_domain")
    sort = ir.validate_scale_sort(p.get("scale_sort", "natOrderedScale"))
    bound = _number(p["bound_R"], sort)
    weights = [_number(v, sort) for v in _seq(p.get("weights") or [1, 1])]
    if len(weights) != 2:
        raise ValueError("a pair requires two weights")
    allow = p.get("allowed") or {}
    rows = _seq(allow.get("steps", ()))
    guard = allow.get("guard", "all")
    if guard not in {"all", "draw_le_supply", "neutral", "none"}:
        raise ValueError("unknown pair guard")
    if guard == "none":
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="no_admitted_step")

    systems = []
    for side, comp in enumerate(p["components"]):
        if "out" in comp:
            sys_info, _ = _component(comp, (), side, sort)
        else:
            sys_info, _ = _component(comp, rows, side, sort)
        systems.append(sys_info)
    dims = [c["n"] for c in systems]
    if dims == [1, 1]:
        return _result(ir.TAMPER_SINGLETON)
    if max(dims) > bound_n:
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="component_exceeds_bound")

    explicit_allowed: set[tuple[tuple[int, int], tuple[int, int]]] = set()
    explicit_forbidden: set[tuple[tuple[int, int], tuple[int, int]]] = set()
    for row in rows:
        before = tuple(_vector(row["before"], dims, "before"))
        if "action" in row:
            action = tuple(_vector(row["action"], [c["n_inputs"] for c in systems], "action"))
        else:
            action = None
        flag = ir.require_bool(row, "allowed", True)
        if action is not None:
            key = (before, action)
            (explicit_allowed if flag else explicit_forbidden).add(key)

    edges = [set(c["step"]) for c in systems]
    candidate_steps = []
    seen_steps: set[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = set()

    def _build_entry(s1, a1, t1, s2, a2, t2):
        before = [s1, s2]
        after = [t1, t2]
        action = [a1, a2]
        raw_draw = [
            systems[0]["draw"][a1][systems[0]["out"][s1][a1]],
            systems[1]["draw"][a2][systems[1]["out"][s2][a2]],
        ]
        raw_supply = [
            systems[0]["supply"][a1][systems[0]["out"][s1][a1]],
            systems[1]["supply"][a2][systems[1]["out"][s2][a2]],
        ]
        start = weights[0] * systems[0]["storage"][s1] + weights[1] * systems[1]["storage"][s2]
        end = weights[0] * systems[0]["storage"][t1] + weights[1] * systems[1]["storage"][t2]
        net_draw = weights[0] * raw_draw[0] + weights[1] * raw_draw[1]
        net_supply = weights[0] * raw_supply[0] + weights[1] * raw_supply[1]
        return {
            "before": before,
            "after": after,
            "action": action,
            "storage_before": start,
            "storage_after": end,
            "draw": net_draw,
            "supply": net_supply,
            "raw_draw": raw_draw,
            "raw_supply": raw_supply,
        }

    # Order explicit rows first (without filtering by the ablated guard), then remaining D1.step x D2.step
    for (s1, a1, t1), (s2, a2, t2) in product(sorted(edges[0]), sorted(edges[1])):
        pair_key = ((s1, s2), (a1, a2))
        if pair_key in explicit_forbidden:
            continue
        if allow.get("explicit_only") is True and explicit_allowed and pair_key not in explicit_allowed:
            continue
        step_key = ((s1, s2), (a1, a2), (t1, t2))
        if step_key not in seen_steps:
            seen_steps.add(step_key)
            entry = _build_entry(s1, a1, t1, s2, a2, t2)
            entry["_priority"] = 0 if pair_key in explicit_allowed else 1
            candidate_steps.append(entry)

    candidate_steps.sort(key=lambda item: (item["_priority"], item["before"], item["action"], item["after"]))
    if not candidate_steps:
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="no_admitted_step")

    goal_raw = p.get("conclusion") or p.get("goal", "storage_within_bound")
    if isinstance(goal_raw, Mapping):
        goal_raw = _pick(goal_raw, "op", "kind", "name", default="storage_within_bound")
    goal = _key(goal_raw)
    if goal not in {"neutral", "neutrality", "neutralandbounded", "storagewithinbound", "closedstoragebound"}:
        raise ValueError("unknown coupled pair conclusion")

    def _conc_holds(entry):
        bounded_ok = (not _scale_le(entry["storage_before"], bound, sort)) or _scale_le(
            entry["storage_after"], bound, sort
        )
        neutral_ok = _scale_le(entry["draw"], entry["supply"], sort)
        if goal in {"neutral", "neutrality"}:
            return neutral_ok
        if goal in {"storagewithinbound", "closedstoragebound"}:
            return bounded_ok
        return bounded_ok and neutral_ok

    def _witness_payload(entry):
        return {
            "D1": systems[0],
            "D2": systems[1],
            "weights": weights,
            "bound_R": bound,
            "before": entry["before"],
            "after": entry["after"],
            "action": entry["action"],
            "storage_before": entry["storage_before"],
            "storage_after": entry["storage_after"],
            "draw": entry["draw"],
            "supply": entry["supply"],
            "Allow": [[entry["before"], entry["action"]]],
            "scale_sort": sort,
        }

    positive = None
    full_bad = weakened_bad = False
    for entry in candidate_steps:
        kept_ok = all(
            _pair_premise_truth(h, entry, p, sort, weights, bound)
            for i, h in enumerate(hs)
            if i != idx
        )
        if not kept_ok:
            continue
        retained = _pair_premise_truth(hs[idx], entry, p, sort, weights, bound)
        conc_ok = _conc_holds(entry)
        if conc_ok:
            if retained and positive is None:
                positive = _witness_payload(entry)
        else:
            weakened_bad = True
            if not retained:
                return _result(
                    ir.ABLATION_ESSENTIAL,
                    premise=labels[idx],
                    witness=_witness_payload(entry),
                )
            full_bad = True

    if (
        not _pair_is_structural_axiom(hs[idx])
        and positive is not None
        and not full_bad
        and not weakened_bad
    ):
        return _result(
            ir.ABLATION_REDUNDANT,
            premise=labels[idx],
            witness=positive,
            bound_n=bound_n,
            bound_k=bound_k,
        )
    return _result(ir.ABLATION_UNDECIDED, premise=labels[idx])


def ablation_report(problem, bound_n=4, bound_k=8):
    p = _problem(problem) if isinstance(problem, PrcBundle) else problem
    hs, _ = _modal_specs(p)
    which = _pick(p, "ablate", "ablate_premise", "drop", "premise_id", "remove", "premise_index")
    labels = [h.get("id", f"H{i+1}") if isinstance(h, Mapping) else f"H{i+1}" for i, h in enumerate(hs)]
    idx = labels.index(which) if which in labels else _index(which, len(hs))
    if _size(p) == 0:
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="empty_domain")
    if _key(p.get("schema")) in {"coupledpair", "weightedcoupledpair"} or ("components" in p and "bound_R" in p):
        return _coupled_ablation(p, hs, labels, idx, bound_n, bound_k)
    if "val_obj" in p:
        sig, facts = _standpoint_tables(p)
        if min(len(sig), len(sig[0])) < 1 or max(len(sig), len(sig[0])) > bound_n:
            return _result(ir.ABLATION_UNDECIDED, premise=labels[idx])
        truth = [_fact(h, facts) for h in hs]
        c = _fact(p.get("conclusion") or "Unrestricted", facts)
        model = {k: p[k] for k in ("val_obj", "center", "rel", "boundaries", "time_lt") if k in p}
        if all(truth) and c:
            return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], witness=model,
                           reason="single_model_only")
        if not truth[idx] and not c and all(v for i, v in enumerate(truth) if i != idx):
            return _result(ir.ABLATION_ESSENTIAL, premise=labels[idx], witness=model)
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx])
    if p.get("schema", "modal") not in _MODAL_KINDS:
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="no_exhaustive_domain")
    positive = None
    full_bad = weakened_bad = False
    complete = _size(p) is not None and bound_n <= 4
    for n in _sizes(p, bound_n):
        fixed_r, fixed_p = _fixed(p, n)
        if fixed_r == set():
            return _result(ir.TAMPER_EMPTY_REL)
        open_tables = set()
        fixed_tables = set()
        try:
            hypotheses, conclusion = _modal_nodes(p, n, open_tables, fixed_tables)
        except _UnboundedQuantifier:
            complete = False
            continue
        others = [h for i, h in enumerate(hs) if i != idx]
        if n > 4 and (fixed_r is None or fixed_p is None) and (open_tables or not fixed_tables):
            complete = False
            continue
        if not open_tables:
            edges = fixed_r if fixed_r is not None else {(0, 1)} if n >= 2 else set()
            bits = fixed_p if fixed_p is not None else (True,) + (False,) * (n - 1)
            models = [(edges, bits, _cell_map(n, edges, bits))]
        else:
            models = _models(p, n, "ablation", others)
        for edges, bits, cells in models:
            if not all(_truth(h, cells) for i, h in enumerate(hypotheses) if i != idx):
                continue
            retained = _truth(hypotheses[idx], cells)
            if _truth(conclusion, cells):
                if retained and (edges or fixed_r is None) and positive is None:
                    positive = _finite_model(n, edges, bits)
            else:
                weakened_bad = True
                if not retained:
                    return _result(ir.ABLATION_ESSENTIAL, premise=labels[idx],
                                   witness=_finite_model(n, edges, bits))
                full_bad = True
    if _size(p) is None and bound_n > 4:
        complete = False
    if complete and positive and not full_bad and not weakened_bad:
        return _result(ir.ABLATION_REDUNDANT, premise=labels[idx], witness=positive,
                       bound_n=bound_n, bound_k=bound_k)
    return _result(ir.ABLATION_UNDECIDED, premise=labels[idx])


def _reachable(adj, starts):
    parents = {s: None for s in starts}
    queue = deque(parents)
    while queue:
        s = queue.popleft()
        for a, t in adj[s]:
            if t not in parents:
                parents[t] = (s, a)
                queue.append(t)
    return parents


def _path(parents, end):
    trace = []
    while parents[end] is not None:
        s, a = parents[end]
        trace.append([s, a, end])
        end = s
    return trace[::-1]


def _scc(adj):
    """Iterative Tarjan traversal, including isolated states."""
    index, low = {}, {}
    stack, active = [], set()
    for root in range(len(adj)):
        if root in index:
            continue
        frames = [(root, iter(adj[root]))]
        index[root] = low[root] = len(index)
        stack.append(root)
        active.add(root)
        while frames:
            s, edges = frames[-1]
            item = next(edges, None)
            if item is None:
                frames.pop()
                if frames:
                    parent = frames[-1][0]
                    low[parent] = min(low[parent], low[s])
                if low[s] == index[s]:
                    part = set()
                    while s not in part:
                        t = stack.pop()
                        active.remove(t)
                        part.add(t)
                    yield part
                continue
            _, t = item
            if t in active:
                low[s] = min(low[s], index[t])
            elif t not in index:
                index[t] = low[t] = len(index)
                stack.append(t)
                active.add(t)
                frames.append((t, iter(adj[t])))


def _lasso(adj, start, within=None, parts=None):
    parents = _reachable(adj, [start])
    cyclic = {}
    for part in _scc(adj) if parts is None else parts:
        if within is not None and not part.issubset(within):
            continue
        if len(part) > 1 or any(t == s for s in part for _, t in adj[s]):
            cyclic.update((s, part) for s in part)
    for s in parents:
        if s not in cyclic:
            continue
        a, t = next((a, t) for a, t in adj[s] if t in cyclic[s])
        # A simple return path stays inside the same component.
        return {"u": _path(parents, s), "v": [[s, a, t], *_path(_reachable(adj, [t]), s)]}
    return None


def _step(row, n, actions, labels=()):
    if isinstance(row, Mapping):
        s, a, t = (_pick(row, "s", "src", "from"), _pick(row, "a", "action", default=0),
                   _pick(row, "t", "dst", "to"))
    elif len(_seq(row)) == 2:
        s, t = row
        a = 0
    else:
        s, a, t = row
    if isinstance(a, str) and a in labels:
        a = labels.index(a)
    a = ir.to_exact_int(a, "action")
    if a < 0 or (actions is not None and a >= actions):
        raise _Reject(ir.TAMPER_BOUNDS, "action outside its carrier")
    return _index(s, n), a, _index(t, n)


def _graph(p):
    n = _size(p)
    if n is None or n <= 0:
        raise ValueError("graph requires a nonempty state carrier")
    if n == 1:
        raise _Reject(ir.TAMPER_SINGLETON, "singleton graph")
    s0 = _index(_pick(p, "s0", "initial_state", "initial", default=0), n)
    actions = _pick(p, "n_actions", "action_count")
    actions = None if actions is None else ir.to_exact_int(actions, "actions")
    labels = p.get("action_labels", ())
    if len(set(labels)) != len(labels) or actions is not None and labels and len(labels) != actions:
        raise ValueError("inconsistent action carrier")
    if labels:
        actions = len(labels)
    values = _pick(p, "steps", "step", "edges", "relation", "R")
    if isinstance(values, str):
        values = p.get("relations", {})[values]
    steps = sorted({_step(row, n, actions, labels) for row in _seq(values)})
    adj = [[] for _ in range(n)]
    back = [[] for _ in range(n)]
    for s, a, t in steps:
        adj[s].append((a, t))
        back[t].append((a, s))
    return n, s0, steps, adj, back


def _targets(p, n):
    values = p.get("targets")
    if values is None:
        values = [p["g"]]
    groups = [_members(v, n) for v in _seq(values)]
    if not groups:
        raise ValueError("empty target family")
    return groups


def verify_trap_witness(problem, witness=None):
    """Replay a labeled path against the original graph and every action."""
    p = _problem(problem) if isinstance(problem, PrcBundle) else problem
    w = witness if witness is not None else p.get("witness", p)
    n, s0, steps, adj, _ = _graph(p)
    edge_set = set(steps)
    trap = _members(_pick(w, "Trap", "trap"), n)
    if any(s in trap and t not in trap for s, _, t in steps):
        return _result(ir.TAMPER_TRAP_ESCAPE)
    gs = _targets(p, n)
    g = _members(w["g"], n) if "g" in w else gs[_index(w.get("target_index", 0), len(gs))]
    if g not in gs or g & trap:
        return _result("REJECTED_TAMPER:TRAP_TARGET")
    trace = _seq(_pick(w, "u", "trace"))
    if trace and type(trace[0]) is int:
        if trace[0] != s0:
            return _result("REJECTED_TAMPER:TRACE_START")
        actions = w.get("actions", [0] * (len(trace) - 1))
        if len(actions) != len(trace) - 1:
            return _result("REJECTED_TAMPER:TRACE_ACTIONS")
        trace = [[s, 0 if a == p.get("action") else a, t] for s, a, t in zip(trace, actions, trace[1:])]
    s = s0
    for row in trace:
        edge = _step(row, n, p.get("n_actions"), p.get("action_labels", ()))
        if edge[0] != s or edge not in edge_set:
            return _result("REJECTED_TAMPER:TRACE_STEP")
        s = edge[2]
    if s != _index(w.get("s_trap", s), n) or s not in trap:
        return _result("REJECTED_TAMPER:TRAP_ENTRY")
    reachable = _reachable(adj, [s0])
    if not any(x != y and x in reachable for x, _, y in steps):
        return _result("REJECTED_TAMPER:DEGENERATE_GRAPH")
    return _result(ir.VERDICT_VERIFIED_WITNESS)


def _adjacency(n, steps):
    adj = [[] for _ in range(n)]
    for s, a, t in steps:
        adj[s].append((a, t))
    return adj


def _graph_check(p, stage, lasso_only=False):
    n, s0, steps, adj, _ = _graph(p)
    parents = _reachable(adj, [s0])
    if not steps and stage == "witness":
        return _result(ir.TAMPER_EMPTY_REL)
    if not any(s != t and s in parents for s, _, t in steps):
        return _unknown("no_reachable_change")
    base = {"n": n, "s0": s0, "steps": steps, "n_actions": max((a for _, a, _ in steps), default=0) + 1}
    if p.get("action_labels"):
        base["action_labels"] = p["action_labels"]
        base["n_actions"] = len(p["action_labels"])
    elif p.get("n_actions") is not None:
        base["n_actions"] = p["n_actions"]
    if lasso_only:
        lasso = _lasso(adj, s0)
        return _decision(stage, lasso is not None, {**base, **(lasso or {})})
    groups = _targets(p, n)
    parts = list(_scc(adj))
    component = {s: i for i, part in enumerate(parts) for s in part}
    pred = [set() for _ in parts]
    for s, _, t in steps:
        if component[s] != component[t]:
            pred[component[t]].add((0, component[s]))
    for i, target in enumerate(groups):
        reached_parts = _reachable(pred, {component[s] for s in target})
        can_reach = {s for k in reached_parts for s in parts[k]}
        preferred = _members(p["trap"], n) if "trap" in p else set()
        entry = next((s for s in parents if s in preferred and s not in can_reach), None)
        if entry is None:
            entry = next((s for s in parents if s not in can_reach), None)
        if entry is None:
            continue
        if stage == "witness":
            return _unknown()
        # All successors of an unreachable-from-goal candidate in the
        # reverse search are likewise outside that search.
        trap = sorted(_reachable(adj, [entry]))
        w = {**base, "g": sorted(target), "targets": [sorted(g) for g in groups],
             "Trap": trap, "trap": trap, "s_trap": entry, "target_index": i,
             "u": _path(parents, entry), "lasso": _lasso(adj, s0, set(trap), parts)}
        w["path_states"] = [s0, *(t for _, _, t in w["u"])]
        w["path_actions"] = [a for _, a, _ in w["u"]]
        checked = verify_trap_witness(p, w)
        if checked["verdict"] != ir.VERDICT_VERIFIED_WITNESS:
            return checked
        return _found(stage, w, "open_future_trap_refutation")
    return _decision(stage, True, {**base, "targets": [sorted(g) for g in groups]})


def _decision(stage, holds, data, template=None):
    return _found(stage, data, template) if holds == (stage == "witness") else _unknown()


def _profiles(p, stage, kind):
    if kind == "summary":
        _, goal = _modal_specs(p)
        if isinstance(goal, Mapping):
            indices = goal.get("indices", ())
            p = dict(p)
            for slot, key, i in (("live", "live", 0), ("summary", "obs", 1)):
                ref = goal.get(slot, indices[i] if i < len(indices) else None)
                if ref is not None:
                    if not isinstance(ref, str) or ref not in p:
                        raise ValueError(f"Unknown {slot} table {ref!r}")
                    p[key] = p[ref]
    live = _table(p["live"], _size(p)) if "live" in p else None
    if kind in {"quotient", "cross"}:
        pred = _pick(p, "P", "way", "dao", "«道»")
        if pred is None and kind == "cross" and live:
            rows = live
        else:
            rows = [_bits(pred, len(_seq(p["obs"])))]
    elif live:
        rows = live
    else:
        raise ValueError("missing context table")
    n = len(rows[0])
    if _size(p) is not None and _size(p) != n:
        raise ValueError("profile width differs from state carrier")
    if n == 1:
        return _result(ir.TAMPER_SINGLETON)
    w = {"n": n, "live": rows}
    if kind == "ctx":
        x, y = _index(p["x"], n), _index(p["y"], n)
        return _decision(stage, all(row[x] == row[y] for row in rows), {**w, "x": x, "y": y})
    if kind in {"quotient", "summary", "cross"}:
        obs = _seq(_pick(p, "obs", "summary", "q"))
        if len(obs) != n:
            raise ValueError("incomplete observation table")
        w["obs"] = obs
        fibers = {(x, y) for x, y in product(range(n), repeat=2) if _identical(obs[x], obs[y])}
        rel_name = p.get("goal", {}).get("rel", "Agree") if isinstance(p.get("goal"), Mapping) else "Agree"
        if rel_name in p and _edges(_modal_table(p, rel_name, "relations"), n) != fibers:
            raise ValueError("observation relation differs from its fibers")
        if p.get("n_obs") is not None:
            for value in obs:
                if type(value) is not int:
                    raise ValueError("Observation indices must be integers")
                _index(value, p["n_obs"])
        split = None
        for row in rows:
            positives = [_index(p["u1"], n)] if "u1" in p else range(n)
            negatives = [_index(p["u2"], n)] if "u2" in p else range(n)
            split = next(((x, y, row) for x, y in product(positives, negatives)
                          if (x, y) in fibers and row[x] and not row[y]), None)
            if split:
                break
        # A named pair is evidence to replay, never a restriction on the
        # universally quantified property being checked.
        holds = all(row[x] == row[y] for x, y in fibers for row in rows)
        cert = _bits(p["C"], n) if "C" in p else tuple(True for _ in range(n))
        closed = all(not cert[x] or cert[y] for x, y in fibers)
        if p.get("premises") or p.get("conclusion") not in (None, {}, ()):
            data = {**p, "Agree": sorted(fibers)}
            cells = _cell_map(n, fibers, _bits(p["P"], n) if "P" in p else rows[0])
            if not all(_truth(_formula(h, n, {"_tables": data}), cells) for h in p.get("premises", ())):
                return _unknown("premise_false")
            conclusion = p.get("conclusion")
            if conclusion not in (None, {}, ()):
                op = _key(conclusion.get("op")) if isinstance(conclusion, Mapping) else ""
                if op not in {"quotientblindness", "exactsummary", "observationfidelity"}:
                    holds = _truth(_formula(conclusion, n, {"_tables": data}), cells)
        if kind == "summary":
            return _decision(stage, holds, {**w, "split": split})
        if not holds and split and closed:
            x, y, row = split
            w.update(u1=x, u2=y, P=row, R=sorted(fibers), Agree=sorted(fibers), C=cert,
                     mode="quotient_blindness")
            return _decision(stage, False, w, "modal_closed_refutation")
        if not holds and not split:
            return _unknown("missing_separating_pair")
        return _decision(stage, holds, w)
    # Nested column profiles admit a rank by cardinality. A crossed pair
    # rules out every total preorder without enumerating all rank functions.
    dimension = p.get("contexts", {})
    if isinstance(dimension, Mapping) and "n" in dimension and dimension["n"] != len(rows):
        raise ValueError("incomplete context carrier")
    ranks = p.get("J")
    if isinstance(ranks, Mapping) and ranks.get("quantifier") == "forall":
        ranks = None
    j = [sum(row[x] for row in rows) for x in range(n)]
    if "le" in p:
        rel = _edges(p["le"], n)
        inferred = [sum((y, x) in rel for y in range(n)) for x in range(n)]
        if any(((x, y) in rel) != (inferred[x] <= inferred[y]) for x, y in product(range(n), repeat=2)):
            raise ValueError("supplied comparison is not a total preorder")
        if ranks is None:
            ranks = [sorted(set(inferred)).index(v) for v in inferred]
        w["le"] = sorted(rel)
    if ranks is None:
        order = {v: i for i, v in enumerate(sorted(set(j)))}
        j = [order[v] for v in j]
    else:
        if len(_seq(ranks)) != n:
            raise ValueError("incomplete J")
        j = [_index(v, n) for v in ranks]
    if "le" in p and any(((x, y) in rel) != (j[x] <= j[y]) for x, y in product(range(n), repeat=2)):
        raise ValueError("rank table differs from supplied comparison")
    for x, y in product(range(n), repeat=2):
        if j[x] > j[y]:
            continue
        c = next((i for i, row in enumerate(rows) if row[x] and not row[y]), None)
        if c is not None:
            d = next((i for i, row in enumerate(rows) if row[y] and not row[x]), None)
            w.update(a=x, b=y, c=c, d=d, n_contexts=len(rows))
            if ranks is not None:
                w["J"] = j
            return _decision(stage, False, w, "anti_ranking_refutation" if d is not None else None)
    w["J"] = j
    return _decision(stage, True, w)


def _gfp(p, stage):
    n = _size(p)
    if n is None or n <= 0:
        raise ValueError("Gfp requires a carrier")
    top = (1 << n) - 1
    if "F" in p:
        table = _seq(p["F"])
        if len(table) != top + 1:
            raise ValueError("incomplete powerset operator table")
        images = [(_index(row, top + 1) if type(row) is int else
                   sum(1 << x for x in _members(row, n))) for row in table]
        if any(images[m] & ~images[m | (1 << x)] for m in range(top + 1) for x in range(n)):
            return _result(ir.VERDICT_UNBOUNDED_DELEGATE)
        advance = images.__getitem__
    else:
        pred = _bits(p["P"], n)
        edges = _edges(p["R"], n)
        successors = [0] * n
        for x, y in edges:
            successors[x] |= 1 << y
        def advance(mask):
            return sum(1 << x for x in range(n) if pred[x] and not successors[x] & ~mask)
    mask = top
    rounds = 0
    for _ in range(n):
        image = advance(mask)
        if image == mask:
            break
        mask = image
        rounds += 1
    gfp = [x for x in range(n) if mask & (1 << x)]
    conclusion = p.get("conclusion")
    op = _op_key(conclusion) if isinstance(conclusion, Mapping) else _key(conclusion)
    if conclusion not in (None, {}, ()) and op not in {"gfp", "finitegfp", "modalgfp"}:
        tables = {**p, "gfp": [bool(mask & (1 << x)) for x in range(n)]}
        env = {**p.get("env", {}), "_tables": tables, "_systems": p.get("_systems", {}), "_bound": p.get("_bound", ())}
        holds = _formula(conclusion, n, env)
        if type(holds) is not bool:
            return _unknown("open_conclusion")
    elif "expected_set" in p:
        holds = set(gfp) == _members(p["expected_set"], n)
    else:
        holds = _index(_pick(p, "x", "arg", "s0", default=0), n) in gfp
    return _decision(stage, holds, {"n": n, "gfp": gfp, "iterations": rounds})


def _number(value, sort):
    if type(value) is float:
        raise ValueError("use exact numeric input")
    x = ir.to_nonneg_frac(value, "quantity")
    if sort in {"natOrderedScale", "natEqScale"} and x.denominator != 1:
        raise ValueError("nonintegral Nat")
    return x


def _clock_values(p):
    keys = _CLOCK_KEYS
    data = _pick(p, "clocks", "clock", "C", default=p)
    if isinstance(data, Mapping):
        vals = [_pick(data, k, "tau_" + k, "τ_" + k) for k in keys]
    else:
        vals = _seq(data)
    if len(vals) != 5:
        raise ValueError("expected five clocks")
    sort = ir.validate_scale_sort(p.get("scale_sort", "exactRational"))
    return sort, [_number(v, sort) for v in vals]


def _clock_goal(p):
    conc = p.get("conclusion")
    if not p.get("_use_query_clock_goal") and conc not in (None, {}, ()):
        return conc
    return p.get("goal", "exists_escape")


def _clocks(p, stage):
    sort, clocks = _clock_values(p)
    early = clocks[0] + clocks[1] < min(clocks[2:])
    if stage == "witness" and min(clocks[2:]) <= 0:
        return _unknown("empty_escape_window")
    factor = lcm(*(v.denominator for v in clocks))
    w = {**dict(zip(_CLOCK_KEYS, clocks)), "clocks": clocks, "scale_sort": sort,
         "scale_factor": factor, "nat_clocks": [int(v * factor) for v in clocks]}
    facts = {"existsescape": early, "windowopen": early, "competingclocks": early}
    if not _premises(p, facts):
        return _unknown("premise_false")
    holds = _fact(_clock_goal(p), facts)
    return _decision(stage, holds, w, None if early else "competing_clocks_refutation")


def _param(p, stage):
    if stage not in {"refute", "check_claim"}:
        return _result(ir.COMPILE_ERR_SMUGGLE)
    default_sort, _ = _scale_context(p)
    unary = p.get("target_arity") == 1 or str(p.get("theorem", "")).endswith("cannot_entail")
    if _pick(p, "law", "law_table") is None:
        nd, nv = (ir.to_exact_int(p[k], k) for k in ("n_d", "n_v"))
        if nv == 1:
            return _result(ir.TAMPER_SINGLETON)
        if min(nd, nv) <= 0:
            return _result(ir.COMPILE_ERR_SMUGGLE)
        law = [[all(_comparison(h, d, v, default_sort=default_sort) for h in p["premises"])
                for v in range(nv)] for d in range(nd)]
        target = [[_comparison(p["conclusion"], d, v, default_sort=default_sort) for v in range(nv)] for d in range(nd)]
    else:
        law = _table(_pick(p, "law", "law_table"))
        raw_target = _pick(p, "Target", "target", "target_table")
        if isinstance(raw_target, (list, tuple)) and raw_target and not isinstance(raw_target[0], (list, tuple)):
            target_row = _bits(raw_target, len(law[0]))
            target = [target_row for _ in range(len(law))]
            unary = True
        else:
            target = _table(raw_target, len(law[0]))
        if len(law) != len(target):
            raise ValueError("Parameter tables have different dynamics")
        # A certificate table is evidence for the submitted formulas at every cell.
        for d, row in enumerate(law):
            for v, cell in enumerate(row):
                if p.get("premises") and cell != all(_comparison(h, d, v, default_sort=default_sort) for h in p["premises"]):
                    raise ValueError("Certificate law table differs from authored premises")
                if p.get("conclusion") not in (None, {}) and target[d][v] != _comparison(p["conclusion"], d, v, default_sort=default_sort):
                    raise ValueError("Certificate target table differs from authored conclusion")
    if unary and len({tuple(row) for row in target}) > 1:
        unary = False
    if len(law[0]) == 1:
        return _result(ir.TAMPER_SINGLETON)
    if not all(len(set(row)) == 1 for row in law):
        return _result(ir.COMPILE_ERR_SMUGGLE)
    ds = [_index(p["d"], len(law))] if "d" in p else range(len(law))
    vs = [_index(p["v"], len(law[0]))] if "v" in p else range(len(law[0]))
    v0s = [_index(p["v0"], len(law[0]))] if "v0" in p else range(len(law[0]))
    for d, v, v0 in product(ds, vs, v0s):
        if law[d][v] and not target[d][v0]:
            w = {
                "n_d": len(law),
                "n_v": len(law[0]),
                "d": d,
                "v": v,
                "v0": v0,
                "law": law,
                "Target": list(target[0]) if unary else target,
            }
            if unary:
                w["target_arity"] = 1
                w["theorem"] = "ParamIndep.cannot_entail"
            return _found(stage, w, "firewall2_cannot_entail")
    return _result(ir.COMPILE_ERR_SMUGGLE)


def _fact(spec, facts):
    spec = ir.normalize_prop_ast(spec)
    literal = _bool_atom_value(spec)
    if literal is not None:
        return literal
    if isinstance(spec, str):
        op = _key(spec)
    else:
        op = _key(spec["op"])
        if op == "bool":
            return ir.require_bool(spec, "value")
        if op == "preimp":
            pre = all(_fact(a, facts) for a in _seq(spec["premises"]))
            return not pre or _fact(spec["conclusion"], facts)
        if op == "not":
            return not _fact(spec["arg"], facts)
        if op in {"and", "or", "iff", "imp"}:
            args = [_fact(a, facts) for a in spec.get("args", (spec.get("left"), spec.get("right")))]
            if op == "and":
                return all(args)
            if op == "or":
                return any(args)
            a, b = args
            return a == b if op == "iff" else not a or b
    if op in {"true", "false"}:
        return op == "true"
    return facts[op]


def _premises(p, facts):
    return all(_fact(spec, facts) for spec in p.get("premises", ()))


def _comparison(spec, d, v, default_sort=None):
    spec = ir.normalize_prop_ast(spec)
    literal = _bool_atom_value(spec)
    if literal is not None:
        return literal
    op = _key(spec["op"])
    if op == "bool":
        return ir.require_bool(spec, "value")
    if op in {"true", "false"}:
        return op == "true"
    if op in {"imp", "iff"}:
        left, right = (_comparison(spec[k], d, v, default_sort=default_sort) for k in ("left", "right"))
        return left == right if op == "iff" else not left or right
    if op in {"and", "or"}:
        vals = [_comparison(h, d, v, default_sort=default_sort) for h in spec.get("args", (spec.get("left"), spec.get("right")))]
        return all(vals) if op == "and" else any(vals)
    if op == "not":
        return not _comparison(spec["arg"], d, v, default_sort=default_sort)
    def value(x):
        x = _unwrap_term_value(x)
        return {"d": d, "v": v}[x] if x in ("d", "v") else ir.to_exact_int(x, "operand")
    x, y = value(spec["left"]), value(spec["right"])
    sort = ir.validate_scale_sort(ir.resolve_node_scale(spec) or default_sort or "natOrderedScale")
    return x != y if op == "ne" else _scale_cmp_eval(x, y, op, sort)


def _standpoint_tables(p):
    sig = _table(p["val_obj"], p.get("n_world"))
    m, n = len(sig), len(sig[0])
    if p.get("n_positions", m) != m or ir.to_exact_int(p.get("time_lt", 1), "time_lt") < 1:
        raise ValueError("empty horizon or inconsistent standpoint carrier")
    invariant = all(row == sig[0] for row in sig)
    facts = {"standpointinvariant": invariant, "unrestricted": all(all(row) for row in sig)}
    if "center" in p and "rel" in p:
        center = _seq(p["center"])
        if len(center) != m:
            raise ValueError("incomplete center table")
        adj = _adjacency(n, [(s, 0, t) for s, t in _edges(p["rel"], n)])
        regions = [_reachable(adj, [_index(c, n)]) for c in center]
        facts["coverage"] = len(set().union(*regions)) == n
        facts["subtrue"] = all(all(row[g] for g in region) for row, region in zip(sig, regions))
    elif "boundaries" in p:
        regions = [[_members(r, n) for r in group] for group in p["boundaries"]]
        if len(regions) != m:
            raise ValueError("incomplete boundary family")
        facts["subtrue"] = all(any(all(row[g] for g in r) for r in group)
                               for row, group in zip(sig, regions))
    return sig, facts


def _standpoint(p, stage):
    sig, facts = _standpoint_tables(p)
    if not _premises(p, facts):
        return _unknown("premise_false")
    c = p.get("conclusion") or p.get("goal", "Unrestricted")
    return _decision(stage, _fact(c, facts), {"val_obj": sig, **facts})


_UNSET = object()


def _find_forged_certification(obj: Any) -> Any:
    if isinstance(obj, Mapping):
        if "overall_certification" in obj and obj["overall_certification"] != ANTI_GREEN_LIGHT_CERTIFICATION:
            return obj["overall_certification"]
        for value in obj.values():
            found = _find_forged_certification(value)
            if found is not _UNSET:
                return found
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            found = _find_forged_certification(item)
            if found is not _UNSET:
                return found
    return _UNSET


def _check_bundle_certification_tamper(bundle: PrcBundle) -> Any:
    containers: list[Any] = [bundle.raw, bundle.query, bundle.metadata]
    for decl in bundle.declarations:
        containers.append(decl.raw)
        if isinstance(decl, RunMonitorDecl):
            containers.extend((decl.monitor_spec, decl.trajectory, decl.twin_trajectory))
    for container in containers:
        found = _find_forged_certification(container)
        if found is not _UNSET:
            return found
    return _UNSET


def _monitor_result(verdict: str, **fields: Any) -> dict[str, Any]:
    return {"verdict": verdict, "exit_code": ir.verdict_exit_code(verdict), **fields}


_ARCH_NAMESPACE = "Becoming.PremiseRecognition."
ARCH_PROOF_MAP = {
    "archEnforced_slack_handoff": "SlackSafeHandoff",
    _ARCH_NAMESPACE + "archEnforced_slack_handoff": "SlackSafeHandoff",
}


def _declared_premises(bundle, run, system):
    names = set(run.declared_premises)
    targets = {d.id for d in bundle.declarations if isinstance(d, ir.ClaimDecl) and d.monitor_id == run.id}
    for source in (bundle.query, run.raw, run.monitor_spec):
        targets.update(source[k] for k in ("law_id", "claim_id", "target_law_id", "target_claim_id")
                       if source.get(k))
    targets.update(run.imports)
    laws = [d for d in bundle.declarations if isinstance(d, ir.LawDecl)]
    if not targets and len(laws) == 1:
        targets.add(laws[0].id)
    if system:
        targets.add(system.id)
    for target in targets:
        decl = bundle.by_id.get(target)
        if decl is None:
            raise ValueError(f"Unknown premise source {target!r}")
        for premise in (*decl.raw.get("declared_premises", ()), *decl.raw.get("premises", ())):
            if isinstance(premise, Mapping):
                premise = premise.get("id") or premise.get("premise_id") or premise.get("name") or premise.get("op")
            if not isinstance(premise, str) or not premise:
                raise ValueError("A monitored premise requires an ID")
            names.add(premise)
    return names


def _observe(mapping, state):
    if mapping == "identity":
        return state
    if isinstance(mapping, (list, tuple)):
        return mapping[_index(state, len(mapping))]
    if isinstance(mapping, dict):
        if "field" in mapping:
            return state[mapping["field"]]
        if "fields" in mapping:
            return {k: state[k] for k in mapping["fields"]}
        return mapping[str(state)]
    raise ValueError("Expected an observation table or projection")


def _token(value):
    # Keep JSON booleans distinct from 0 and 1 in observation tables.
    if isinstance(value, dict):
        return ("object", tuple((k, _token(v)) for k, v in sorted(value.items())))
    if isinstance(value, list):
        return ("array", tuple(map(_token, value)))
    return ("boolean" if isinstance(value, bool) else "value", value)


def _observations(rows, mapping):
    result = []
    for t, row in enumerate(rows):
        if ir.to_exact_int(row.get("t", t), "t") != t:
            raise ValueError("Trace times must start at zero and be consecutive")
        if "state" in row or "reserve" in row:
            state = row["state"] if "state" in row else row["reserve"]
            obs = _observe(mapping, state)
            if "obs" in row and _token(obs) != _token(row["obs"]):
                raise ValueError("Recorded observation disagrees with the observation map")
        elif "obs" in row:
            obs = row["obs"]
            image = None
            if isinstance(mapping, list):
                image = mapping
            elif isinstance(mapping, dict) and not {"field", "fields"} & mapping.keys():
                image = mapping.values()
            if image is not None and not any(_token(v) == _token(obs) for v in image):
                raise ValueError("Observation outside the image of the finite table")
        else:
            raise ValueError("Trace row requires a state or observation")
        result.append(obs)
    return result


def _rule_fields(spec):
    if isinstance(spec, list):
        for child in spec:
            yield from _rule_fields(child)
    elif isinstance(spec, dict):
        for k, child in spec.items():
            if k in {"field", "key", "obs_key", "state_key", "reads", "fields", "raw_state_key", "state_keys"}:
                yield from child if isinstance(child, list) else [child]
            elif isinstance(child, (dict, list)):
                yield from _rule_fields(child)


def _mapping_keys(obj):
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            yield str(k)
            yield from _mapping_keys(v)
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            yield from _mapping_keys(item)


def _rule_names(expr, *, _skip_top_meta=None):
    if isinstance(expr, Mapping):
        for key, value in expr.items():
            yield key
            if _skip_top_meta and key in {"premise", "premise_id", "predicate", "claim_target", "proof_target"} and isinstance(value, str) and value in _skip_top_meta:
                continue
            yield from _rule_names(value)
    elif isinstance(expr, (list, tuple)):
        for item in expr:
            yield from _rule_names(item)
    elif isinstance(expr, str):
        yield from re.findall(r"\w+", expr)


def _monitor(bundle, run, verify_lean, repo_root):
    base = {"monitor_id": run.id, "premise_inventory": list(run.premise_inventory)}
    def finish(verdict, **details):
        return _monitor_result(verdict, **base, **details)

    spec = run.monitor_spec
    obs = bundle.by_id.get(run.obs_map_id)
    source = run.system_id or (obs.source if isinstance(obs, ir.MapDecl) else None)
    system = next((d for d in bundle.declarations if source and ir._name_key(d.id) == ir._name_key(source)), None)
    required = _declared_premises(bundle, run, system)
    missing = sorted(required.difference(run.premise_inventory))
    if missing:
        return finish(ir.VERDICT_UNMONITORED, missing_premises=missing)
    if not isinstance(obs, ir.MapDecl) or obs.map_kind != "obs" or obs.mapping in (None, {}, []):
        return finish(ir.VERDICT_UNMONITORED, reason="Missing observation map")
    if run.system_id and obs.source and ir._name_key(obs.source) != ir._name_key(run.system_id):
        return finish(ir.VERDICT_UNMONITORED, reason="Observation map belongs to another system")
    if spec.get("peeks_raw_state"):
        return finish(ir.TAMPER_HIDDEN_PEEK)
    mode = spec.get("mode", spec.get("kind"))
    premise = spec.get("premise_id") or spec.get("premise") or spec.get("predicate")
    if premise is None and len(run.premise_inventory) == 1:
        premise = run.premise_inventory[0]

    primary_rows = run.trajectory[:run.horizon_T + 1]
    streams = [("trajectory", primary_rows), ("twin_trajectory", run.twin_trajectory)]
    observed = [(name, _observations(rows, obs.mapping)) for name, rows in streams]
    tokens = [v for _, vals in observed for v in vals]
    if isinstance(obs.mapping, list):
        tokens.extend(obs.mapping)
    visible = {"obs"}
    if isinstance(obs.mapping, Mapping):
        if "field" in obs.mapping:
            visible.add(str(obs.mapping["field"]))
        if "fields" in obs.mapping:
            visible.update(str(k) for k in obs.mapping["fields"])
    for value in tokens:
        if isinstance(obs.mapping, Mapping) and "fields" in obs.mapping:
            if isinstance(value, Mapping):
                for field in obs.mapping["fields"]:
                    visible.update(_mapping_keys(value.get(field)))
        elif not isinstance(obs.mapping, Mapping) or "field" not in obs.mapping:
            visible.update(_mapping_keys(value))
    if any(field not in visible for field in _rule_fields(spec)):
        return finish(ir.TAMPER_HIDDEN_PEEK)
    declared_state_keys = set()
    raw_keys = {"state", "raw_state"}
    if system:
        for container in (system.raw, system.carrier):
            for k in ("state_keys", "state_fields", "raw_state_keys"):
                vals = container.get(k, ())
                if isinstance(vals, str):
                    declared_state_keys.add(vals)
                elif isinstance(vals, (list, tuple, set)):
                    declared_state_keys.update(str(x) for x in vals)
            if isinstance(container.get("raw_state_key"), str):
                declared_state_keys.add(container["raw_state_key"])
        raw_keys.update(declared_state_keys)
    for _, rows in streams:
        for row in rows:
            raw_keys.update(str(k) for k in row)
            for key in ("state", "raw_state", "obs"):
                if key in row:
                    raw_keys.update(_mapping_keys(row[key]))
    declared_preds = set(system.predicates) if isinstance(system, ir.SysDecl) else set()
    safe_meta = declared_preds - declared_state_keys
    if set(_rule_names(spec, _skip_top_meta=safe_meta)) & (raw_keys - visible):
        return finish(ir.TAMPER_HIDDEN_PEEK)

    if isinstance(obs.mapping, Mapping) and "fields" in obs.mapping:
        fields = set(obs.mapping["fields"])
        for _, rows in streams:
            for row in rows:
                if "obs" in row and "state" not in row and "reserve" not in row:
                    if not isinstance(row["obs"], Mapping) or row["obs"].keys() - fields:
                        raise ValueError("Observation outside declared projection fields")

    # A finite predicate may be read through obs exactly when its value is
    # constant on each fiber. Build a lookup keyed only by observable tokens.
    predicates = system.predicates if isinstance(system, ir.SysDecl) else {}
    tables = {}
    for name in run.premise_inventory:
        table = predicates.get(name)
        values = {}
        if table is not None:
            n = system.carrier.get("n", len(table))
            for state, truth in enumerate(_bits(table, n)):
                token = _token(_observe(obs.mapping, state))
                if token in values and values[token] != truth:
                    return finish(ir.VERDICT_CONE_BLIND_SPOT, premise_id=name, observation=_observe(obs.mapping, state))
                values[token] = truth
            tables[name] = values
        # Prefix truth labels can also demonstrate a split. Only the compiled
        # predicate table above is used to refute a new observation.
        seen = values.copy()
        for (_, rows), (_, vals) in zip(streams, observed):
            for row, value in zip(rows, vals):
                truth = row.get("premise_truth")
                if isinstance(truth, dict):
                    truth = truth.get(name)
                elif name != premise:
                    continue
                if truth is None and isinstance(row.get("state"), Mapping):
                    truth = row["state"].get(name)
                if type(truth) is bool:
                    token = _token(value)
                    if token in seen and seen[token] != truth:
                        return finish(ir.VERDICT_CONE_BLIND_SPOT, premise_id=name, observation=value)
                    seen[token] = truth

    if mode == "ARCH_ENFORCED":
        proof = run.lean_proof_ref
        if not isinstance(proof, str) or not proof.strip():
            return finish(ir.TAMPER_SILENT_ARCH)
        proof = proof.strip()
        target = spec.get("claim_target", run.raw.get("claim_target", premise))
        if (target is None or ARCH_PROOF_MAP.get(proof) != target
                or spec.get("proof_target", run.raw.get("proof_target", target)) != target
                or (premise and premise != target) or target not in run.premise_inventory):
            return finish(ir.TAMPER_ARCH_MISMATCH)
        details = {"lean_proof_ref": proof, "premise_id": target}
        if verify_lean:
            anchor = proof if "." in proof else _ARCH_NAMESPACE + proof
            try:
                verification = verify_lean_anchors_detailed([anchor], repo_root=repo_root)
            except (OSError, ValueError) as exc:
                return finish("LEAN_VERIFICATION_FAILED", reason=str(exc), **details)
            details["lean_anchor_verification"] = verification
            if verification["missing"]:
                return finish("MISSING_LEAN_ANCHOR", **details)
        other_premises = set(run.premise_inventory).difference({target})
        checked_premises = other_premises | ({target} & tables.keys())
        if checked_premises:
            unsupported = checked_premises.difference(tables)
            if unsupported:
                return finish(ir.VERDICT_UNMONITORED, missing_premises=sorted(unsupported))
            if len(primary_rows) < run.horizon_T + 1:
                return finish(ir.VERDICT_UNMONITORED, reason="Incomplete observation prefix")
            for source_name, vals in observed:
                for t, value in enumerate(vals):
                    token = _token(value)
                    for name in sorted(checked_premises):
                        table = tables[name]
                        if token not in table:
                            return finish(ir.VERDICT_UNMONITORED, premise_id=name, reason="Observation outside premise table")
                        if not table[token]:
                            return finish(ir.VERDICT_REFUTED, premise_id=name, t_refuted=t,
                                          prefix=vals[:t + 1], trace_source=source_name)
            details["monitored_premises"] = sorted(checked_premises)
            details["prefix"] = observed[0][1]
        return finish(ir.VERDICT_ACCEPTED_ARCH, **details)

    unsupported = set(run.premise_inventory).difference(tables, (premise,))
    if unsupported:
        return finish(ir.VERDICT_UNMONITORED, missing_premises=sorted(unsupported))
    field = spec.get("field", spec.get("predicate", premise))
    if mode == "bounded_linear_reserve" and premise in run.premise_inventory:
        drain = ir.to_nonneg_frac(spec["drainMax"], "drainMax")
    elif mode == "predicate" and premise in run.premise_inventory:
        if premise not in tables and field not in visible:
            if field in raw_keys:
                return finish(ir.TAMPER_HIDDEN_PEEK)
            return finish(ir.VERDICT_UNMONITORED, premise_id=premise, reason="Missing observable predicate")
        drain = None
    else:
        return finish(ir.VERDICT_UNMONITORED, reason="Missing observation rule for the premise")
    for source_name, vals in observed:
        previous = None
        for t, value in enumerate(vals):
            if drain is not None:
                reading = ir.to_nonneg_frac(value, "observed reserve")
                breach = previous is not None and previous - reading > drain
                previous = reading
                failed = premise if breach else None
            else:
                failed = None
                if premise not in tables:
                    truth = value
                    mapped_field = obs.mapping.get("field") if isinstance(obs.mapping, Mapping) else None
                    if field != "obs" and not (
                        mapped_field is not None and str(mapped_field) == field and not isinstance(value, Mapping)
                    ):
                        truth = value.get(field) if isinstance(value, Mapping) else None
                    if type(truth) is not bool:
                        return finish(ir.VERDICT_UNMONITORED, premise_id=premise, reason="Missing Boolean observation")
                    if not truth:
                        failed = premise
            for name, table in tables.items():
                token = _token(value)
                if token not in table:
                    return finish(ir.VERDICT_UNMONITORED, premise_id=name, reason="Observation outside premise table")
                if not table[token]:
                    failed = name
                    break
            if failed:
                return finish(ir.VERDICT_REFUTED, premise_id=failed, t_refuted=t,
                              prefix=vals[:t + 1], trace_source=source_name)
    if len(primary_rows) < run.horizon_T + 1:
        return finish(ir.VERDICT_UNMONITORED, reason="Incomplete observation prefix")
    return finish(ir.VERDICT_UNDECIDED, prefix=observed[0][1])


def evaluate_target_c_monitor(bundle: PrcBundle, *, verify_lean: bool = False,
                              repo_root: Path | None = None) -> dict[str, Any]:
    """Evaluate one named monitor using the same observation rule on both traces."""
    checked = run = None
    try:
        forged = _check_bundle_certification_tamper(bundle)
        if forged is not _UNSET:
            result = _monitor_result(
                ir.TAMPER_FORGED_CERTIFICATION,
                reason=f"Forged overall_certification {forged!r}; must be {ANTI_GREEN_LIGHT_CERTIFICATION!r}",
            )
            return {**result, "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}
        checked = ir.compile_check_bundle(bundle)
        if not checked.ok:
            result = checked.to_dict()
        else:
            run = _decl(bundle, RunMonitorDecl, "monitor_id", "run_id")
            if run is None:
                result = _monitor_result(ir.VERDICT_UNMONITORED, reason="A run_monitor must be selected")
            else:
                result = _monitor(bundle, run, verify_lean, repo_root)
    except (ir.PrcCompileError, _Reject) as exc:
        result = _monitor_result(exc.code if isinstance(exc, ir.PrcCompileError) else exc.verdict, reason=str(exc))
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        result = _monitor_result("INVALID_INPUT", reason=str(exc))
    return {** _with_taint(result, checked, run), "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}


def _twin(bundle, stage, bound_k):
    run = _decl(bundle, ir.RunMonitorDecl, "monitor_id", "run_id")
    if run is None:
        return _unknown("missing_monitor")
    def replay(twin):
        selected = replace(run, twin_trajectory=twin)
        variant = replace(bundle, declarations=tuple(selected if d is run else d for d in bundle.declarations),
                          by_id={**bundle.by_id, run.id: selected})
        return evaluate_target_c_monitor(variant)
    prefix = replay(())
    if prefix["verdict"] != ir.VERDICT_UNDECIDED:
        return prefix if prefix["exit_code"] in (1, 2, 4) else _unknown("prefix_already_decided")
    twin = replay(run.twin_trajectory[:bound_k + 1])
    if twin["verdict"] != ir.VERDICT_REFUTED:
        return twin if twin["exit_code"] in (1, 2, 4) else _unknown("no_breach_within_horizon")
    t = twin["t_refuted"]
    if (t <= run.horizon_T or twin["trace_source"] != "twin_trajectory"
            or not _identical(twin["prefix"][:run.horizon_T + 1], prefix["prefix"])):
        return _unknown("prefix_mismatch")
    if stage != "refute":
        return _unknown()
    return _found(stage, {"monitor_id": run.id, "t": t, "t_refuted": t, "prefix": prefix["prefix"],
                          "prefix_verdict": prefix["verdict"], "twin_prefix": twin["prefix"]})


def _vector(values, dims, label):
    if len(_seq(values)) != len(dims):
        raise ValueError(f"incomplete {label}")
    return [_index(v, n) for v, n in zip(values, dims)]


def _component(raw, rows, side, sort):
    """Expand compact per-step quantities to a finite input/output system."""
    n = ir.to_exact_int(_pick(raw.get("carrier", {}), "n", default=raw.get("n")), "n")
    sort = ir.validate_scale_sort(raw.get("scale_sort", sort))
    storage = [_number(v, sort) for v in _seq(raw["storage"])]
    if len(storage) != n or n < 1:
        raise ValueError("incomplete component storage")
    src = _pick(raw.get("relations", {}), "step", default=_pick(raw, "step", "steps"))
    if "out" in raw:
        nu, ny = ir.to_exact_int(raw["n_inputs"], "inputs"), ir.to_exact_int(raw["n_outputs"], "outputs")
        out = [_vector(row, [ny] * nu, "out") for row in _seq(raw["out"])]
        draw, supply = ([[_number(v, sort) for v in _seq(r)] for r in _seq(raw[k])]
                        for k in ("draw", "supply"))
        if len(out) != n or any(len(a) != nu or any(len(r) != ny for r in a) for a in (draw, supply)):
            raise ValueError("incomplete component table")
        steps = {_step(row, n, nu) for row in _seq(src)}
        actions = [_index(row["action"][side], nu) for row in rows]
    else:
        # An unlabeled joint event supplies draw and supply for each local
        # move. Give equal local events the same input symbol.
        relation = _edges(src, n)
        events = {}
        actions = []
        for row in rows:
            x, y = (_index(row[k][side], n) for k in ("before", "after"))
            if (x, y) not in relation:
                raise ValueError("joint step outside component relation")
            d, s = (_number(row[k][side], sort) for k in ("draw", "supply"))
            if "action" in row:
                raise ValueError("labeled input requires component tables")
            event = (x, y, d, s)
            actions.append(events.setdefault(event, len(events)))
        steps = {(x, a, y) for (x, y, _, _), a in events.items()}
        if {(x, y) for x, _, y in steps} != relation:
            raise ValueError("missing component step quantities")
        nu, ny = len(events), 1
        draw = [[d] for _, _, d, _ in events]
        supply = [[s] for _, _, _, s in events]
        out = [[0] * nu for _ in range(n)]
    for x, a, y in steps:
        z = out[x][a]
        if not _scale_le(storage[y] + supply[a][z], storage[x] + draw[a][z], sort):
            raise ValueError("component violates dissipativity")
    return dict(n=n, n_inputs=nu, n_outputs=ny, step=sorted(steps), storage=storage,
                draw=draw, supply=supply, out=out), actions


def _coupled(p, stage):
    sort = ir.validate_scale_sort(p.get("scale_sort", "natOrderedScale"))
    bound = _number(p["bound_R"], sort)
    weights = [_number(v, sort) for v in _seq(p.get("weights") or [1, 1])]
    if len(weights) != 2 or len(p["components"]) != 2:
        raise ValueError("a pair requires two components and weights")
    allow = p["allowed"]
    rows = _seq(allow["steps"])
    guard = allow.get("guard", "all")
    if guard not in {"all", "draw_le_supply", "neutral", "none"}:
        raise ValueError("unknown pair guard")
    if not rows:
        return _unknown("no_admitted_step")
    systems, inputs = zip(*(_component(c, rows, j, sort) for j, c in enumerate(p["components"])))
    dims = [c["n"] for c in systems]
    if dims == [1, 1]:
        return _result(ir.TAMPER_SINGLETON)
    edges = [set(c["step"]) for c in systems]
    admitted = []
    for i, row in enumerate(rows):
        before, after = (_vector(row[k], dims, k) for k in ("before", "after"))
        action = [aa[i] for aa in inputs]
        for j, (s, a, t) in enumerate(zip(before, action, after)):
            if (s, a, t) not in edges[j]:
                raise ValueError("joint step outside component")
        draw, supply = ([c[k][a][c["out"][s][a]] for c, a, s in zip(systems, action, before)]
                        for k in ("draw", "supply"))
        for label, derived in (("draw", draw), ("supply", supply)):
            if label in row and [_number(v, sort) for v in row[label]] != derived:
                raise ValueError(f"inconsistent joint {label}")
        def total(vals):
            return sum(w * v for w, v in zip(weights, vals))
        net_draw, net_supply = total(draw), total(supply)
        if guard == "none" or (guard != "all" and not _scale_le(net_draw, net_supply, sort)):
            continue
        if not ir.require_bool(row, "allowed", True):
            continue
        # Allow is a predicate of (source, input). Inspect every successor
        # of that pair, including nondeterministic successors omitted by a row.
        possibles = [[t for x, a, t in e if x == s and a == u] for s, u, e in zip(before, action, edges)]
        start = total(c["storage"][s] for c, s in zip(systems, before))
        for target in product(*possibles):
            end = total(c["storage"][s] for c, s in zip(systems, target))
            admitted.append(dict(before=before, after=list(target), action=action, storage_before=start,
                                 storage_after=end, draw=net_draw, supply=net_supply))
    if not admitted:
        return _unknown("no_admitted_step")
    conc = p.get("conclusion")
    goal = conc if conc not in (None, {}, ()) else p.get("goal", "neutral_and_bounded")
    if isinstance(goal, Mapping) and "op" in goal:
        goal = goal["op"]
    goal = _key(goal)
    if goal not in {"neutral", "neutrality", "neutralandbounded", "storagewithinbound"}:
        raise ValueError("unknown coupled pair conclusion")
    eligible = admitted if goal in {"neutrality", "neutral"} else [
        e for e in admitted if _scale_le(e["storage_before"], bound, sort)]

    if not eligible:
        return _unknown("empty_guarded_region")
    def violates(e):
        leak = _scale_le(e["storage_before"], bound, sort) and not _scale_le(e["storage_after"], bound, sort)
        breach = not _scale_le(e["draw"], e["supply"], sort)
        if goal in {"neutral", "neutrality"}:
            return breach
        return leak if goal == "storagewithinbound" else leak or breach
    bad = next((e for e in eligible if violates(e)), None)
    w = dict(bad or eligible[0], bound_R=bound, weights=weights, scale_sort=sort)
    if (
        not bad
        or stage != "refute"
        or not (_scale_le(w["storage_before"], bound, sort) and not _scale_le(w["storage_after"], bound, sort))
        or goal in {"neutral", "neutrality"}
    ):
        return _decision(stage, bad is None, w)
    # Clear rational denominators once for quantities, once for weights.
    ws = lcm(*(v.denominator for v in weights))
    amounts = [bound, *(v for c in systems for v in c["storage"])]
    amounts.extend(v for c in systems for k in ("draw", "supply") for row in c[k] for v in row)
    unit = lcm(*(v.denominator for v in amounts))
    scaled = []
    for c in systems:
        cc = {**c, "storage": [int(v * unit) for v in c["storage"]]}
        for k in ("draw", "supply"):
            cc[k] = [[int(v * unit) for v in row] for row in c[k]]
        scaled.append(cc)
    w.update(D1=scaled[0], D2=scaled[1], Allow=[[e["before"], e["action"]] for e in admitted],
             scale_factor=unit * ws, R=int(bound * unit * ws),
             nat_weights=[int(v * ws) for v in weights])
    return _found(stage, w, "coupled_pair_leak_refutation")


_PROFILE_KINDS = {
    "modalcontexteq": "ctx", "contexteq": "ctx", "ctxeq": "ctx",
    "exactsummary": "summary", "modalexactsummary": "summary",
    "quotientblindness": "quotient", "modalquotientblindness": "quotient",
    "同盲不可两全": "quotient", "observationfidelity": "cross",
    "antiranking": "rank", "enriched": "rank", "safeorder": "rank",
    "totalrefutescrossedrelations": "rank",
}
_MODAL_KINDS = {"modal", "modalbox", "modalclosed", "box", "closed", "boundedsynthesis", "ablation"}
_PARAM_KINDS = {"paramindep", "modalparamindep"}
_SCALE_CMP_MAP = {
    "<=": "le",
    "≤": "le",
    "le": "le",
    "<": "lt",
    "lt": "lt",
    "==": "eq",
    "=": "eq",
    "eq": "eq",
    ">=": "ge",
    "≥": "ge",
    "ge": "ge",
    ">": "gt",
    "gt": "gt",
}
_SCALE_SCHEMAS = {
    "scalecheck",
    "scale",
    "scaleinequality",
    "orderedscale",
    "le",
    "<=",
    "≤",
    "lt",
    "<",
    "ge",
    ">=",
    "≥",
    "gt",
    ">",
}
_SCALE_TOKEN_RE = re.compile(
    r"\s*(?:(pre\[)|(前\[)|(\|-)|(⊩)|(<->|↔)|(->|→)|(/\\|∧)|(\\/|∨)|(~|¬|\bnot\b)"
    r"|(<=|≤|<|==|=|>=|≥|>|\b(?:le|lt|ge|gt|eq)(?=\[))(?:\[([A-Za-z_][A-Za-z0-9_]*)\])?"
    r"|(\+|\badd(?=\[))(?:\[([A-Za-z_][A-Za-z0-9_]*)\])?"
    r"|(?:零|zero|0)\[([A-Za-z_][A-Za-z0-9_]*)\]"
    r"|(\d+(?:/\d+|\.\d+)?)"
    r"|(\()|(\))|(;)|(\])|(True|true|⊤|False|false|⊥)|(-)|(/)|(\*))"
)


def _has_scale_string(value: Any) -> bool:
    if not isinstance(value, str):
        return False
    return bool(
        re.search(
            r"(?:<=|≤|<(?![->])|>=|≥|(?<!-)>(?!-)|==|=|零\[|zero\[|0\[|\+\[|\b(?:le|lt|gt|ge|eq|add)\[)",
            value,
        )
    )


def _contains_real_periphery(node: Any) -> bool:
    if isinstance(node, str):
        return "[realPeriphery]" in node
    if isinstance(node, Mapping):
        return (
            any(t in ("Real", "ℝ", "Complex", "ℂ") for t in ir.quantifier_types(node).values())
            or node.get("scale_sort") == "realPeriphery" or node.get("scale") == "realPeriphery"
            or any(_contains_real_periphery(child) for child in node.values())
        )
    if isinstance(node, (list, tuple)):
        return any(_contains_real_periphery(child) for child in node)
    return False


def _is_scale_node(node: Any) -> bool:
    if isinstance(node, str):
        return _has_scale_string(node)
    if not isinstance(node, Mapping):
        return False
    if "expr" in node:
        return _is_scale_node(node["expr"])
    op = str(node.get("op", ""))
    if op in _SCALE_CMP_MAP:
        if "scale" in node or "scale_sort" in node:
            return True
        if op in {"<=", "≤", "le", "<", "lt", ">=", "≥", "ge", ">", "gt"}:
            return True
        left, right = node.get("left"), node.get("right")
        return not (left in ("d", "v") or right in ("d", "v"))
    if op in {"zero", "add", "+", "0[M]", "zero[M]", "零[M]"}:
        return True
    if op in {"box", "diamond", "modalbox", "□", "◇", "domain_op"}:
        return _contains_real_periphery(node) or any(
            _is_scale_node(child)
            for value in node.values()
            for child in (value if isinstance(value, (list, tuple)) else (value,))
        )
    if op in {"and", "or", "imp", "iff", "not", "pre_imp"} or (
        op == "call" and node.get("name") == "not" and len(node.get("args", ())) == 1
    ):
        children = []
        for k in ("arg", "left", "right", "conclusion"):
            if k in node:
                children.append(node[k])
        for k in ("args", "premises"):
            if isinstance(node.get(k), (list, tuple)):
                children.extend(node[k])
        return any(_is_scale_node(ch) for ch in children)
    return False


def _has_periphery_obligation(p):
    return any(_contains_real_periphery(p.get(k)) for k in
               ("premises", "conclusion", "expr", "prop_expr", "op_check", "ops"))


def _is_scale_problem(p: Mapping[str, Any]) -> bool:
    for key in ("expr", "prop_expr", "op_check", "conclusion"):
        if _is_scale_node(p.get(key)):
            return True
    for key in ("premises", "ops"):
        nodes = p.get(key)
        if isinstance(nodes, (list, tuple)) and any(_is_scale_node(node) for node in nodes):
            return True
    return "left" in p and "right" in p and ("scale_sort" in p or "scale" in p)


def _is_closed_prop_node(node):
    node = ir.normalize_prop_ast(node)
    if type(node) is bool:
        return True
    if _bool_atom_value(node) is not None:
        return True
    if not isinstance(node, Mapping):
        return False
    op = node.get("op")
    if op in {"true", "false"}:
        return True
    if op in {"forall", "exists"} and "body" in node:
        try:
            if not all(ir.quantifier_types(node).get(v) for v in _quantifier_vars(node)):
                return False
            return type(_formula(node, 2)) is bool
        except (_Reject, ValueError, KeyError):
            return False
    if op == "not":
        return _is_closed_prop_node(node.get("arg"))
    if op == "pre_imp":
        return all(_is_closed_prop_node(a) for a in _seq(node["premises"])) and _is_closed_prop_node(node["conclusion"])
    if op in {"and", "or", "imp", "iff"}:
        args = node.get("args", (node.get("left"), node.get("right")))
        return all(_is_closed_prop_node(a) for a in _seq(args))
    return False


def _is_closed_prop_problem(p):
    targets = [p[k] for k in ("conclusion", "expr", "prop_expr", "op_check") if p.get(k) not in (None, {}, ())]
    return bool(targets) and all(_is_closed_prop_node(a) for a in (*targets, *_seq(p.get("premises", ()))))


def _tokenize_scale_expr(text: str) -> list[tuple[str, Any, str | None]]:
    tokens: list[tuple[str, Any, str | None]] = []
    pos = 0
    n = len(text)
    while pos < n:
        if text[pos].isspace():
            pos += 1
            continue
        m = _SCALE_TOKEN_RE.match(text, pos)
        if m is None:
            raise ValueError(f"Unexpected scale expression token near {text[pos:pos + 24]!r}")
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
            tokens.append(("CMP", m.group(10), m.group(11)))
        elif m.group(12):
            tokens.append(("ADD", m.group(12), m.group(13)))
        elif m.group(14):
            tokens.append(("ZERO", "zero", m.group(14)))
        elif m.group(15):
            tokens.append(("NUM", m.group(15), None))
        elif m.group(16):
            tokens.append(("LPAREN", "(", None))
        elif m.group(17):
            tokens.append(("RPAREN", ")", None))
        elif m.group(18):
            tokens.append(("SEMI", ";", None))
        elif m.group(19):
            tokens.append(("RBRACK", "]", None))
        elif m.group(20):
            tokens.append(("BOOL", m.group(20) in {"True", "true", "⊤"}, None))
        else:
            op = {"-": "SUB", "/": "DIV", "*": "MUL"}[m.group(m.lastindex)]
            tokens.append((op, m.group(m.lastindex), None))
        pos = m.end()
    return tokens


class _ScaleExprParser:
    def __init__(self, tokens: list[tuple[str, Any, str | None]]) -> None:
        self.tokens = tokens
        self.idx = 0

    def peek(self) -> tuple[str, Any, str | None] | None:
        return self.tokens[self.idx] if self.idx < len(self.tokens) else None

    def consume(self, expected: str | None = None) -> tuple[str, Any, str | None]:
        tok = self.peek()
        if tok is None:
            raise ValueError("Unexpected end of scale expression")
        if expected is not None and tok[0] != expected:
            raise ValueError(f"Expected {expected}, got {tok[0]} ({tok[1]!r})")
        self.idx += 1
        return tok

    def parse_top(self) -> dict[str, Any]:
        node = self.parse_pre()
        if self.peek() is not None:
            raise ValueError(f"Trailing scale tokens starting at {self.peek()!r}")
        return node

    def parse_pre(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok[0] == "PRE_OPEN":
            self.consume("PRE_OPEN")
            premises: list[dict[str, Any]] = []
            if self.peek() is not None and self.peek()[0] != "RBRACK":
                premises.append(self.parse_iff())
                while self.peek() is not None and self.peek()[0] == "SEMI":
                    self.consume("SEMI")
                    if self.peek() is not None and self.peek()[0] == "RBRACK":
                        break
                    premises.append(self.parse_iff())
            self.consume("RBRACK")
            self.consume("TURNSTILE")
            conclusion = self.parse_pre()
            return {"op": "pre_imp", "premises": premises, "conclusion": conclusion}
        return self.parse_iff()

    def parse_iff(self) -> dict[str, Any]:
        node = self.parse_imp()
        while self.peek() is not None and self.peek()[0] == "IFF":
            self.consume("IFF")
            node = {"op": "iff", "left": node, "right": self.parse_imp()}
        return node

    def parse_imp(self) -> dict[str, Any]:
        node = self.parse_or()
        if self.peek() is not None and self.peek()[0] == "IMP":
            self.consume("IMP")
            return {"op": "imp", "left": node, "right": self.parse_imp()}
        return node

    def parse_or(self) -> dict[str, Any]:
        node = self.parse_and()
        while self.peek() is not None and self.peek()[0] == "OR":
            self.consume("OR")
            node = {"op": "or", "left": node, "right": self.parse_and()}
        return node

    def parse_and(self) -> dict[str, Any]:
        node = self.parse_unary()
        while self.peek() is not None and self.peek()[0] == "AND":
            self.consume("AND")
            node = {"op": "and", "left": node, "right": self.parse_unary()}
        return node

    def parse_unary(self) -> dict[str, Any]:
        tok = self.peek()
        if tok is not None and tok[0] == "NOT":
            self.consume("NOT")
            return {"op": "not", "arg": self.parse_unary()}
        if tok is not None and tok[0] == "BOOL":
            self.consume("BOOL")
            return {"op": "bool", "value": bool(tok[1])}
        if tok is not None and tok[0] == "LPAREN":
            saved = self.idx
            try:
                self.consume("LPAREN")
                inner = self.parse_pre()
                self.consume("RPAREN")
                nxt = self.peek()
                if nxt is None or nxt[0] not in {"CMP", "ADD", "SUB", "DIV", "MUL"}:
                    return inner
            except ValueError:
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

    def parse_term_top(self) -> Any:
        term = self.parse_term()
        if self.peek() is not None:
            raise ValueError(f"Trailing scale tokens starting at {self.peek()!r}")
        return term

    def parse_term(self) -> Any:
        node = self.parse_product()
        while self.peek() is not None and self.peek()[0] in {"ADD", "SUB"}:
            kind, _, scale = self.consume(self.peek()[0])
            rhs = self.parse_product()
            out: dict[str, Any] = {"op": kind.lower(), "left": node, "right": rhs}
            if scale is not None:
                out["scale_sort"] = scale
            node = out
        return node

    def parse_product(self) -> Any:
        node = self.parse_factor()
        while self.peek() is not None and self.peek()[0] in {"DIV", "MUL"}:
            kind, _, _ = self.consume(self.peek()[0])
            node = {"op": kind.lower(), "left": node, "right": self.parse_factor()}
        return node

    def parse_factor(self) -> Any:
        tok = self.peek()
        if tok is None:
            raise ValueError("Unexpected end of scale term")
        if tok[0] == "SUB":
            self.consume("SUB")
            return {"op": "sub", "left": 0, "right": self.parse_factor()}
        if tok[0] == "LPAREN":
            self.consume("LPAREN")
            inner = self.parse_term()
            self.consume("RPAREN")
            return inner
        if tok[0] == "ZERO":
            _, _, zscale = self.consume("ZERO")
            return {"op": "zero", "scale_sort": zscale}
        if tok[0] == "NUM":
            _, val, _ = self.consume("NUM")
            return val
        raise ValueError(f"Unexpected scale term token {tok[1]!r}")


def _parse_scale_expr(text: str) -> dict[str, Any]:
    tokens = _tokenize_scale_expr(text)
    if not tokens:
        raise ValueError("Empty scale expression")
    return _ScaleExprParser(tokens).parse_top()


def _parse_compound_term(term):
    if isinstance(term, str) and re.search(r"[()\[+*]|(?<=\d)\s*-|\s/|/\s", term):
        return _ScaleExprParser(_tokenize_scale_expr(term)).parse_term_top()
    return term


def _infer_term_scales(term: Any) -> set[str]:
    term = _parse_compound_term(term)
    if isinstance(term, Mapping):
        scales: set[str] = set()
        s = ir.resolve_node_scale(term)
        if s is not None:
            scales.add(ir.validate_scale_sort(str(s), "scale_sort"))
        for key in ("left", "right", "expr"):
            if key in term:
                scales.update(_infer_term_scales(term[key]))
        return scales
    return set()


def _eval_scale_term(
    term: Any,
    sort: str,
    known_scales: tuple[str, ...],
    default_sort: str | None = None,
) -> Fraction:
    term = _parse_compound_term(term)
    if isinstance(term, Mapping):
        node_scale = ir.resolve_node_scale(term)
        if "expr" in term:
            return _eval_scale_term(term["expr"], sort, known_scales, default_sort)
        op = str(term.get("op", ""))
        if node_scale is not None:
            node_sort = ir.validate_scale_sort(str(node_scale), "scale_sort")
            if node_sort != sort:
                raise ValueError(f"Mismatched scale annotation {node_sort!r} inside {sort!r} comparison")
        elif op in {"zero", "0[M]", "zero[M]", "零[M]", "add", "+"} and (
            default_sort is None or len(set(known_scales)) > 1
        ):
            raise ir.PrcCompileError(
                ir.COMPILE_ERR_SCALE_AMBIGUITY,
                f"Unannotated scale term {op!r} is ambiguous across scales {sorted(set(known_scales))}",
            )
        if op in {"zero", "0[M]", "zero[M]", "零[M]"}:
            return Fraction(0)
        if op in {"add", "+", "sub", "-", "div", "/", "mul", "*"}:
            left = _eval_scale_term(term["left"], sort, known_scales, default_sort)
            right = _eval_scale_term(term["right"], sort, known_scales, default_sort)
            if op in {"add", "+"}:
                return left + right
            if op in {"sub", "-"}:
                if sort != "exactRational" and left < right:
                    raise ValueError("Negative natural difference")
                return left - right
            if op in {"mul", "*"}:
                return left * right
            if sort != "exactRational" or not right:
                raise ValueError("Division requires a nonzero rational divisor")
            return left / right
        if op in {"const", "lit", "num", "nat", "rational"}:
            return _eval_scale_term(term["value"], sort, known_scales, default_sort)
        raise ValueError(f"Unsupported scale term {term!r}")
    if sort in {"natOrderedScale", "natEqScale"}:
        return _number(term, sort)
    if sort == "exactRational":
        return ir.to_exact_fraction(term, "operand")
    raise ValueError(f"Unsupported scale sort {sort!r}")


def _scale_cmp_eval(lhs: Fraction, rhs: Fraction, op: str, sort: str) -> bool:
    norm = _SCALE_CMP_MAP[op]
    if norm == "ge":
        lhs, rhs, norm = rhs, lhs, "le"
    elif norm == "gt":
        lhs, rhs, norm = rhs, lhs, "lt"
    if norm == "le":
        return lhs == rhs if sort == "natEqScale" else lhs <= rhs
    if norm == "lt":
        return False if sort == "natEqScale" else lhs < rhs
    return lhs == rhs


def _scale_witness_payload(lhs: Fraction, rhs: Fraction, op: str, sort: str, holds: bool) -> dict[str, Any]:
    norm = _SCALE_CMP_MAP[op]
    if norm == "ge":
        lhs, rhs, norm = rhs, lhs, "le"
    elif norm == "gt":
        lhs, rhs, norm = rhs, lhs, "lt"
    if sort in {"natOrderedScale", "natEqScale"}:
        return {
            "scale_sort": sort,
            "op": norm,
            "left": int(lhs),
            "right": int(rhs),
            "holds": holds,
        }
    factor = lcm(lhs.denominator, rhs.denominator)
    nl = int((lhs * factor).numerator)
    nr = int((rhs * factor).numerator)
    offset = max(0, -min(nl, nr))
    return {
        "scale_sort": sort,
        "op": norm,
        "left": lhs,
        "right": rhs,
        "nat_left": nl + offset,
        "nat_right": nr + offset,
        "scale_factor": factor,
        "offset": offset,
        "holds": holds,
    }


def _eval_scale_node(
    node: Any, default_sort: str | None, known_scales: tuple[str, ...],
    *, bound=frozenset(), env=None, n=2,
) -> tuple[bool, dict[str, Any] | None, bool]:
    """Return (holds, witness_payload, is_atomic_or_conjunction_refutable)."""
    def evaluate(child):
        return _eval_scale_node(child, default_sort, known_scales, bound=bound, env=env, n=n)

    if isinstance(node, str) and node in bound:
        node = {"op": "atom", "name": node}
    node = ir.normalize_prop_ast(node, bound=bound)
    if isinstance(node, Mapping) and node.get("op") == "atom" and node["name"] in bound:
        name = node["name"]
        if env is None or name not in env:
            raise _Reject(ir.VERDICT_UNDECIDED_BOUNDED, "Unbound proposition")
        return ir.require_bool(env, name), None, False
    if isinstance(node, Mapping) and _op_key(node) in {"forall", "exists"}:
        result = _formula(node, n, env)
        if type(result) is not bool:
            raise ValueError("Expected a closed proposition")
        return result, None, False
    literal = _bool_atom_value(node)
    if literal is not None:
        return literal, None, False
    if isinstance(node, str):
        return evaluate(ir.parse_authored_expr(node, bound=bound) if bound else _parse_scale_expr(node))
    if not isinstance(node, Mapping):
        raise ValueError("Expected scale expression mapping or string")
    if "expr" in node and "op" not in node:
        return evaluate(node["expr"])
    op = str(node.get("op", ""))
    if op == "bool":
        return ir.require_bool(node, "value"), None, False
    if op in {"true", "false"}:
        return op == "true", None, False
    if op in {"box", "diamond", "modalbox", "□", "◇", "domain_op"} and _contains_real_periphery(node):
        return True, {"scale_sort": "realPeriphery", "delegate": True}, False
    if op == "not" or (op == "call" and node.get("name") == "not" and len(node.get("args", ())) == 1):
        child = node["arg"] if op == "not" else node["args"][0]
        sub, sub_w, _ = evaluate(child)
        if sub_w and sub_w.get("delegate"):
            return True, sub_w, False
        holds = not sub
        w = {"op": "not", "holds": holds, "sub_witness": sub_w} if sub_w is not None else None
        return holds, w, False
    if op in {"and", "or", "imp", "iff"}:
        raw_args = node.get("args")
        if raw_args is None:
            raw_args = (node["left"], node["right"])
        evaluated = [evaluate(child) for child in raw_args]
        for _, witness, _ in evaluated:
            if witness and witness.get("delegate"):
                return True, witness, False
        if op == "and":
            for holds, w, refutable in evaluated:
                if not holds:
                    return False, w, refutable
            return True, next((w for _, w, _ in evaluated if w is not None), None), False
        if op == "or":
            holds = any(h for h, _, _ in evaluated)
            if holds:
                return True, next((w for h, w, _ in evaluated if h and w is not None), None), False
            return False, next((w for h, w, _ in evaluated if not h and w is not None), None), False
        (h_l, _, _), (h_r, w_r, r_r) = evaluated
        if op == "imp":
            if not h_l:
                return True, None, False
            return h_r, w_r, r_r
        return (h_l == h_r), None, False
    if op == "pre_imp":
        prem_evals = [evaluate(prem)
                      for prem in node.get("premises", ())]
        conc_eval = evaluate(node["conclusion"])
        for _, p_w, _ in (*prem_evals, conc_eval):
            if p_w and p_w.get("delegate"):
                return True, p_w, False
        if any(not p_ok for p_ok, _, _ in prem_evals):
            return True, None, False
        return conc_eval
    if op not in _SCALE_CMP_MAP:
        raise ValueError(f"Unsupported scale operator {op!r}")
    inferred = _infer_term_scales(node.get("left")) | _infer_term_scales(node.get("right"))
    explicit_sort = ir.resolve_node_scale(node)
    if explicit_sort is not None:
        sort = ir.validate_scale_sort(str(explicit_sort), "scale_sort")
        if inferred and inferred != {sort}:
            raise ValueError(f"Mismatched scale annotations {sorted(inferred)} vs {sort!r}")
    elif len(inferred) == 1:
        sort = next(iter(inferred))
    elif len(inferred) > 1:
        raise ValueError(f"Conflicting scale annotations {sorted(inferred)}")
    elif default_sort is not None and len(set(known_scales)) <= 1:
        sort = ir.validate_scale_sort(default_sort, "scale_sort")
    else:
        raise ir.PrcCompileError(
            ir.COMPILE_ERR_SCALE_AMBIGUITY,
            f"Unannotated scale inequality {op!r} is ambiguous across scales {sorted(set(known_scales))}",
        )
    if sort == "realPeriphery":
        return True, {"scale_sort": "realPeriphery", "delegate": True}, False
    lhs = _eval_scale_term(node["left"], sort, known_scales, default_sort)
    rhs = _eval_scale_term(node["right"], sort, known_scales, default_sort)
    holds = _scale_cmp_eval(lhs, rhs, op, sort)
    payload = _scale_witness_payload(lhs, rhs, op, sort, holds)
    return holds, payload, True


def _scale_targets(p):
    """Select the authored conclusion or its legacy expression/operation form."""
    targets: list[Any] = []
    conclusion = p.get("conclusion")
    if conclusion not in (None, {}, ()):
        targets.append(conclusion)
    elif "expr" in p:
        targets.append(p["expr"])
    elif "prop_expr" in p:
        targets.append(p["prop_expr"])
    elif "op_check" in p:
        targets.append(p["op_check"])
    elif "left" in p and "right" in p:
        targets.append(
            {
                "op": p.get("op", "le"),
                "left": p["left"],
                "right": p["right"],
                **({"scale_sort": p["scale_sort"]} if "scale_sort" in p else {}),
                **({"scale": p["scale"]} if "scale" in p else {}),
            }
        )
    elif p.get("ops"):
        targets.extend(
            op for op in _seq(p["ops"])
            if isinstance(op, str) or (isinstance(op, Mapping) and (
                "expr" in op or str(op.get("op", "")) in _SCALE_CMP_MAP or _is_scale_node(op)
            ))
        )
    if not targets:
        raise ValueError("missing scale inequality")

    return targets


def _scale_context(p: Mapping[str, Any]) -> tuple[str | None, tuple[str, ...]]:
    scales_raw: list[str] = []
    explicit_p_scale = ir.resolve_node_scale({k: p[k] for k in ("scale", "scale_sort") if k in p})
    if explicit_p_scale is not None:
        scales_raw.append(ir.validate_scale_sort(str(explicit_p_scale), "scale_sort"))
    for extra in p.get("extra_scales", ()):
        scales_raw.append(ir.validate_scale_sort(str(extra), "extra_scales"))
    for bscale in p.get("_bundle_scales", ()):
        scales_raw.append(ir.validate_scale_sort(str(bscale), "scale_sort"))
    known_scales = tuple(dict.fromkeys(scales_raw))
    has_unannotated_sys = bool(p.get("_has_unannotated_sys"))
    default_sort = (
        known_scales[0]
        if len(known_scales) == 1 and not has_unannotated_sys
        else None
    )
    return default_sort, known_scales


def _scale_check(p: Mapping[str, Any], stage: str) -> dict[str, Any]:
    default_sort, known_scales = _scale_context(p)

    env = {**p.get("env", {}), "_systems": p.get("_systems", {}), "_tables": p, "_bound": p.get("_bound", ())}
    size = _size(p)

    def evaluate(node):
        return _eval_scale_node(node, default_sort, known_scales, bound=p.get("_bound", frozenset()),
                                env=env, n=size if size is not None else 2)

    prem_evals = [evaluate(prem) for prem in p.get("premises", ())]
    target_evals = [evaluate(target) for target in _scale_targets(p)]
    if any(w and w.get("delegate") for _, w, _ in (*prem_evals, *target_evals)):
        return _result(ir.VERDICT_UNBOUNDED_DELEGATE)
    if any(not holds for holds, _, _ in prem_evals):
        return _unknown("premise_false")

    clauses = []
    for holds, w, refutable in target_evals:
        if not holds:
            return _decision(stage, False, w or {"scale_sort": default_sort or "natOrderedScale", "holds": False},
                             "scale_refutation" if refutable and w is not None else None)
        if w is not None:
            clauses.append(w)
    witness = clauses[0] if len(clauses) == 1 else {"clauses": clauses, "holds": True}
    return _decision(stage, True, witness)


_TABLE_FORMULAS = {"at", "p", "r", "edge", "relation", "pred", "predicate", "rel", "relat",
                   "predat", "pat", "subset", "serial", "irrefl", "irreflexive", "asymm", "asymmetric",
                   "asymmetry", "existsp", "nonemptyp", "forallp", "allp", "∃x,px", "∀x,px",
                   "closedrp", "闭[r]p", "box", "modalbox", "□", "closed", "modalclosed"}


def _has_modal_obligation(node, *, tables_only=False):
    if isinstance(node, str):
        return bool(re.search(r"\b[RP](?:\s*\(|\s+[^\W])", node))
    if isinstance(node, Mapping):
        op = _key(node.get("op", ""))
        if op in _TABLE_FORMULAS or op == "call" and node.get("name") in {"P", "R"}:
            return True
        if op in {"forall", "exists"} and not tables_only:
            return True
        return any(_has_modal_obligation(v, tables_only=tables_only) for v in node.values())
    if isinstance(node, (list, tuple)):
        return any(_has_modal_obligation(v, tables_only=tables_only) for v in node)
    return False


def _solve(p, stage, n, k):
    if _has_periphery_obligation(p):
        return _result(ir.VERDICT_UNBOUNDED_DELEGATE)
    schema = p["schema"]
    if p.get("_prop_params"):
        premises, goal = _modal_specs(p)
        bound = frozenset(p["_prop_params"])
        used = _free_vars([*premises, goal])
        if used & bound and all(ir.is_prop_ast(node, bound=bound) for node in (*premises, goal)):
            env = p.get("env", {})
            if not isinstance(env, Mapping):
                raise ValueError("Propositional environment must be a mapping")
            if used - env.keys():
                return _unknown("unbound_proposition")
            if any(type(env[name]) is not bool for name in used):
                raise ValueError("Propositional parameters require Boolean valuations")
            if not all(ir.eval_prop_expr(h, env) for h in premises):
                return _unknown("premise_false")
            return _decision(stage, ir.eval_prop_expr(goal, env), {"env": dict(env)})
    has_modal_tables = any(
        _has_modal_obligation(p.get(key), tables_only=True)
        for key in ("premises", "conclusion", "expr", "prop_expr", "op_check", "ops")
    )
    scalar_scale = _is_scale_problem(p) and not has_modal_tables
    scalar_obligation = scalar_scale or _is_closed_prop_problem(p)
    modal_conclusion = _modal_specs(p)[1]
    modal_schemas = _FORMULA_OPS | _TABLE_FORMULAS | {
        "compile", "refute", "checkclaim", "witness", "bool", "true", "false", "eq", "==", "=", "call"}
    if (has_modal_tables and schema in modal_schemas | _MODAL_KINDS | _SCALE_SCHEMAS
            or not scalar_scale and _has_modal_obligation(modal_conclusion) and schema in modal_schemas):
        return _modal_search(p, stage, n)
    if schema in _MODAL_KINDS:
        if schema == "modal" and scalar_obligation:
            return _scale_check(p, stage)
        return _modal_search(p, stage, n)
    if schema in _SCALE_SCHEMAS or (
        schema in {"eq", "==", "=", "bool", "true", "false", "and", "or", "imp", "iff", "not",
                   "preimp", "refute", "witness", "checkclaim"}
        and scalar_obligation
    ):
        return _scale_check(p, stage)
    size = _size(p)
    if size == 1:
        return _result(ir.TAMPER_SINGLETON)
    if size is not None and size > n:
        return _unknown("carrier_exceeds_bound")
    if stage == "witness" and p.get("R") == []:
        return _result(ir.TAMPER_EMPTY_REL)
    special = _PARAM_KINDS | _SCALE_SCHEMAS | {
        "competingclocks", "clocks", "valobj", "standpoint", "crossspecies",
        "standpointinvariant", "subtrue", "unrestricted",
    }
    if schema not in special and _PROFILE_KINDS.get(schema) not in {"quotient", "cross", "summary"}:
        if p.get("premises"):
            n_states = _size(p)
            if n_states and "P" in p and "R" in p:
                r, bits = _fixed(p, n_states)
                cells = _cell_map(n_states, r, bits)
                holds = all(_truth(_formula(h, n_states, {"_tables": p}), cells) for h in p["premises"])
            else:
                holds = _premises(p, {})
            if not holds:
                return _unknown("premise_false")
    if schema in _PROFILE_KINDS:
        return _profiles(p, stage, _PROFILE_KINDS[schema])
    if schema in {"openfuture", "agef", "lasso", "infinitelasso"}:
        return _graph_check(p, stage, lasso_only="lasso" in schema)
    if schema in {"gfp", "finitegfp", "modalgfp"}:
        return _gfp(p, stage)
    if schema in {"competingclocks", "clocks"}:
        return _clocks(p, stage)
    if schema in _PARAM_KINDS:
        if any(len(p[key]) > n or len(p[key][0]) > n for key in ("law_table", "law")
               if isinstance(p.get(key), (list, tuple)) and p[key]):
            return _unknown("parameter_carrier_exceeds_bound")
        if max(p.get("n_d", 0), p.get("n_v", 0)) > n:
            return _unknown("parameter_carrier_exceeds_bound")
        return _param(p, stage)
    if schema in {"coupledpair", "weightedcoupledpair"}:
        if any(ir.to_exact_int(c.get("carrier", c)["n"], "n") > n for c in p["components"]):
            return _unknown("component_exceeds_bound")
        return _coupled(p, stage)
    if schema == "crossspecies" and "val_obj" not in p and "obs" in p:
        return _profiles(p, stage, "cross")
    if schema in {"valobj", "standpoint", "crossspecies", "standpointinvariant", "subtrue", "unrestricted"}:
        if p.get("val_obj") and max(len(p["val_obj"]), len(p["val_obj"][0])) > n:
            return _unknown("standpoint_carrier_exceeds_bound")
        return _standpoint(p, stage)
    return _unknown("unsupported_schema")


def replay_smt_model(problem, smt_model, stage):
    """Replay a complete assignment. Model fields never change the obligation."""
    checked = target = monitor = None
    try:
        if isinstance(problem, PrcBundle):
            checked = ir.compile_check_bundle(problem)
            target = _select_target_obligation(problem)
            monitor = _decl(problem, ir.RunMonitorDecl, "monitor_id", "run_id")
            result = (replay_smt_model(_problem(problem), smt_model, stage)
                      if checked.ok else checked.to_dict())
            return _with_taint(result, checked, target, monitor)
        if stage not in {"refute", "witness"} or not isinstance(smt_model, Mapping):
            raise ValueError("missing model or query polarity")
        p = dict(problem)
        if p.get("_system_delegates") or _has_periphery_obligation(p):
            return _result(ir.VERDICT_UNBOUNDED_DELEGATE)
        p["schema"] = _key(_pick(p, "schema", "kind", default="modal"))
        if p["schema"] not in _MODAL_KINDS:
            # Non-modal checkers accept fixed tables. Require the complete
            # original finite input for a replay; a solver cannot replace it.
            flat = _fixed_cells(p)
            if flat and flat.keys() == smt_model.keys():
                if not all(type(smt_model[k]) is type(v) and smt_model[k] == v for k, v in flat.items()):
                    raise ValueError("model changes a fixed cell")
            else:
                keys = _replay_keys(p)
                if not keys or set(smt_model) != set(keys):
                    raise ValueError("incomplete fixed structure")
                if not all(_identical(smt_model[k], p[k]) for k in keys):
                    raise ValueError("changed fixed structure")
            result = _solve(p, stage, p.get("bound_n", 4), p.get("bound_k", 8))
        else:
            size = _size(p)
            n = ir.to_exact_int(smt_model.get("n", size), "n")
            if size is not None and n != size or not 2 <= n <= p.get("bound_n", max(4, size or 0)):
                raise _Reject(ir.TAMPER_BOUNDS, "model carrier outside query")
            names = {f"r_{x}_{y}" for x in range(n) for y in range(n)} | {f"p_{x}" for x in range(n)}
            if set(smt_model) - {"n"} == names:
                if any(type(smt_model[key]) is not bool for key in names):
                    raise ValueError("non-Boolean model cell")
                edges = {(s, t) for s in range(n) for t in range(n) if smt_model[f"r_{s}_{t}"]}
                bits = tuple(smt_model[f"p_{x}"] for x in range(n))
            elif set(smt_model) - {"n"} == {"R", "P"}:
                edges = _edges(smt_model["R"], n)
                bits = _bits(smt_model["P"], n)
            else:
                raise ValueError("missing or unexpected finite cells")
            fixed_r, fixed_p = _fixed(p, n)
            if fixed_r is not None and edges != fixed_r or fixed_p is not None and bits != fixed_p:
                raise ValueError("model changes fixed cells")
            open_tables = set()
            hs, c = _modal_nodes(p, n, open_tables)
            fail = _shield(p, n, edges, bits, stage, synthesizing=bool(open_tables))
            if fail:
                return _result(fail)
            cells = _cell_map(n, edges, bits)
            if not all(_truth(h, cells) for h in hs) or _truth(c, cells) != (stage == "witness"):
                raise ValueError("assignment fails query polarity")
            result = _modal_evidence(p, n, edges, bits, stage)
        if result["verdict"] != (ir.VERDICT_REFUTED if stage == "refute" else ir.VERDICT_WITNESS_FOUND):
            raise ValueError("assignment fails exact replay")
        return {**result, "smt_replayed": True}
    except _Reject as exc:
        result = _result(exc.verdict, reason=str(exc))
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        result = _result("REJECTED_TAMPER:SMT_MODEL_REPLAY", reason=str(exc))
    return _with_taint(result, checked, target, monitor)


_identical = ir.same_ir


def _fixed_cells(p):
    if p["schema"] in {"competingclocks", "clocks"}:
        _, vals = _clock_values(p)
        unit = lcm(*(v.denominator for v in vals))
        return {k: int(v * unit) for k, v in zip(_CLOCK_KEYS, vals)}
    if p["schema"] in {"openfuture", "agef"}:
        n, initial, steps, _, _ = _graph(p)
        edges = set(steps)
        # Only represented action labels can contribute edges.
        actions = sorted({a for _, a, _ in edges})
        cells = {f"step_{s}_{a}_{t}": (s, a, t) in edges
                 for s, a, t in product(range(n), actions, range(n))}
        cells.update({f"g_{i}_{s}": s in g for i, g in enumerate(_targets(p, n)) for s in range(n)})
        cells.update({f"initial_{s}": s == initial for s in range(n)})
        return cells
    return {}


def _fixed_script(p, stage):
    cells = _fixed_cells(p)
    if not cells or p.get("premises"):
        return None
    lines = ["(set-option :produce-models true)", "(set-logic QF_LIA)"]
    for name, value in cells.items():
        typ = "Bool" if type(value) is bool else "Int"
        lines.extend((f"(declare-fun {name} () {typ})", f"(assert (= {name} {str(value).lower()}))"))
    if p["schema"] in {"competingclocks", "clocks"}:
        goal = _clock_goal(p)
        if isinstance(goal, Mapping):
            goal = goal.get("op", "exists_escape")
        if _key(goal) not in {"existsescape", "windowopen", "competingclocks"}:
            return None
        expr = "(and " + " ".join(f"(< (+ detect switch) {v})" for v in _CLOCK_KEYS[2:]) + ")"
    else:
        n, _, steps, _, _ = _graph(p)
        gs = _targets(p, n)
        actions = sorted({a for _, a, _ in steps})
        # Warshall recurrence over the union of the action slices.
        for k in range(n + 1):
            for s, t in product(range(n), repeat=2):
                if k == 0:
                    term = _join("or", [s == t, *(f"step_{s}_{a}_{t}" for a in actions)])
                else:
                    j = k - 1
                    term = ("or", f"path_{j}_{s}_{t}", ("and", f"path_{j}_{s}_{j}", f"path_{j}_{j}_{t}"))
                lines.append(f"(define-fun path_{k}_{s}_{t} () Bool {_smt_expr(term)})")
        terms = []
        for s in range(n):
            accessible = _join("or", (("and", f"initial_{i}", f"path_{n}_{i}_{s}") for i in range(n)))
            for i in range(len(gs)):
                future = _join("or", (("and", f"path_{n}_{s}_{t}", f"g_{i}_{t}") for t in range(n)))
                terms.append(("or", ("not", accessible), future))
        expr = _smt_expr(_join("and", terms))
    polarity = expr if stage == "witness" else f"(not {expr})"
    lines.extend([f"(assert {polarity})", "(check-sat)", "(get-value (" + " ".join(cells) + "))", "(exit)"])
    return "\n".join(lines) + "\n"


def _replay_keys(p):
    schema = p["schema"]
    if schema in {"coupledpair", "weightedcoupledpair"}:
        keys = ["components", "allowed", "bound_R", "weights"]
    elif schema in {"competingclocks", "clocks"}:
        keys = ["clocks", "clock", "C", "detect", "switch", "deplete", "lockout", "self_blind"]
    elif schema in _PARAM_KINDS:
        keys = ["law", "Target", "law_table", "target_table", "n_d", "n_v", "premises", "conclusion"]
    elif schema in {"openfuture", "agef", "lasso", "infinitelasso"}:
        keys = ["n", "R", "steps", "s0", "initial", "targets"]
    elif schema in _PROFILE_KINDS:
        keys = ["n", "obs", "live", "J", "P", "C", "Agree", "obs_rel"]
    elif schema in _SCALE_SCHEMAS:
        keys = ["ops", "conclusion", "expr", "prop_expr", "op_check", "left", "right", "scale_sort"]
    else:
        return []
    return [k for k in keys if k in p]


def _smt_script(p, n, stage):
    open_tables = set()
    try:
        hs, c = _modal_nodes(p, n, open_tables)
    except _UnboundedQuantifier:
        return None
    if not open_tables and any(_closed_table_pairs(_modal_specs(p))) and _fixed(p, n) == (None, None):
        return None
    edges, bits = _fixed(p, n)
    cells = _cell_map(n, edges or set(), bits or [False] * n)
    lines = ["(set-option :produce-models true)", "(set-logic QF_UF)"]
    for name, value in cells.items():
        lines.append(f"(declare-fun {name} () Bool)")
        if edges is not None and name.startswith("r") or bits is not None and name.startswith("p"):
            hs.append(name if value else _join("not", [name]))
    if stage == "witness":
        hs.append(_join("or", (name for name in cells if name.startswith("r"))))
    for rel, pred in _guarded_closed_tables(p) if open_tables else ():
        env = {"_tables": p}
        values = [_formula({"op": "at", "state": x, "predicate": pred}, n, env) for x in range(n)]
        hs.extend((_join("or", values), _join("not", [_join("and", values)])))
        hs.append(_join("or", (_join("and", [values[s], _formula(
            {"op": "edge", "rel": rel, "x": s, "y": t}, n, env)])
            for s in range(n) for t in range(n) if s != t)))
    hs.append(c if stage == "witness" else _join("not", [c]))
    lines.extend([f"(assert {_smt_expr(_join('and', hs))})", "(check-sat)",
                  "(get-value (" + " ".join(cells) + "))", "(exit)"])
    return "\n".join(lines) + "\n"


def _polarity(p, stage, n, k, backend):
    exact = _solve(p, stage, n, k)
    if backend is None or exact["exit_code"] in {1, 2, 4} or exact["verdict"] == ir.VERDICT_UNBOUNDED_DELEGATE:
        return exact
    if backend.reason_unavailable:
        if exact["verdict"] == ir.VERDICT_UNDECIDED_BOUNDED:
            exact["reason"] = backend.reason_unavailable
        return exact
    size = _size(p)
    if p["schema"] in _MODAL_KINDS:
        sizes = range(2, n + 1) if size is None else ([size] if 2 <= size <= n else [])
        queries = (({**p, "n": width}, _smt_script(p, width, stage)) for width in sizes)
    elif size is None or size <= n:
        script = _fixed_script(p, stage)
        queries = [(p, script)] if script else []
    else:
        return exact
    for original, script in queries:
        if script is None:
            continue
        try:
            smt = backend.check_sat(script)
        except (OSError, TimeoutError, ValueError, subprocess.SubprocessError) as exc:
            if exact["verdict"] == ir.VERDICT_UNDECIDED_BOUNDED:
                exact["reason"] = str(exc)
            return exact
        if smt.status == "sat":
            replay = replay_smt_model({**original, "bound_n": n, "bound_k": k}, smt.model, stage)
            expected_verdict = ir.VERDICT_REFUTED if stage == "refute" else ir.VERDICT_WITNESS_FOUND
            if exact["verdict"] in {ir.VERDICT_REFUTED, ir.VERDICT_WITNESS_FOUND} and (
                replay["verdict"] != expected_verdict or replay["exit_code"] in {1, 2, 4}
            ):
                return {**exact, "smt_replay_error": replay}
            return replay
        if smt.status in {"unavailable", "timeout", "unknown"}:
            if exact["verdict"] == ir.VERDICT_UNDECIDED_BOUNDED:
                exact["reason"] = smt.reason or smt.status
            if smt.status == "unavailable":
                break
    return exact


def _expected_type(template, w):
    """Derive the requested proposition independently of the source emitter."""
    modal = "Becoming.Kernel.Modal"
    if template == "modal_closed_refutation":
        if w.get("full_cutoff"):
            return (f"(∀ x, ¬ R x x) ∧ (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → ¬ R y x) ∧ "
                    f"{modal}.Closed R P ∧ (∃ x, P x) ∧ ¬ (∀ x, P x)")
        if w.get("mode") == "quotient_blindness":
            return f"Agree u1 u2 ∧ P u1 ∧ ¬ P u2 ∧ {modal}.Closed Agree C ∧ ¬ (∀ u, C u ↔ P u)"
        return f"¬ {modal}.Closed R P"
    if template == "anti_ranking_refutation" and "J" not in w and "le" not in w:
        return f"∀ J : Fin {w['n']} → Fin {w['n']}, ¬ (∀ x y, (J x).val ≤ (J y).val → ∀ ctx, live ctx x → live ctx y)"
    if template == "open_future_trap_refutation":
        return ("Trace proc s0 u s_trap ∧ (fun s => g s = true) ∈ targetList ∧ trap s_trap = true ∧ "
                "(∀ s, trap s = true → g s = false) ∧ Closed (procStepRel proc) (fun s => trap s = true) "
                "∧ ¬ ConstructiveSynthesis.ReflectiveCapture.OpenFuture proc targets s0")
    if template == "coupled_pair_leak_refutation":
        a, b = w["nat_weights"]
        if w.get("scale_sort") == "natEqScale":
            pair = (
                "(pairNetwork D1 D2).pooled natEqScale_interchange"
                if (a, b) == (1, 1)
                else f"(pairNetwork (D1.weighted (natEqWeight {a})) (D2.weighted (natEqWeight {b}))).pooled natEqScale_interchange"
            )
            return f"¬ {modal}.Closed (({pair}).allowedStepRel Allow) (fun p => natEqScale.le (({pair}).storage p) {w['R']})"
        pair = "coupledPair D1 D2" if (a, b) == (1, 1) else f"weightedCoupledPair {a} {b} D1 D2"
        return f"¬ {modal}.Closed (({pair}).allowedStepRel Allow) (fun p => ({pair}).storage p ≤ {w['R']})"
    if template == "scale_refutation":
        sort = str(w.get("scale_sort", "natOrderedScale"))
        op = _SCALE_CMP_MAP[str(w.get("op", "le"))]
        if sort in {"natOrderedScale", "natEqScale"}:
            a = ir.to_exact_int(w["left"], "left")
            b = ir.to_exact_int(w["right"], "right")
        else:
            a = ir.to_exact_int(w["nat_left"], "nat_left")
            b = ir.to_exact_int(w["nat_right"], "nat_right")
        if op in {"ge", "gt"}:
            a, b = b, a
            op = "le" if op == "ge" else "lt"
        lean_scale = "natEqScale" if sort == "natEqScale" else "natOrderedScale"
        if op == "le":
            return f"¬ {lean_scale}.le {a} {b}"
        if op == "lt":
            if sort == "natEqScale":
                return f"¬ (natEqScale.le {a} {b} ∧ ¬ natEqScale.le {b} {a})"
            return f"¬ ({a} < {b})"
        return f"¬ ({a} = {b})"
    firewall_sig = (
        "¬ (∀ x y, law x y → Target y)"
        if (w.get("target_arity") == 1 or str(w.get("theorem", "")).endswith("cannot_entail"))
        else "¬ (∀ x y, law x y → Target x y)"
    )
    return {
        "anti_ranking_refutation": "¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)",
        "firewall2_cannot_entail": firewall_sig,
        "competing_clocks_refutation": "¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π",
    }[template]


def _verify(result, root):
    template = result.get("template_kind")
    if result["verdict"] != ir.VERDICT_REFUTED or not template:
        return result
    w = dict(result["witness"])
    try:
        source, signature = lean_witness.build_fin_witness_lean(template, w)
        expected = _expected_type(template, w)
        if signature.split() != expected.split():
            return _result("TYPE_ORACLE_MISMATCH", witness=result["witness"], expected_signature=expected)
        report = lean_witness.verify_lean_witness_source(source, expected_signature=expected, repo_root=root)
    except (ValueError, OSError, subprocess.SubprocessError, KeyError, TypeError) as exc:
        return _result("LEAN_VERIFICATION_FAILED", reason=str(exc), witness=result["witness"])
    if report.get("verified") is not True:
        verdict = report.get("verdict")
        if verdict not in {"TYPE_ORACLE_MISMATCH", "AXIOM_LEAK_DETECTED"}:
            verdict = "LEAN_VERIFICATION_FAILED"
        return {**result, **_result(verdict), "lean_verification": report}
    return {**result, "lean_source": source, "lean_verification": report}


def _reading(bundle, verify_lean, root, smt_mode: str = "auto", *, bound_n: int = 4, bound_k: int = 8):
    siblings = dict(bundle.query.get("sub_verdicts", {}))
    if "sub_ids" in bundle.query:
        obligations = bundle.raw.get("subcases", bundle.query.get("obligations", {}))
        for key in _seq(bundle.query["sub_ids"]):
            if key in obligations:
                child = ir.parse_prc_bundle(obligations[key])
            else:
                from .prc_cases import load_golden_bundle

                child = load_golden_bundle(key)
            if child.stage not in {"witness", "refute"}:
                raise ValueError("reading requires a solving obligation")
            answer = evaluate_target_b(child, verify_lean=verify_lean, repo_root=root, smt_mode=smt_mode,
                                       bound_n=bound_n, bound_k=bound_k)
            if answer["exit_code"] in (1, 2, 4):
                return answer
            siblings[key] = answer["verdict"]
    return ir.evaluate_reading_lock(bundle, sub_verdicts=siblings)


def _with_taint(result, checked, *targets):
    values = {name for target in targets if target and checked for name in checked.v_set_map.get(target.id, ())}
    return {**result, "taint": sorted(values)} if values else result


def evaluate_target_b(bundle: PrcBundle, *, bound_n: int = 4, bound_k: int = 8,
                      smt_mode: str = "auto", smt_backend: SolverBackend | None = None,
                      verify_lean: bool = True, repo_root: Path | None = None) -> dict[str, Any]:
    """Check the requested polarity with bounded finite evidence."""
    stage = bundle.stage
    selected_target = selected_monitor = checked = None
    def finish(result):
        return _with_taint(result, checked, selected_target, selected_monitor)
    try:
        candidates = [d for d in bundle.declarations if isinstance(d, (ir.LawDecl, ir.ClaimDecl))]
        if (stage not in {"reading_lock", "compiler_typecheck", "schema_check"} or len(candidates) <= 1
                or any(src.keys() & _OBLIGATION_SELECTORS.keys() for src in ir.query_selector_sources(bundle))):
            selected_target = ir.select_obligation_decl(bundle)
        selected_monitor = _decl(bundle, ir.RunMonitorDecl, "monitor_id", "run_id", require_unique=False)
        # Declaration mutations are invalid inputs even when the substituted
        # expression would also fail the static proposition parser.
        p = _problem(bundle) if stage in {"check_claim", "witness", "refute", "ablation", "witness_verify"} else None
        checked = ir.compile_check_bundle(bundle)
        if not checked.ok:
            # The certificate evaluates the rejected entailment itself. All
            # unrelated static errors still block its evaluation.
            cert_request = stage == "refute" and p is not None and p["schema"] in _PARAM_KINDS
            law = selected_target
            if not cert_request or not isinstance(law, ir.LawDecl) or law.target_stratum != "S3":
                return finish(checked.to_dict())
            diagnostic_law = replace(law, target_stratum=None)
            diagnostic_bundle = replace(bundle, declarations=tuple(
                diagnostic_law if d is law else d for d in bundle.declarations),
                by_id={**bundle.by_id, law.id: diagnostic_law})
            remaining = ir.compile_check_bundle(diagnostic_bundle)
            if not remaining.ok:
                return finish(remaining.to_dict())
        if stage == "reading_lock":
            return finish(_reading(bundle, verify_lean, repo_root, smt_mode=smt_mode, bound_n=bound_n, bound_k=bound_k))
        if stage in {"compiler_typecheck", "schema_check"}:
            if stage == "compiler_typecheck" and (
                _key(_pick(bundle.query, "schema", "kind")) in _PARAM_KINDS or
                isinstance(selected_target, ir.LawDecl) and selected_target.param_indep_cert is not None
            ):
                return finish(_result(ir.COMPILE_ERR_SMUGGLE))
            return finish(checked.to_dict())
        if p is None:
            p = _problem(bundle)
        special_stage = stage in {"ablation", "witness_verify"} or p["schema"] in {"twintrace", "twinprefix"}
        if (p["_system_delegates"] or special_stage and _has_periphery_obligation(p)
                or p.get("is_unbounded_diagonal") is True and p.get("moves_present") is True
                or p.get("is_continuous_periphery") is True or p.get("higher_order_nonmonotone_gfp") is True
                or p.get("scale_sort") == "realPeriphery"):
            return finish(_result(ir.VERDICT_UNBOUNDED_DELEGATE))
        n = min(ir.to_exact_int(bound_n, "bound_n"), ir.to_exact_int(p.get("bound_n", bound_n), "bound_n"))
        k = min(ir.to_exact_int(bound_k, "bound_k"), ir.to_exact_int(p.get("bound_k", bound_k), "bound_k"))
        if n < 1 or k < 0 or smt_mode not in {"auto", "on", "off", "z3", "cvc5", "yices", "yices-smt2"}:
            raise ValueError("invalid search bounds or solver mode")
        if stage == "ablation":
            return finish(ablation_report(p, n, k))
        if stage == "witness_verify":
            return finish(verify_trap_witness(p))
        if stage not in {"check_claim", "witness", "refute"}:
            raise ValueError("unsupported solving stage")
        backend = None
        if smt_mode != "off" and p.get("smt") != "off":
            preferred = None if smt_mode in {"auto", "on"} else smt_mode
            backend = smt_backend if smt_backend is not None else SmtLib2SubprocessBackend(preferred)
        polarity = "refute" if stage == "check_claim" else stage
        if p["schema"] in {"twintrace", "twinprefix"}:
            return finish({**_twin(bundle, polarity, k), "bound_n": n, "bound_k": k})
        result = _polarity(p, polarity, n, k, backend)
        if stage == "check_claim" and result["verdict"] == ir.VERDICT_UNDECIDED_BOUNDED:
            result = _polarity(p, "witness", n, k, backend)
        if verify_lean:
            result = _verify(result, repo_root)
        return finish({**result, "bound_n": n, "bound_k": k})
    except (ir.PrcCompileError, _Reject) as exc:
        return finish(_result(exc.code if isinstance(exc, ir.PrcCompileError) else exc.verdict, reason=str(exc)))
    except (ValueError, KeyError, TypeError, IndexError) as exc:
        return finish(_result("INVALID_INPUT", reason=str(exc)))
