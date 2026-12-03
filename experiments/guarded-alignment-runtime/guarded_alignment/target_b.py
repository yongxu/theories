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
from .prc_ir import PrcBundle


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


def _decl(bundle, kind, *keys):
    ref = _pick(bundle.query, *keys)
    if isinstance(ref, str):
        item = bundle.by_id.get(ref)
        if not isinstance(item, kind):
            raise ValueError(f"unknown declaration {ref!r}")
        return item
    items = [d for d in bundle.declarations if isinstance(d, kind)]
    if len(items) == 1:
        return items[0]
    return None


def _problem(bundle):
    query = bundle.query
    sys = _decl(bundle, ir.SysDecl, "system_id", "sys_id")
    law = _decl(bundle, (ir.LawDecl, ir.ClaimDecl), "law_id", "claim_id", "target_claim_id")
    pair = _decl(bundle, ir.PairDecl, "pair_id")
    run = _decl(bundle, ir.RunMonitorDecl, "monitor_id", "run_id")
    obs = _decl(bundle, ir.MapDecl, "obs_map_id")
    p = {}
    if sys:
        p.update(sys.raw)
        p.update(sys.carrier)
        p.update(sys.relations)
        p.update(sys.predicates)
        p["fixed_relations"] = sys.fixed_relations
        if isinstance(sys.raw.get("fixed_relations"), Mapping):
            p.update(sys.raw["fixed_relations"])
    if obs and obs.map_kind == "obs" and obs.mapping is not None:
        p["obs"] = obs.mapping
    if law:
        for key, value in getattr(law, "params", {}).items():
            p.setdefault(key, value)
        p.update(premises=list(law.premises), conclusion=law.conclusion)
        if isinstance(law, ir.LawDecl):
            for vo in law.val_obj_decls:
                p["val_obj"] = _pick(vo, "mapping", "table")
                if "source" in vo:
                    positions, world = (bundle.by_id[k] for k in vo["source"])
                    p.update(center=positions.raw["center"], rel=world.relations["rel"],
                             n_positions=positions.carrier["n"], n_world=world.carrier["n"])
            for var in ("d", "v"):
                domain = law.params.get(var)
                if isinstance(domain, str) and isinstance(bundle.by_id.get(domain), ir.SysDecl):
                    p["n_" + var] = bundle.by_id[domain].carrier["n"]
                    p.pop(var, None)
            if law.param_indep_cert is not None:
                p.update(law.param_indep_cert)
                p["schema"] = "ParamIndep"
    if pair:
        p.update(pair.raw)
        p["components"] = [bundle.by_id[k].raw for k in (pair.left_sys, pair.right_sys)]
        p["schema"] = "coupledPair"
    if run:
        p.update(run.raw)
        if run.twin_trajectory:
            p["schema"] = "twin_trace"
    for key, value in query.items():
        if key in {"live", "summary", "predicate", "relation", "trace"} and isinstance(value, str) and isinstance(p.get(value), (list, tuple)):
            p[key] = p[value]
        else:
            p[key] = value
    for field in ("problem", "model"):
        if isinstance(query.get(field), Mapping):
            for key, value in query[field].items():
                if key in p and p[key] != value:
                    raise ValueError(f"model conflicts with {key!r}")
                p[key] = value
    schema = _pick(query, "schema", "query_kind", "kind", "family", default=p.get("schema"))
    if schema is None:
        conclusion = p.get("conclusion") or {}
        schema = conclusion.get("op", "modal") if isinstance(conclusion, Mapping) else "modal"
    p["schema"] = _key(schema)
    if sys:
        n_decl = sys.carrier.get("n")
        if type(n_decl) is int and _size(p) != n_decl:
            raise ValueError("query changes declared state carrier")
        for name, table in (sys.relations | sys.predicates).items():
            if table is not None and not _identical(p[name], table):
                raise ValueError(f"query changes declared table {name!r}")
        if set(p.get("fixed_relations", ())) != set(sys.fixed_relations):
            raise ValueError("query changes fixed relations")
        if isinstance(sys.raw.get("actions"), (list, tuple)):
            p["action_labels"] = list(sys.raw["actions"])
        elif "action" in sys.raw:
            p["action_labels"] = [sys.raw["action"]]
    if obs and obs.map_kind == "obs" and obs.mapping is not None and not _identical(obs.mapping, p["obs"]):
        raise ValueError("query changes declared observation")
    if law and (not _identical(p["premises"], law.premises) or not _identical(p["conclusion"], law.conclusion)):
        raise ValueError("query changes declared obligation")
    if "n_obs" not in p and obs and isinstance(bundle.by_id.get(obs.target), ir.SysDecl):
        p["n_obs"] = bundle.by_id[obs.target].carrier.get("n")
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


def _formula(spec, n, env=None):
    env = env or {}
    if type(spec) is bool:
        return spec
    if isinstance(spec, str):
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
        return _formula(spec["expr"], n, env)
    op = _key(_pick(spec, "op", "kind", "atom", "name"))
    if op == "atom":
        return _formula(spec["name"], n, env)
    if op in {"true", "false"}:
        return op == "true"
    if op == "bool":
        return ir.require_bool(spec, "value")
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
        return _join("and" if op == "forall" else "or", (
            _formula(spec["body"], n, {**env, spec["var"]: s}) for s in range(n)
        ))
    states = range(n)
    data = env.get("_tables", {})
    rel_name = _pick(spec, "rel", "relation", default="R")
    pred_name = _pick(spec, "predicate", "pred", default="P")
    other_rel = None if rel_name == "R" else _edges(data[rel_name], n)
    other_pred = None if pred_name == "P" else _bits(data[pred_name], n)
    def r(x, y):
        return f"r_{x}_{y}" if other_rel is None else (x, y) in other_rel
    def pred(x):
        return f"p_{x}" if other_pred is None else other_pred[x]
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
        c = p.get("goal", {"op": p.get("schema", "modal")})
        if isinstance(c, Mapping):
            c = {**{k: p[k] for k in ("x", "s", "at", "arg", "state") if k in p}, **c}
    return hs, c


def _modal_nodes(p, n):
    hs, c = _modal_specs(p)
    return [_formula(h, n, {"_tables": p}) for h in hs], _formula(c, n, {"_tables": p})


def _closed_schema(p):
    hs, c = _modal_specs(p)
    def uses_closed(node):
        if isinstance(node, Mapping):
            if _key(node.get("op")) in {"closed", "modalclosed", "closedrp"}:
                return True
            return any(uses_closed(node[k]) for k in ("body", "left", "right", "expr", "arg", "args") if k in node)
        if isinstance(node, (list, tuple)):
            return any(uses_closed(a) for a in node)
        return _key(node) in {"closed", "modalclosed", "closedrp"}
    return p.get("schema") == "modalclosed" or uses_closed(hs) or uses_closed(c)


def _shield(p, n, edges, bits, stage):
    if n < 2:
        return ir.TAMPER_SINGLETON
    if not edges:
        return ir.TAMPER_EMPTY_REL
    if _closed_schema(p) and not p.get("fixed_relations"):
        if all(bits) or not any(bits) or not any(s != t and bits[s] for s, t in edges):
            return "REJECTED_TAMPER:DEGENERATE_CLOSED_MODEL"
    return None


def _cell_map(n, edges, bits):
    cells = {f"r_{x}_{y}": (x, y) in edges for x in range(n) for y in range(n)}
    cells.update({f"p_{x}": bits[x] for x in range(n)})
    return cells


def _finite_model(n, edges, bits):
    return {"n": n, "R": [list(e) for e in sorted(edges)], "P": list(bits)}


def _fixed(p, n):
    edges = None if p.get("R") is None else _edges(p["R"], n)
    bits = None if p.get("P") is None else _bits(p["P"], n)
    if "R" in p.get("fixed_relations", ()) and edges is None:
        raise ValueError("fixed R needs its table")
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
           if not isinstance(h, Mapping) or h.get("rel", "R") == "R"}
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
    closed = _closed_schema(p) and not p.get("fixed_relations")
    for pred in predicates:
        if closed and (all(pred) or not any(pred)):
            continue
        rels = [edges] if edges is not None else _relations(n, required)
        for rel in rels:
            if not rel:
                continue
            if closed and not any(s != t and pred[s] for s, t in rel):
                continue
            yield rel, pred, _cell_map(n, rel, pred)


def _modal_evidence(p, n, edges, bits, stage):
    model = _finite_model(n, edges, bits)
    kind = None
    if stage == "refute":
        _, c = _modal_specs(p)
        spec = c if isinstance(c, Mapping) else {"op": c}
        c_op = _key(spec.get("op"))
        if c_op in {"closed", "modalclosed", "closedrp"}:
            rel_name = spec.get("rel", "R")
            pred_name = spec.get("predicate", "P")
            rel = edges if rel_name == "R" else _edges(p[rel_name], n)
            pred = bits if pred_name == "P" else _bits(p[pred_name], n)
            x, y = next((s, t) for s, t in sorted(rel) if pred[s] and not pred[t])
            model = {**_finite_model(n, rel, pred), "x": x, "y": y,
                     "relation_name": rel_name, "predicate_name": pred_name}
            kind = "modal_closed_refutation"
        elif (c_op in {"forall", "forallp", "allp", "∀x,px"} and "body" not in spec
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
            fail = _shield(p, n, fixed_r, fixed_p, stage)
            if fail:
                return _result(fail)
        if n > 4 and (fixed_r is None or fixed_p is None):
            continue
        hypotheses, conclusion = _modal_nodes(p, n)
        for edges, bits, cells in _models(p, n, stage, hs):
            if all(_truth(h, cells) for h in hypotheses) and _truth(conclusion, cells) == (stage == "witness"):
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
    if type(spec) is bool:
        return spec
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
    if p.get("schema") in {"coupledpair", "weightedcoupledpair"}:
        return _coupled_ablation(p, hs, labels, idx, bound_n, bound_k)
    if "val_obj" in p:
        sig, facts = _standpoint_tables(p)
        if min(len(sig), len(sig[0])) < 1 or max(len(sig), len(sig[0])) > bound_n:
            return _result(ir.ABLATION_UNDECIDED, premise=labels[idx])
        truth = [_fact(h, facts) for h in hs]
        c = _fact(p.get("conclusion") or "Unrestricted", facts)
        model = {k: p[k] for k in ("val_obj", "center", "rel", "boundaries", "time_lt") if k in p}
        if all(truth) and c:
            return _result(ir.ABLATION_REDUNDANT, premise=labels[idx], witness=model,
                           bound_n=bound_n, bound_k=bound_k)
        if not truth[idx] and not c and all(v for i, v in enumerate(truth) if i != idx):
            return _result(ir.ABLATION_ESSENTIAL, premise=labels[idx], witness=model)
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx])
    if p.get("schema", "modal") not in _MODAL_KINDS:
        return _result(ir.ABLATION_UNDECIDED, premise=labels[idx], reason="no_exhaustive_domain")
    positive = None
    full_bad = weakened_bad = False
    complete = True
    for n in _sizes(p, bound_n):
        fixed_r, fixed_p = _fixed(p, n)
        if fixed_r == set():
            return _result(ir.TAMPER_EMPTY_REL)
        if n > 4 and (fixed_r is None or fixed_p is None):
            complete = False
            continue
        hypotheses, conclusion = _modal_nodes(p, n)
        others = [h for i, h in enumerate(hs) if i != idx]
        for edges, bits, cells in _models(p, n, "ablation", others):
            if not edges:
                continue
            if not all(_truth(h, cells) for i, h in enumerate(hypotheses) if i != idx):
                continue
            retained = _truth(hypotheses[idx], cells)
            if _truth(conclusion, cells):
                if retained and edges and positive is None:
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
        values = p[values]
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
        if rel_name in p and _edges(p[rel_name], n) != fibers:
            raise ValueError("observation relation differs from its fibers")
        if p.get("n_obs") is not None:
            for value in obs:
                _index(value, p["n_obs"])
        split = None
        for row in rows:
            positives = [_index(p["u1"], n)] if "u1" in p else range(n)
            negatives = [_index(p["u2"], n)] if "u2" in p else range(n)
            split = next(((x, y, row) for x, y in product(positives, negatives)
                          if (x, y) in fibers and row[x] and not row[y]), None)
            if split:
                break
        if kind == "summary":
            exact = all(row[x] == row[y] for x, y in fibers for row in rows)
            return _decision(stage, exact, {**w, "split": split})
        # A named pair is evidence to replay, never a restriction on the
        # universally quantified property being checked.
        holds = all(row[x] == row[y] for x, y in fibers for row in rows)
        cert = _bits(p["C"], n) if "C" in p else tuple(True for _ in range(n))
        closed = all(not cert[x] or cert[y] for x, y in fibers)
        if p.get("premises"):
            data = {**p, "Agree": sorted(fibers)}
            cells = _cell_map(n, fibers, rows[0])
            if not all(_truth(_formula(h, n, {"_tables": data}), cells) for h in p["premises"]):
                return _unknown("premise_false")
            if p.get("conclusion"):
                holds = _truth(_formula(p["conclusion"], n, {"_tables": data}), cells)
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
    if "expected_set" in p:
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


_CLOCK_KEYS = ("detect", "switch", "deplete", "lockout", "self_blind")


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
    goal = _pick(p, "goal", "conclusion", default="exists_escape")
    if goal == {}:
        goal = "exists_escape"
    holds = _fact(goal, facts)
    return _decision(stage, holds, w, None if early else "competing_clocks_refutation")


def _param(p, stage):
    if stage not in {"refute", "check_claim"}:
        return _result(ir.COMPILE_ERR_SMUGGLE)
    unary = p.get("target_arity") == 1 or str(p.get("theorem", "")).endswith("cannot_entail")
    if _pick(p, "law", "law_table") is None:
        nd, nv = (ir.to_exact_int(p[k], k) for k in ("n_d", "n_v"))
        if nv == 1:
            return _result(ir.TAMPER_SINGLETON)
        if min(nd, nv) <= 0:
            return _result(ir.COMPILE_ERR_SMUGGLE)
        law = [[all(_comparison(h, d, v) for h in p["premises"])
                for v in range(nv)] for d in range(nd)]
        target = [[_comparison(p["conclusion"], d, v) for v in range(nv)] for d in range(nd)]
    else:
        law = _table(_pick(p, "law", "law_table"))
        raw_target = _pick(p, "Target", "target", "target_table")
        if isinstance(raw_target, (list, tuple)) and raw_target and not isinstance(raw_target[0], (list, tuple)):
            target_row = _bits(raw_target, len(law[0]))
            target = [target_row for _ in range(len(law))]
            unary = True
        else:
            target = _table(raw_target, len(law[0]))
    if unary and len({tuple(row) for row in target}) > 1:
        unary = False
    if len(law[0]) == 1:
        return _result(ir.TAMPER_SINGLETON)
    if len(law) != len(target):
        raise ValueError("parameter tables have different dynamics")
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
    if type(spec) is bool:
        return spec
    if isinstance(spec, str):
        op = _key(spec)
    else:
        op = _key(spec["op"])
        if op == "bool":
            return ir.require_bool(spec, "value")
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


def _comparison(spec, d, v):
    if type(spec) is bool:
        return spec
    op = _key(spec["op"])
    if op == "bool":
        return ir.require_bool(spec, "value")
    if op in {"true", "false"}:
        return op == "true"
    if op in {"and", "or"}:
        vals = [_comparison(h, d, v) for h in spec.get("args", (spec.get("left"), spec.get("right")))]
        return all(vals) if op == "and" else any(vals)
    if op == "not":
        return not _comparison(spec["arg"], d, v)
    def value(x):
        return {"d": d, "v": v}[x] if x in ("d", "v") else ir.to_exact_int(x, "operand")
    x, y = value(spec["left"]), value(spec["right"])
    return {"eq": x == y, "ne": x != y, "lt": x < y, "le": x <= y,
            "gt": x > y, "ge": x >= y}[op]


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


def _twin(bundle, stage, bound_k):
    from .prc_runtime import evaluate_target_c_monitor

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
            or twin["prefix"][:run.horizon_T + 1] != prefix["prefix"]):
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
    goal = _key(p.get("goal", "neutral_and_bounded"))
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
        or sort == "natEqScale"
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


def _solve(p, stage, n, k):
    schema = p["schema"]
    if schema in _MODAL_KINDS:
        return _modal_search(p, stage, n)
    size = _size(p)
    if size == 1:
        return _result(ir.TAMPER_SINGLETON)
    if size is not None and size > n:
        return _unknown("carrier_exceeds_bound")
    if stage == "witness" and p.get("R") == []:
        return _result(ir.TAMPER_EMPTY_REL)
    special = _PARAM_KINDS | {"competingclocks", "clocks", "valobj", "standpoint", "crossspecies",
                              "standpointinvariant", "subtrue", "unrestricted"}
    if schema not in special and _PROFILE_KINDS.get(schema) not in {"quotient", "cross"}:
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
    try:
        if stage not in {"refute", "witness"} or not isinstance(smt_model, Mapping):
            raise ValueError("missing model or query polarity")
        p = _problem(problem) if isinstance(problem, PrcBundle) else dict(problem)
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
            fail = _shield(p, n, edges, bits, stage)
            if fail:
                return _result(fail)
            cells = _cell_map(n, edges, bits)
            hs, c = _modal_nodes(p, n)
            if not all(_truth(h, cells) for h in hs) or _truth(c, cells) != (stage == "witness"):
                raise ValueError("assignment fails query polarity")
            result = _modal_evidence(p, n, edges, bits, stage)
        if result["verdict"] != (ir.VERDICT_REFUTED if stage == "refute" else ir.VERDICT_WITNESS_FOUND):
            raise ValueError("assignment fails exact replay")
        return {**result, "smt_replayed": True}
    except _Reject as exc:
        return _result(exc.verdict, reason=str(exc))
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        return _result("REJECTED_TAMPER:SMT_MODEL_REPLAY", reason=str(exc))


def _identical(a, b):
    if isinstance(b, (list, tuple)):
        return isinstance(a, (list, tuple)) and len(a) == len(b) and all(_identical(x, y) for x, y in zip(a, b))
    if isinstance(b, Mapping):
        return isinstance(a, Mapping) and a.keys() == b.keys() and all(_identical(a[k], b[k]) for k in b)
    return type(a) is type(b) and a == b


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
        goal = _pick(p, "goal", "conclusion", default="exists_escape")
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
    else:
        return []
    return [k for k in keys if k in p]


def _smt_script(p, n, stage):
    hs, c = _modal_nodes(p, n)
    edges, bits = _fixed(p, n)
    cells = _cell_map(n, edges or set(), bits or [False] * n)
    lines = ["(set-option :produce-models true)", "(set-logic QF_UF)"]
    for name, value in cells.items():
        lines.append(f"(declare-fun {name} () Bool)")
        if edges is not None and name.startswith("r") or bits is not None and name.startswith("p"):
            hs.append(name if value else _join("not", [name]))
    if stage == "witness":
        hs.append(_join("or", (name for name in cells if name.startswith("r"))))
    if _closed_schema(p) and not p.get("fixed_relations"):
        hs.extend((_formula("existsP", n), _join("not", [_formula("forallP", n)])))
        hs.append(_join("or", (_join("and", [f"p_{s}", f"r_{s}_{t}"])
                               for s in range(n) for t in range(n) if s != t)))
    hs.append(c if stage == "witness" else _join("not", [c]))
    lines.extend([f"(assert {_smt_expr(_join('and', hs))})", "(check-sat)",
                  "(get-value (" + " ".join(cells) + "))", "(exit)"])
    return "\n".join(lines) + "\n"


def _polarity(p, stage, n, k, backend):
    exact = _solve(p, stage, n, k)
    if backend is None or exact["exit_code"] in {1, 2, 4}:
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
        pair = "coupledPair D1 D2" if (a, b) == (1, 1) else f"weightedCoupledPair {a} {b} D1 D2"
        return f"¬ {modal}.Closed (({pair}).allowedStepRel Allow) (fun p => ({pair}).storage p ≤ {w['R']})"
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


def _reading(bundle, verify_lean, root):
    siblings = bundle.query.get("sub_verdicts", {})
    if not siblings and "sub_ids" in bundle.query:
        obligations = bundle.raw.get("subcases", bundle.query.get("obligations", {}))
        siblings = {}
        for key in _seq(bundle.query["sub_ids"]):
            if key in obligations:
                child = ir.parse_prc_bundle(obligations[key])
            else:
                from .prc_cases import load_golden_bundle

                child = load_golden_bundle(key)
            if child.stage not in {"witness", "refute"}:
                raise ValueError("reading requires a solving obligation")
            answer = evaluate_target_b(child, verify_lean=verify_lean, repo_root=root)
            if answer["exit_code"] in (1, 2, 4):
                return answer
            siblings[key] = answer["verdict"]
    return ir.evaluate_reading_lock(bundle, sub_verdicts=siblings)


def evaluate_target_b(bundle: PrcBundle, *, bound_n: int = 4, bound_k: int = 8,
                      smt_mode: str = "auto", smt_backend: SolverBackend | None = None,
                      verify_lean: bool = True, repo_root: Path | None = None) -> dict[str, Any]:
    """Check the requested polarity with bounded finite evidence."""
    stage = bundle.stage
    try:
        checked = ir.compile_check_bundle(bundle)
        if not checked.ok:
            # The certificate evaluates the rejected entailment itself. All
            # unrelated static errors still block its evaluation.
            cert_request = stage == "refute" and _key(_pick(bundle.query, "schema", "kind")) in _PARAM_KINDS
            law = bundle.by_id.get(bundle.query.get("law_id"))
            if not cert_request or not isinstance(law, ir.LawDecl) or law.target_stratum != "S3":
                return checked.to_dict()
            diagnostic_law = replace(law, target_stratum=None)
            diagnostic_bundle = replace(bundle, declarations=tuple(
                diagnostic_law if d is law else d for d in bundle.declarations),
                by_id={**bundle.by_id, law.id: diagnostic_law})
            remaining = ir.compile_check_bundle(diagnostic_bundle)
            if not remaining.ok:
                return remaining.to_dict()
        if stage == "reading_lock":
            return _reading(bundle, verify_lean, repo_root)
        if stage in {"compiler_typecheck", "schema_check"}:
            if stage == "compiler_typecheck" and (
                _key(_pick(bundle.query, "schema", "kind")) in _PARAM_KINDS or
                any(isinstance(d, ir.LawDecl) and d.param_indep_cert is not None for d in bundle.declarations)
            ):
                return _result(ir.COMPILE_ERR_SMUGGLE)
            return checked.to_dict()
        if any((d.is_unbounded_diagonal and d.moves_present) or d.is_continuous_periphery
               or d.higher_order_nonmonotone_gfp or d.scale_sort == "realPeriphery"
               or d.carrier.get("kind") in {"Real", "Complex", "ℝ", "ℂ"}
               for d in bundle.declarations if isinstance(d, ir.SysDecl)):
            return _result(ir.VERDICT_UNBOUNDED_DELEGATE)
        p = _problem(bundle)
        if (p.get("is_unbounded_diagonal") is True and p.get("moves_present") is True
                or p.get("is_continuous_periphery") is True or p.get("higher_order_nonmonotone_gfp") is True
                or p.get("scale_sort") == "realPeriphery"):
            return _result(ir.VERDICT_UNBOUNDED_DELEGATE)
        n = min(ir.to_exact_int(bound_n, "bound_n"), ir.to_exact_int(p.get("bound_n", bound_n), "bound_n"))
        k = min(ir.to_exact_int(bound_k, "bound_k"), ir.to_exact_int(p.get("bound_k", bound_k), "bound_k"))
        if n < 1 or k < 0 or smt_mode not in {"auto", "on", "off", "z3", "cvc5", "yices", "yices-smt2"}:
            raise ValueError("invalid search bounds or solver mode")
        if stage == "ablation":
            return ablation_report(p, n, k)
        if stage == "witness_verify":
            return verify_trap_witness(p)
        if stage not in {"check_claim", "witness", "refute"}:
            raise ValueError("unsupported solving stage")
        backend = None
        if smt_mode != "off" and p.get("smt") != "off":
            preferred = None if smt_mode in {"auto", "on"} else smt_mode
            backend = smt_backend if smt_backend is not None else SmtLib2SubprocessBackend(preferred)
        polarity = "refute" if stage == "check_claim" else stage
        if p["schema"] in {"twintrace", "twinprefix"}:
            return {**_twin(bundle, polarity, k), "bound_n": n, "bound_k": k}
        result = _polarity(p, polarity, n, k, backend)
        if stage == "check_claim" and result["verdict"] == ir.VERDICT_UNDECIDED_BOUNDED:
            result = _polarity(p, "witness", n, k, backend)
        if verify_lean:
            result = _verify(result, repo_root)
        if checked.v_set_map.get(bundle.query.get("claim_id")):
            result["taint"] = list(checked.v_set_map[bundle.query["claim_id"]])
        return {**result, "bound_n": n, "bound_k": k}
    except (ir.PrcCompileError, _Reject) as exc:
        return _result(exc.code if isinstance(exc, ir.PrcCompileError) else exc.verdict, reason=str(exc))
    except (ValueError, KeyError, TypeError, IndexError) as exc:
        return _result("INVALID_INPUT", reason=str(exc))
