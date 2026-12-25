#!/usr/bin/env python3
"""Declarative Bridge Synthesizer for `wen/bridges/general/`.

Reads compact declarative JSON specs (`wen-bridge-spec/v1`) together with the
exported `GeneralCorpus.lean` cones (parsing exact namespaces, universe
parameters, binders, and theorem types via a recursive-descent parser) and
synthesizes complete, zero-axiom, anti-cheating `WenBridges.General.<Module>`
Lean 4 bridge files passing `WenBridges.General.Guard.run`.

Stdlib-only and safe under `python3 -B -O` (no `assert` used for validation).

Usage:
  python3 -B -O wen/bridges/general/synth_bridge.py --spec <spec.json> [--out <file.lean>]
  python3 -B -O wen/bridges/general/synth_bridge.py --all
  python3 -B -O wen/bridges/general/synth_bridge.py --all --check
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
from typing import Dict, List, Optional, Sequence, Tuple, Union


HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
DEFAULT_CORPUS = HERE / "export" / "GeneralCorpus.lean"
DEFAULT_SPECS_DIR = HERE / "specs"


class SpecError(ValueError):
    """Raised when a declarative bridge spec or target cone is invalid."""


# ---------------------------------------------------------------------------
# AST & recursive-descent parser for GeneralCorpus.lean exported Lean terms
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Const:
    name: str
    levels: Tuple[str, ...] = ()


@dataclass(frozen=True)
class Sort:
    level: str


@dataclass(frozen=True)
class Forall:
    binder: str
    domain: "Expr"
    body: "Expr"


@dataclass(frozen=True)
class Lam:
    binder: str
    domain: "Expr"
    body: "Expr"


@dataclass(frozen=True)
class App:
    fn: "Expr"
    args: Tuple["Expr", ...]


Expr = Union[Var, Const, Sort, Forall, Lam, App]


def _tokenize_lean_expr(src: str) -> List[str]:
    tokens: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch.isspace():
            i += 1
            continue
        if ch in "(),:{}":
            tokens.append(ch)
            i += 1
            continue
        if src.startswith("=>", i):
            tokens.append("=>")
            i += 2
            continue
        if src.startswith(".{", i):
            j = src.find("}", i + 2)
            if j == -1:
                raise SpecError("unterminated universe level list in expression")
            tokens.append(src[i : j + 1])
            i = j + 1
            continue
        if ch in "+*":
            tokens.append(ch)
            i += 1
            continue
        j = i
        while j < n and not src[j].isspace() and src[j] not in "(),:{}+*":
            if src.startswith("=>", j) or src.startswith(".{", j):
                break
            j += 1
        if j == i:
            raise SpecError(f"unexpected character {ch!r} in Lean expression")
        tokens.append(src[i:j])
        i = j
    return tokens


class _ExprParser:
    def __init__(self, tokens: Sequence[str]):
        self.tokens = tokens
        self.pos = 0

    def peek(self) -> Optional[str]:
        if self.pos >= len(self.tokens):
            return None
        return self.tokens[self.pos]

    def pop(self) -> str:
        if self.pos >= len(self.tokens):
            raise SpecError("unexpected end of Lean expression")
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def expect(self, tok: str) -> None:
        got = self.pop()
        if got != tok:
            raise SpecError(f"expected {tok!r}, got {got!r}")

    def parse_level_balanced(self) -> str:
        parts: List[str] = []
        depth = 0
        while True:
            tok = self.peek()
            if tok is None:
                break
            if tok == "(":
                depth += 1
                parts.append(self.pop())
            elif tok == ")":
                if depth == 0:
                    break
                depth -= 1
                parts.append(self.pop())
            else:
                parts.append(self.pop())
        return " ".join(parts).strip()

    def parse_expr(self) -> Expr:
        tok = self.peek()
        if tok is None:
            raise SpecError("unexpected end of Lean expression")
        if tok != "(":
            return self._parse_atom()
        self.pop()  # '('
        head = self.peek()
        if head in ("∀", "forall"):
            self.pop()
            self.expect("(")
            bname = self.pop()
            self.expect(":")
            dom = self.parse_expr()
            self.expect(")")
            self.expect(",")
            body = self.parse_expr()
            self.expect(")")
            return Forall(bname, dom, body)
        if head == "fun":
            self.pop()
            self.expect("(")
            bname = self.pop()
            self.expect(":")
            dom = self.parse_expr()
            self.expect(")")
            self.expect("=>")
            body = self.parse_expr()
            self.expect(")")
            return Lam(bname, dom, body)
        if head == "Sort":
            self.pop()
            lvl = self.parse_level_balanced()
            self.expect(")")
            return Sort(lvl)
        items: List[Expr] = []
        while self.peek() != ")":
            items.append(self.parse_expr())
        self.expect(")")
        if not items:
            raise SpecError("empty parenthesized expression")
        if len(items) == 1:
            return items[0]
        return App(items[0], tuple(items[1:]))

    def _parse_atom(self) -> Expr:
        tok = self.pop()
        if tok.startswith("@"):
            name = tok[1:]
            levels: Tuple[str, ...] = ()
            if self.peek() and self.peek().startswith(".{"):
                raw = self.pop()[2:-1]
                levels = tuple(p.strip() for p in raw.split(",") if p.strip())
            return Const(name, levels)
        return Var(tok)


def parse_lean_expr(src: str) -> Expr:
    tokens = _tokenize_lean_expr(src)
    parser = _ExprParser(tokens)
    expr = parser.parse_expr()
    if parser.pos != len(tokens):
        raise SpecError(f"trailing tokens in Lean expression: {tokens[parser.pos:parser.pos + 5]}")
    return expr


def split_telescope(expr: Expr) -> Tuple[List[Tuple[str, Expr]], Expr]:
    binders: List[Tuple[str, Expr]] = []
    cur = expr
    while isinstance(cur, Forall):
        binders.append((cur.binder, cur.domain))
        cur = cur.body
    return binders, cur


def collect_consts(expr: Expr) -> set[str]:
    out: set[str] = set()
    if isinstance(expr, Const):
        out.add(expr.name)
    elif isinstance(expr, Forall):
        out |= collect_consts(expr.domain) | collect_consts(expr.body)
    elif isinstance(expr, Lam):
        out |= collect_consts(expr.domain) | collect_consts(expr.body)
    elif isinstance(expr, App):
        out |= collect_consts(expr.fn)
        for a in expr.args:
            out |= collect_consts(a)
    return out


def _normalize_level(lvl: str, umap: Dict[str, str]) -> str:
    s = lvl.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    wraps = False
                    break
        if wraps:
            s = s[1:-1].strip()
        else:
            break
    if s in umap:
        return umap[s]
    s_no_sp = re.sub(r"\s+", " ", s)
    m = re.fullmatch(r"\(\s*([a-zA-Z0-9_]+)\s*\)\s*\+\s*1|([a-zA-Z0-9_]+)\s*\+\s*1", s_no_sp)
    if m:
        base = m.group(1) or m.group(2)
        return f"{umap.get(base, base)} + 1"
    return s_no_sp


def render_sort(lvl: str, umap: Dict[str, str]) -> str:
    norm = _normalize_level(lvl, umap)
    if norm == "0":
        return "Prop"
    m = re.fullmatch(r"(.+)\s*\+\s*1", norm)
    if m:
        inner = m.group(1).strip()
        if inner == "0":
            return "Type 0"
        return f"Type {inner}"
    return f"Sort ({norm})"


def _is_prop_expr(expr: Expr) -> bool:
    return isinstance(expr, Sort) and _normalize_level(expr.level, {}) == "0"


def _is_type_sort(expr: Expr) -> bool:
    if not isinstance(expr, Sort):
        return False
    norm = _normalize_level(expr.level, {})
    return norm != "0" and re.fullmatch(r".+\s*\+\s*1", norm) is not None


def _is_prop_valued_type(expr: Expr) -> bool:
    """Return True if a type expression ends in `Prop` (`Sort 0`)."""
    if isinstance(expr, Sort):
        return _normalize_level(expr.level, {}) == "0"
    if isinstance(expr, Forall):
        return _is_prop_valued_type(expr.body)
    return False


def _is_premise_domain(
    expr: Expr,
    prop_valued_vars: Optional[set[str]] = None,
    prop_valued_consts: Optional[set[str]] = None,
) -> bool:
    """Return True if a binder domain inhabits `Prop` (`Sort 0`)."""
    known_prop_consts = {
        "False", "True", "Not", "And", "Or", "Exists", "Eq", "DLe",
        "CsIsTotal", "CsSafeOrder", "CkMoves", "CkSays",
        "RightCancellative", "Interchange", "scale_le",
    }
    if prop_valued_consts:
        known_prop_consts = known_prop_consts | prop_valued_consts
    if isinstance(expr, Forall):
        return _is_premise_domain(expr.body, prop_valued_vars, prop_valued_consts)
    if isinstance(expr, Const):
        return expr.name in known_prop_consts
    if isinstance(expr, App):
        if isinstance(expr.fn, Const):
            return expr.fn.name in known_prop_consts
        if prop_valued_vars and isinstance(expr.fn, Var) and expr.fn.name in prop_valued_vars:
            return True
    if prop_valued_vars and isinstance(expr, Var) and expr.name in prop_valued_vars:
        return True
    return False


def _transitive_dep_indices(
    direct_fvs: set[str],
    binders: Sequence[Tuple[str, Expr]],
    limit: int,
) -> List[int]:
    """Return sorted binder indices < limit needed to type-check an expression with `direct_fvs`."""
    needed_vars = set(direct_fvs)
    chosen: set[int] = set()
    changed = True
    while changed:
        changed = False
        for j in range(limit):
            raw_b, dom = binders[j]
            if j not in chosen and raw_b in needed_vars:
                chosen.add(j)
                dom_fvs = _free_vars(dom)
                if not dom_fvs.issubset(needed_vars):
                    needed_vars |= dom_fvs
                    changed = True
    return sorted(chosen)


def _build_sigma_names(names: Sequence[str], entry_kinds: Sequence[str]) -> Dict[int, str]:
    """Build collision-free `sigma*` definition names for carrier binders."""
    lower_counts: Dict[str, int] = {}
    for name, kind in zip(names, entry_kinds):
        if kind == "carrier":
            key = name.lower()
            lower_counts[key] = lower_counts.get(key, 0) + 1
    out: Dict[int, str] = {}
    used: set[str] = set()
    for idx, (name, kind) in enumerate(zip(names, entry_kinds)):
        if kind != "carrier":
            continue
        if lower_counts[name.lower()] > 1:
            cand = f"sigma{name}" if name[0].isupper() else f"sigmaLower{_camel_upper(name)}"
        else:
            cand = f"sigma{_camel_upper(name)}"
        if cand in used:
            cand = f"sigma{idx}"
        used.add(cand)
        out[idx] = cand
    return out


def render_expr(
    expr: Expr,
    *,
    var_map: Dict[str, str],
    umap: Dict[str, str],
    const_map: Dict[str, str],
    mode: str,
    parens: bool = False,
) -> str:
    """Render an AST node as Lean 4 source in either 'wen' or 'dao' mode."""

    def wrap(s: str) -> str:
        return f"({s})" if parens else s

    if isinstance(expr, Var):
        return var_map.get(expr.name, expr.name)
    if isinstance(expr, Sort):
        return wrap(render_sort(expr.level, umap))
    if isinstance(expr, Const):
        mapped = const_map.get(expr.name)
        if mapped is None:
            mapped = f"DaoliKernelV2Export.{expr.name}" if mode == "wen" else expr.name
        if expr.levels and mode == "wen" and mapped.startswith("DaoliKernelV2Export."):
            lvls = ", ".join(_normalize_level(l, umap) for l in expr.levels)
            return f"{mapped}.{{{lvls}}}"
        return mapped
    if isinstance(expr, Forall):
        # Non-dependent arrow?
        if expr.binder not in _free_vars(expr.body):
            lhs = render_expr(expr.domain, var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
            rhs = render_expr(expr.body, var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=False)
            return wrap(f"{lhs} → {rhs}")
        fresh = _fresh_binder_name(expr.binder, var_map)
        sub_map = dict(var_map)
        sub_map[expr.binder] = fresh
        dom = render_expr(expr.domain, var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=False)
        body = render_expr(expr.body, var_map=sub_map, umap=umap, const_map=const_map, mode=mode, parens=False)
        return wrap(f"∀ ({fresh} : {dom}), {body}")
    if isinstance(expr, Lam):
        fresh = _fresh_binder_name(expr.binder, var_map)
        sub_map = dict(var_map)
        sub_map[expr.binder] = fresh
        dom = render_expr(expr.domain, var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=False)
        body = render_expr(expr.body, var_map=sub_map, umap=umap, const_map=const_map, mode=mode, parens=False)
        return wrap(f"fun ({fresh} : {dom}) => {body}")
    if isinstance(expr, App):
        fn = expr.fn
        if mode == "dao" and isinstance(fn, Const):
            if fn.name == "Not" and len(expr.args) == 1:
                inner = render_expr(expr.args[0], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                return wrap(f"¬ {inner}")
            if fn.name == "Or" and len(expr.args) == 2:
                a = render_expr(expr.args[0], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                b = render_expr(expr.args[1], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                return wrap(f"{a} ∨ {b}")
            if fn.name == "And" and len(expr.args) == 2:
                a = render_expr(expr.args[0], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                b = render_expr(expr.args[1], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                return wrap(f"{a} ∧ {b}")
            if fn.name == "Eq" and len(expr.args) == 3:
                a = render_expr(expr.args[1], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                b = render_expr(expr.args[2], var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
                return wrap(f"{a} = {b}")
        fn_s = render_expr(fn, var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
        args_s = [
            render_expr(a, var_map=var_map, umap=umap, const_map=const_map, mode=mode, parens=True)
            for a in expr.args
        ]
        return wrap(" ".join([fn_s] + args_s))
    raise SpecError(f"unsupported AST node: {expr!r}")


def _free_vars(expr: Expr) -> set[str]:
    if isinstance(expr, Var):
        return {expr.name}
    if isinstance(expr, (Const, Sort)):
        return set()
    if isinstance(expr, (Forall, Lam)):
        return _free_vars(expr.domain) | (_free_vars(expr.body) - {expr.binder})
    if isinstance(expr, App):
        out = _free_vars(expr.fn)
        for a in expr.args:
            out |= _free_vars(a)
        return out
    return set()


def _fresh_binder_name(raw: str, used_map: Dict[str, str]) -> str:
    if raw not in used_map.values():
        return raw
    idx = 0
    while f"{raw}_{idx}" in used_map.values():
        idx += 1
    return f"{raw}_{idx}"


# ---------------------------------------------------------------------------
# GeneralCorpus.lean cone parsing
# ---------------------------------------------------------------------------


@dataclass
class ParsedCone:
    name: str
    namespace: str
    law_name: str
    level_params: List[str]
    theorem_type: Expr
    decls: Dict[str, Tuple[List[str], str, Optional[str]]]  # name -> (levels, type_src, value_src)
    body: str


def parse_cone(corpus_text: str, law_name: str) -> ParsedCone:
    ns = f"WenCone.{law_name}"
    pat = re.compile(rf"^namespace {re.escape(ns)}\n(.*?)^end {re.escape(ns)}$", re.S | re.M)
    m = pat.search(corpus_text)
    if not m:
        raise SpecError(f"cone {ns!r} not found in GeneralCorpus.lean")
    body = m.group(1)

    decls: Dict[str, Tuple[List[str], str, Optional[str]]] = {}
    lines = body.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        dm = re.match(r"^(inductive|def|theorem)\s+([^\s.{]+)(?:\.\{([^}]*)\})?\s*:\s*(.*)$", line)
        if not dm:
            i += 1
            continue
        kind, dname, lvls_raw, rest = dm.groups()
        lvls = [x.strip() for x in lvls_raw.split(",") if x.strip()] if lvls_raw else []
        if kind == "inductive":
            type_src = re.sub(r"\s+where$", "", rest).strip()
            decls[dname] = (lvls, type_src, None)
            i += 1
            continue
        type_src = re.sub(r"\s*:=$", "", rest).strip()
        val_lines: List[str] = []
        i += 1
        while i < len(lines) and lines[i].startswith("  "):
            val_lines.append(lines[i].strip())
            i += 1
        decls[dname] = (lvls, type_src, "\n".join(val_lines) if val_lines else None)

    if law_name not in decls:
        raise SpecError(f"theorem {law_name!r} not found inside cone {ns!r}")
    thm_lvls, thm_ty_src, _ = decls[law_name]
    thm_ty = parse_lean_expr(thm_ty_src)
    return ParsedCone(
        name=law_name,
        namespace=ns,
        law_name=law_name,
        level_params=thm_lvls,
        theorem_type=thm_ty,
        decls=decls,
        body=body,
    )


def _substitute_expr(expr: Expr, env: Dict[str, Expr]) -> Expr:
    if isinstance(expr, Var):
        return env.get(expr.name, expr)
    if isinstance(expr, (Const, Sort)):
        return expr
    if isinstance(expr, Forall):
        new_dom = _substitute_expr(expr.domain, env)
        new_env = {k: v for k, v in env.items() if k != expr.binder}
        return Forall(expr.binder, new_dom, _substitute_expr(expr.body, new_env))
    if isinstance(expr, Lam):
        new_dom = _substitute_expr(expr.domain, env)
        new_env = {k: v for k, v in env.items() if k != expr.binder}
        return Lam(expr.binder, new_dom, _substitute_expr(expr.body, new_env))
    if isinstance(expr, App):
        return App(_substitute_expr(expr.fn, env), tuple(_substitute_expr(a, env) for a in expr.args))
    return expr


def _alpha_name(idx: int) -> str:
    return f"u{idx}"


def _camel_upper(name: str) -> str:
    if not name:
        return name
    return name[0].upper() + name[1:]


def _infer_arg_names(expr: Expr, wen_names: Sequence[str], x_to_name: Dict[str, str]) -> List[str]:
    fvs = _free_vars(expr)
    return [name for x_var, name in x_to_name.items() if x_var in fvs and name in wen_names]


# ---------------------------------------------------------------------------
# Spec loading & validation
# ---------------------------------------------------------------------------


REQUIRED_TOP_FIELDS = (
    "schema",
    "id",
    "module",
    "bridge_ns",
    "pattern",
    "wen",
    "dao",
    "grade",
    "relation",
    "specialised",
)
SUPPORTED_PATTERNS = {
    "relational_prop",
    "nat_scale_right_cancellative",
    "nat_scale_interchange",
}


def load_spec(spec_path: Path) -> Dict[str, object]:
    if not spec_path.exists():
        raise SpecError(f"spec file not found: {spec_path}")
    try:
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise SpecError(f"invalid JSON in {spec_path}: {exc}") from exc
    if not isinstance(spec, dict):
        raise SpecError(f"spec must be a JSON object: {spec_path}")
    missing = [k for k in REQUIRED_TOP_FIELDS if k not in spec]
    if missing:
        raise SpecError(f"{spec_path.name}: missing required field(s): {', '.join(missing)}")
    if spec["schema"] != "wen-bridge-spec/v1":
        raise SpecError(f"{spec_path.name}: unsupported schema {spec['schema']!r}")
    if spec["pattern"] not in SUPPORTED_PATTERNS:
        raise SpecError(
            f"{spec_path.name}: unsupported pattern {spec['pattern']!r} "
            f"(expected one of {sorted(SUPPORTED_PATTERNS)})"
        )
    if spec["grade"] != "c":
        raise SpecError(f"{spec_path.name}: only grade 'c' is supported by GeneralGuard, got {spec['grade']!r}")
    if spec["relation"] not in ("instance", "weakening"):
        raise SpecError(f"{spec_path.name}: invalid relation {spec['relation']!r}")
    if not isinstance(spec["specialised"], str) or not spec["specialised"].strip():
        raise SpecError(f"{spec_path.name}: 'specialised' must be a non-empty string")

    wen = spec["wen"]
    dao = spec["dao"]
    if not isinstance(wen, dict) or not isinstance(dao, dict):
        raise SpecError(f"{spec_path.name}: 'wen' and 'dao' must be JSON objects")
    for k in ("name_zh", "name_en", "unit", "file"):
        if k not in wen or not isinstance(wen[k], str) or not wen[k].strip():
            raise SpecError(f"{spec_path.name}: missing/empty wen.{k}")
    for k in ("import", "theorem", "file"):
        if k not in dao or not isinstance(dao[k], str) or not dao[k].strip():
            raise SpecError(f"{spec_path.name}: missing/empty dao.{k}")
    if not dao["file"].startswith("formal/"):
        raise SpecError(f"{spec_path.name}: dao.file must start with 'formal/'")

    wen_path = REPO / wen["file"]
    if not wen_path.exists():
        raise SpecError(f"{spec_path.name}: wen.file does not exist: {wen['file']}")
    pair = f"{wen['name_zh']}|{wen['name_en']}"
    if pair not in wen_path.read_text(encoding="utf-8"):
        raise SpecError(f"{spec_path.name}: {wen['file']} does not contain {pair!r}")

    dao_path = REPO / dao["file"]
    if not dao_path.exists():
        raise SpecError(f"{spec_path.name}: dao.file does not exist: {dao['file']}")

    return spec


# ---------------------------------------------------------------------------
# Code generation helpers
# ---------------------------------------------------------------------------


def _emit_connective_helpers(needed: set[str]) -> Tuple[List[str], List[str]]:
    """Return (lean_lines, helper_names) for zero-axiom connective bijections."""
    lines: List[str] = []
    helpers: List[str] = []
    if "False" in needed or "Not" in needed:
        lines += [
            "theorem falseToDao (h : DaoliKernelV2Export.False) : False :=",
            "  DaoliKernelV2Export.False.rec (motive := fun _ => False) h",
            "",
            "theorem falseFromDao (h : False) : DaoliKernelV2Export.False :=",
            "  False.rec (motive := fun _ => DaoliKernelV2Export.False) h",
            "",
        ]
        helpers += ["falseToDao", "falseFromDao"]
    if "Not" in needed:
        lines += [
            "theorem notToDao {p : Prop} (h : DaoliKernelV2Export.Not p) : ¬ p :=",
            "  fun hp => falseToDao (h hp)",
            "",
            "theorem notFromDao {p : Prop} (h : ¬ p) : DaoliKernelV2Export.Not p :=",
            "  fun hp => falseFromDao (h hp)",
            "",
            "theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=",
            "  ⟨notToDao, notFromDao⟩",
            "",
        ]
        helpers += ["notToDao", "notFromDao", "notIff"]
    if "And" in needed:
        lines += [
            "theorem andToDao {a b : Prop} (h : DaoliKernelV2Export.And a b) : a ∧ b :=",
            "  DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun ha hb => ⟨ha, hb⟩) h",
            "",
            "theorem andFromDao {a b : Prop} (h : a ∧ b) : DaoliKernelV2Export.And a b :=",
            "  And.rec (motive := fun _ => DaoliKernelV2Export.And a b)",
            "    (fun ha hb => DaoliKernelV2Export.And.intro a b ha hb) h",
            "",
            "theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=",
            "  ⟨andToDao, andFromDao⟩",
            "",
        ]
        helpers += ["andToDao", "andFromDao", "andIff"]
    if "Or" in needed:
        lines += [
            "theorem orToDao {a b : Prop} (h : DaoliKernelV2Export.Or a b) : a ∨ b :=",
            "  DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b)",
            "    (fun ha => Or.inl ha) (fun hb => Or.inr hb) h",
            "",
            "theorem orFromDao {a b : Prop} (h : a ∨ b) : DaoliKernelV2Export.Or a b :=",
            "  Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b)",
            "    (fun ha => DaoliKernelV2Export.Or.inl a b ha)",
            "    (fun hb => DaoliKernelV2Export.Or.inr a b hb) h",
            "",
            "theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=",
            "  ⟨orToDao, orFromDao⟩",
            "",
        ]
        helpers += ["orToDao", "orFromDao", "orIff"]
    if "Exists" in needed:
        lines += [
            "theorem existsToDao {α : Sort _} {p : α → Prop}",
            "    (h : DaoliKernelV2Export.Exists α p) : ∃ x, p x :=",
            "  DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)",
            "    (fun x hx => Exists.intro x hx) h",
            "",
            "theorem existsFromDao {α : Sort _} {p : α → Prop}",
            "    (h : ∃ x, p x) : DaoliKernelV2Export.Exists α p :=",
            "  Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)",
            "    (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h",
            "",
            "theorem existsIff {α : Sort _} (p : α → Prop) :",
            "    DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=",
            "  ⟨existsToDao, existsFromDao⟩",
            "",
        ]
        helpers += ["existsToDao", "existsFromDao", "existsIff"]
    if "Eq" in needed:
        lines += [
            "theorem eqIff {α : Sort _} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=",
            "  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,",
            "   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)",
            "     (DaoliKernelV2Export.Eq.refl α a) h⟩",
            "",
        ]
        helpers += ["eqIff"]
    return lines, helpers


def _emit_nat_scale_helpers() -> Tuple[List[str], List[str], List[Tuple[str, str, str]]]:
    """Return zero-axiom Nat/add/DLe/Eq bijections for Nat ordered-scale cones."""
    lines = [
        "theorem eqIff {α : Sort _} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=",
        "  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,",
        "   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)",
        "     (DaoliKernelV2Export.Eq.refl α a) h⟩",
        "",
        "def natToDao : DaoliKernelV2Export.Nat → Nat",
        "  | .zero => Nat.zero",
        "  | .succ n => Nat.succ (natToDao n)",
        "",
        "def natFromDao : Nat → DaoliKernelV2Export.Nat",
        "  | Nat.zero => .zero",
        "  | Nat.succ n => .succ (natFromDao n)",
        "",
        "theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n",
        "  | .zero => Eq.refl _",
        "  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)",
        "",
        "theorem natRightInv : ∀ n, natToDao (natFromDao n) = n",
        "  | Nat.zero => Eq.refl Nat.zero",
        "  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)",
        "",
        "private theorem natZeroAdd : ∀ k : Nat, Nat.add 0 k = k",
        "  | 0 => Eq.refl 0",
        "  | k + 1 => eqCongrArg Nat.succ (natZeroAdd k)",
        "",
        "private theorem natSuccAdd : ∀ m k : Nat, Nat.add (Nat.succ m) k = Nat.succ (Nat.add m k)",
        "  | m, 0 => Eq.refl (Nat.succ m)",
        "  | m, k + 1 => eqCongrArg Nat.succ (natSuccAdd m k)",
        "",
        "theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)",
        "  | .zero, b => eqSymm (natZeroAdd (natToDao b))",
        "  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b))",
        "      (eqSymm (natSuccAdd (natToDao a) (natToDao b)))",
        "",
        "theorem addFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)",
        "  | a, b =>",
        "    have h := addToDao (natFromDao a) (natFromDao b)",
        "    have h1 := eqCongr2 Nat.add (natRightInv a) (natRightInv b)",
        "    have h2 := eqTrans (eqSymm h1) (eqSymm h)",
        "    eqTrans (eqCongrArg natFromDao h2) (natLeftInv _)",
        "",
    ]
    helpers = ["eqIff", "natToDao", "natFromDao", "natLeftInv", "natRightInv", "addToDao", "addFromDao"]
    data_bridges = [
        ("DaoliKernelV2Export.Eq", "Eq", "eqIff"),
        ("DaoliKernelV2Export.Nat", "Nat", "natLeftInv"),
        ("Nat", "DaoliKernelV2Export.Nat", "natRightInv"),
    ]
    return lines, helpers, data_bridges


def _emit_dle_helpers() -> Tuple[List[str], List[str], List[Tuple[str, str, str]]]:
    lines = [
        "private theorem natAddZero : ∀ m : Nat, Nat.add m 0 = m",
        "  | _ => Eq.refl _",
        "",
        "private theorem natAddSucc : ∀ m k : Nat, Nat.add m (Nat.succ k) = Nat.succ (Nat.add m k)",
        "  | _, _ => Eq.refl _",
        "",
        "private theorem natLeAddRight : ∀ a k : Nat, a ≤ Nat.add a k",
        "  | _, 0 => Nat.le.refl",
        "  | a, k + 1 => Nat.le.step (natLeAddRight a k)",
        "",
        "private theorem natExistsAddOfLe {a b : Nat} (h : a ≤ b) : ∃ k : Nat, Nat.add a k = b :=",
        "  Nat.le.rec (motive := fun x _ => ∃ k : Nat, Nat.add a k = x)",
        "    ⟨0, natAddZero a⟩",
        "    (fun _ ih =>",
        "      Exists.rec (motive := fun _ => ∃ k : Nat, Nat.add a k = Nat.succ _)",
        "        (fun k hk => ⟨k + 1, eqTrans (natAddSucc a k) (eqCongrArg Nat.succ hk)⟩) ih)",
        "    h",
        "",
        "theorem dleToDao {a b : DaoliKernelV2Export.Nat}",
        "    (h : DaoliKernelV2Export.DLe a b) : natToDao a ≤ natToDao b :=",
        "  DaoliKernelV2Export.Exists.rec",
        "    (motive := fun _ => natToDao a ≤ natToDao b)",
        "    (fun k hk =>",
        "      have hEq : Nat.add (natToDao a) (natToDao k) = natToDao b :=",
        "        eqTrans (eqSymm (addToDao a k))",
        "          (eqCongrArg natToDao ((eqIff _ _).mp hk))",
        "      eqSubst (p := fun x => natToDao a ≤ x) hEq (natLeAddRight (natToDao a) (natToDao k)))",
        "    h",
        "",
        "theorem dleFromDao {a b : DaoliKernelV2Export.Nat}",
        "    (h : natToDao a ≤ natToDao b) : DaoliKernelV2Export.DLe a b :=",
        "  match natExistsAddOfLe h with",
        "  | ⟨k, hk⟩ =>",
        "    have hWen : DaoliKernelV2Export.add a (natFromDao k) = b :=",
        "      eqTrans",
        "        (eqCongrArg (DaoliKernelV2Export.add a) (eqSymm (eqRefl _)))",
        "        (eqTrans",
        "          (eqSymm (natLeftInv (DaoliKernelV2Export.add a (natFromDao k))))",
        "          (eqTrans",
        "            (eqCongrArg natFromDao",
        "              (eqTrans (addToDao a (natFromDao k))",
        "                (eqTrans (eqCongrArg (Nat.add (natToDao a)) (natRightInv k)) hk)))",
        "            (natLeftInv b)))",
        "    DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (natFromDao k)",
        "      ((eqIff _ _).mpr hWen)",
        "where",
        "  eqRefl (x : DaoliKernelV2Export.Nat) : x = x := Eq.refl x",
        "",
        "theorem dleToDaoNat {a b : Nat}",
        "    (h : DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b)) : a ≤ b :=",
        "  eqSubst (p := fun x => x ≤ b) (natRightInv a)",
        "    (eqSubst (p := fun y => natToDao (natFromDao a) ≤ y) (natRightInv b) (dleToDao h))",
        "",
        "theorem dleFromDaoNat {a b : Nat}",
        "    (h : a ≤ b) : DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=",
        "  dleFromDao",
        "    (eqSubst (p := fun x => x ≤ natToDao (natFromDao b)) (eqSymm (natRightInv a))",
        "      (eqSubst (p := fun y => a ≤ y) (eqSymm (natRightInv b)) h))",
        "",
    ]
    helpers = ["dleToDao", "dleFromDao", "dleToDaoNat", "dleFromDaoNat"]
    data_bridges = [
        ("DaoliKernelV2Export.DLe", "Nat.le", "dleToDao"),
    ]
    return lines, helpers, data_bridges


def _render_univ_header(lvls: Sequence[str]) -> str:
    if not lvls:
        return ""
    return "universe " + " ".join(lvls) + "\n\n"


def _render_lvl_suffix(lvls: Sequence[str]) -> str:
    if not lvls:
        return ""
    return ".{" + ", ".join(lvls) + "}"


def _doc_header(spec: Dict[str, object]) -> List[str]:
    wen = spec["wen"]
    dao = spec["dao"]
    return [
        "import WenBridges.General.Common",
        f"import {dao['import']}",
        "",
        "/-!",
        f"# General Bridge (Synthesized): `{wen['name_en']}` ↔ `{dao['theorem']}`",
        "",
        "Auto-generated by `wen/bridges/general/synth_bridge.py` from",
        f"`wen/bridges/general/specs/{spec['id']}.json`.",
        "Do NOT edit manually; edit the declarative spec and re-run `synth_bridge.py`.",
        "",
        f"* Wen: `{wen['name_zh']}|{wen['name_en']}` (`{wen['file']}`)",
        f"* Dao: `{dao['theorem']}` (`{dao['file']}`)",
        f"* Pattern: `{spec['pattern']}`",
        f"* Guard: `WenBridges.General.Guard.run`, grade `{spec['grade']}`, direction `both`, `#[]` axioms",
        "-/",
        "",
    ]


# ---------------------------------------------------------------------------
# Pattern 1: relational_prop (general universe-polymorphic relational laws)
# ---------------------------------------------------------------------------


def _synth_relational_prop(spec: Dict[str, object], cone: ParsedCone) -> str:
    wen = spec["wen"]
    dao = spec["dao"]
    mod = spec["module"]
    bns = spec["bridge_ns"]
    binders, concl = split_telescope(cone.theorem_type)

    # Universe parameters: preserve cone's exact order.
    wen_lvls = cone.level_params
    umap = {u: f"u{i}" for i, u in enumerate(wen_lvls)}
    lvl_names = [umap[u] for u in wen_lvls]
    u_suffix = _render_lvl_suffix(lvl_names)

    # Optional declarative overrides/mappings from spec.
    raw_names = spec.get("binder_names")
    if raw_names is not None:
        if not isinstance(raw_names, list) or len(raw_names) != len(binders):
            raise SpecError(f"{spec['id']}: binder_names must have length {len(binders)}")
        names = [str(n) for n in raw_names]
    else:
        names = [b for b, _ in binders]

    dao_names = spec.get("dao_names", names)
    if not isinstance(dao_names, list) or len(dao_names) != len(binders):
        raise SpecError(f"{spec['id']}: dao_names must have length {len(binders)}")

    dao_const_map = spec.get("dao_const_map", {})
    if not isinstance(dao_const_map, dict):
        raise SpecError(f"{spec['id']}: dao_const_map must be a JSON object")

    dao_pred_defs = spec.get("dao_pred_defs", {})
    if not isinstance(dao_pred_defs, dict):
        raise SpecError(f"{spec['id']}: dao_pred_defs must be a JSON object")

    # Map x_i -> readable binder name
    var_map: Dict[str, str] = {}
    for (raw_b, _), pretty in zip(binders, names):
        var_map[raw_b] = pretty

    # Classify binders as carrier vs premise by checking if domain inhabits Prop (`Sort 0`).
    prop_valued_consts = {
        dname
        for dname, (_, dty_src, _) in cone.decls.items()
        if _is_prop_valued_type(parse_lean_expr(dty_src))
    }
    entry_kinds: List[str] = []
    prop_valued_vars: set[str] = set()
    for raw_b, dom in binders:
        is_prem = _is_premise_domain(dom, prop_valued_vars, prop_valued_consts)
        entry_kinds.append("premise" if is_prem else "carrier")
        if not is_prem and _is_prop_valued_type(dom):
            prop_valued_vars.add(raw_b)

    sigma_names = _build_sigma_names(names, entry_kinds)
    dep_map: Dict[int, List[int]] = {}
    for idx, ((_, dom), kind) in enumerate(zip(binders, entry_kinds)):
        if kind == "premise":
            dep_map[idx] = _transitive_dep_indices(_free_vars(dom), binders, idx)
    concl_dep_indices = _transitive_dep_indices(_free_vars(concl), binders, len(binders))

    # Detect needed connective helpers from cone declarations & theorem type.
    used_consts = collect_consts(cone.theorem_type)
    for dname in list(used_consts):
        if dname in cone.decls and cone.decls[dname][2]:
            used_consts |= collect_consts(parse_lean_expr(cone.decls[dname][2]))
    needed_conn = used_consts & {"False", "Not", "And", "Or", "Exists", "Eq"}

    lines = _doc_header(spec)
    lines.append(f"namespace WenBridges.General.{mod}")
    lines.append("")
    lines.append("open WenBridges.General")
    lines.append("")
    if lvl_names:
        lines.append(f"universe {' '.join(lvl_names)}")
        lines.append("")
    lines.append(f"namespace {bns}")
    lines.append("")
    lines.append(f"open {cone.namespace}")
    lines.append("")

    conn_lines, conn_helpers = _emit_connective_helpers(needed_conn)
    lines += conn_lines

    # Emit WenEntry definitions (exact exported types, preserving defs like CsIsTotal).
    lines.append("namespace WenEntry")
    lines.append("")
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "premise":
            dep_indices = dep_map[idx]
            dep_binders = _fmt_entry_binders(dep_indices, binders, names, var_map, umap, {}, "wen")
            ty_s = render_expr(dom, var_map=var_map, umap=umap, const_map={}, mode="wen")
            lines.append(f"def {name} {dep_binders}: Prop :=".replace("  ", " "))
            lines.append(f"  {ty_s}")
            lines.append("")

    concl_dep_binders = _fmt_entry_binders(concl_dep_indices, binders, names, var_map, umap, {}, "wen")
    concl_wen_ty = render_expr(concl, var_map=var_map, umap=umap, const_map={}, mode="wen")
    lines.append(f"def conclusion {concl_dep_binders}: Prop :=".replace("  ", " "))
    lines.append(f"  {concl_wen_ty}")
    lines.append("")
    lines.append("end WenEntry")
    lines.append("")

    # WenStatement
    lines.append("set_option linter.unusedVariables false in")
    lines.append("def WenStatement : Prop :=")
    lines.append("  ∀")
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "premise":
            args = [names[j] for j in dep_map[idx]]
            app = " ".join([f"WenEntry.{name}"] + args)
            lines.append(f"    ({name} : {app})")
        else:
            dom_s = render_expr(dom, var_map=var_map, umap=umap, const_map={}, mode="wen")
            lines.append(f"    ({name} : {dom_s})")
    concl_args = [names[j] for j in concl_dep_indices]
    lines.append(f"    , {' '.join(['WenEntry.conclusion'] + concl_args)}")
    lines.append("")
    lines.append(f"theorem wenStatementIsExport : WenStatement{u_suffix} :=")
    lines.append(f"  @DaoliKernelV2Export.{cone.law_name}{u_suffix}")
    lines.append("")

    # Emit DaoEntry definitions using dao_const_map + dao_pred_defs.
    dao_entry_overrides = spec.get("dao_entry_overrides", {})
    if not isinstance(dao_entry_overrides, dict):
        raise SpecError(f"{spec['id']}: dao_entry_overrides must be a JSON object")

    lines.append("namespace DaoEntry")
    lines.append("")
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "premise":
            dep_indices = dep_map[idx]
            dep_binders = _fmt_entry_binders(
                dep_indices, binders, names, var_map, umap, dao_const_map, "dao"
            )
            if name in dao_entry_overrides:
                ty_s = str(dao_entry_overrides[name])
            else:
                ty_s = _render_dao_prop(dom, cone, var_map, umap, dao_const_map, dao_pred_defs)
            lines.append(f"def {name} {dep_binders}: Prop :=".replace("  ", " "))
            lines.append(f"  {ty_s}")
            lines.append("")

    if "conclusion" in dao_entry_overrides:
        concl_dao_ty = str(dao_entry_overrides["conclusion"])
    else:
        concl_dao_ty = _render_dao_prop(concl, cone, var_map, umap, dao_const_map, dao_pred_defs)
    concl_dao_dep_binders = _fmt_entry_binders(
        concl_dep_indices, binders, names, var_map, umap, dao_const_map, "dao"
    )
    lines.append(f"def conclusion {concl_dao_dep_binders}: Prop :=".replace("  ", " "))
    lines.append(f"  {concl_dao_ty}")
    lines.append("")
    lines.append("end DaoEntry")
    lines.append("")

    # DaoStatement (respect implicit binder mask if provided).
    implicit_set = set(spec.get("dao_implicit_binders", []))
    lines.append("set_option linter.unusedVariables false in")
    lines.append("def DaoStatement : Prop :=")
    lines.append("  ∀")
    for idx, ((raw_b, dom), name, dname, kind) in enumerate(zip(binders, names, dao_names, entry_kinds)):
        br_l, br_r = ("{", "}") if dname in implicit_set or name in implicit_set else ("(", ")")
        if kind == "premise":
            args = [names[j] for j in dep_map[idx]]
            app = " ".join([f"DaoEntry.{name}"] + args)
            lines.append(f"    {br_l}{dname} : {app}{br_r}")
        else:
            dom_s = render_expr(dom, var_map=var_map, umap=umap, const_map=dao_const_map, mode="dao")
            lines.append(f"    {br_l}{name} : {dom_s}{br_r}")
    lines.append(f"    , {' '.join(['DaoEntry.conclusion'] + concl_args)}")
    lines.append("")
    lines.append(f"theorem daoStatementIsDao : DaoStatement{u_suffix} :=")
    lines.append(f"  @{dao['theorem']}{u_suffix}")
    lines.append("")

    # Entry-wise Iff theorems (proved solely from constructors/data bridges — never target theorems!).
    iff_specs = spec.get("entry_iff_proofs", {})
    if not isinstance(iff_specs, dict):
        raise SpecError(f"{spec['id']}: entry_iff_proofs must be a JSON object")

    iff_helpers: List[str] = []
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind != "premise":
            continue
        dep_indices = dep_map[idx]
        dep_binders = _fmt_entry_binders(dep_indices, binders, names, var_map, umap, dao_const_map, "dao")
        dep_args = " ".join(names[j] for j in dep_indices)
        iff_name = f"{name}Iff"
        proof = iff_specs.get(name, _auto_iff_proof(dom, cone))
        lines.append(f"theorem {iff_name} {dep_binders}:".replace("  ", " "))
        lines.append(f"    WenEntry.{name} {dep_args} ↔ DaoEntry.{name} {dep_args} :=")
        lines.append(f"  {proof}")
        lines.append("")
        iff_helpers.append(iff_name)

    concl_iff_override = spec.get("conclusion_iff_proof_override")
    concl_iff_proof = concl_iff_override if concl_iff_override else iff_specs.get("conclusion", _auto_iff_proof(concl, cone))
    concl_args_s = " ".join(concl_args)
    lines.append(f"theorem conclusionIff {concl_dao_dep_binders}:".replace("  ", " "))
    lines.append(f"    WenEntry.conclusion {concl_args_s} ↔ DaoEntry.conclusion {concl_args_s} :=")
    lines.append(f"  {concl_iff_proof}")
    lines.append("")
    iff_helpers.append("conclusionIff")

    # Substitutions & Glue
    tel_lines = []
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "premise":
            args = [names[j] for j in dep_map[idx]]
            tel_lines.append(f"({name} : {' '.join(['WenEntry.' + name] + args)})")
        else:
            dom_s = render_expr(dom, var_map=var_map, umap=umap, const_map={}, mode="wen")
            tel_lines.append(f"({name} : {dom_s})")
    tel_sig = " ".join(tel_lines)
    tel_args = " ".join(names)

    lines.append("section Substitutions")
    lines.append("set_option linter.unusedVariables false")
    lines.append("")
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "carrier":
            dom_s = render_expr(dom, var_map=var_map, umap=umap, const_map={}, mode="wen")
            lines.append(f"def {sigma_names[idx]} {tel_sig} : {dom_s} := {name}")
            lines.append("")
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "premise":
            dep_indices = dep_map[idx]
            sig_args = " ".join(f"({sigma_names[j]} {tel_args})" for j in dep_indices)
            iff_args = " ".join(names[j] for j in dep_indices)
            lines.append(f"theorem {name}Glue {tel_sig} :")
            lines.append(f"    DaoEntry.{name} {sig_args} :=")
            lines.append(f"  ({name}Iff {iff_args}).mp {name}")
            lines.append("")

    concl_sig_args = " ".join(f"({sigma_names[j]} {tel_args})" for j in concl_dep_indices)
    concl_glue_override = spec.get("conclusion_glue_override")
    if concl_glue_override:
        concl_glue_body = str(concl_glue_override)
    else:
        concl_glue_body = f"(conclusionIff {concl_args_s}).mpr hDao"
    lines.append(f"theorem conclusionGlue {tel_sig}")
    lines.append(f"    (hDao : DaoEntry.conclusion {concl_sig_args}) :")
    lines.append(f"    WenEntry.conclusion {concl_args_s} :=")
    lines.append(f"  {concl_glue_body}")
    lines.append("")
    lines.append("end Substitutions")
    lines.append("")

    # Bidirectional transports: wenFromDao and daoFromWen
    dao_call_args = []
    for idx, (name, kind) in enumerate(zip(names, entry_kinds)):
        if kind == "carrier":
            dao_call_args.append(f"({sigma_names[idx]} {tel_args})")
        else:
            dao_call_args.append(f"({name}Glue {tel_args})")
    lines.append(f"theorem wenFromDao : WenStatement{u_suffix} :=")
    lines.append(f"  fun {tel_args} =>")
    lines.append(f"    conclusionGlue {tel_args}")
    lines.append(f"      (@{dao['theorem']}{u_suffix}")
    for a in dao_call_args:
        lines.append(f"        {a}")
    lines[-1] += ")"
    lines.append("")

    wen_call_args = []
    for idx, ((raw_b, dom), name, kind) in enumerate(zip(binders, names, entry_kinds)):
        if kind == "carrier":
            wen_call_args.append(name)
        else:
            dep_args = " ".join(names[j] for j in dep_map[idx])
            wen_call_args.append(f"(({name}Iff {dep_args}).mpr {name})")
    dao_lam_binders = " ".join(
        f"{{{name}}}" if (dname in implicit_set or name in implicit_set) else name
        for name, dname in zip(names, dao_names)
    )
    lines.append(f"theorem daoFromWen : DaoStatement{u_suffix} :=")
    lines.append(f"  fun {dao_lam_binders} =>")
    lines.append(f"    (conclusionIff {concl_args_s}).mp")
    lines.append(f"      (@DaoliKernelV2Export.{cone.law_name}{u_suffix}")
    for a in wen_call_args:
        lines.append(f"        {a}")
    lines[-1] += ")"
    lines.append("")

    # Guard.Spec
    data_bridges = _data_bridge_entries(needed_conn)
    helpers = conn_helpers + iff_helpers
    lines += _emit_guard_spec(
        spec=spec,
        data_bridges=data_bridges,
        helpers=helpers,
        wen_entries=[
            (idx, kind, name, name if kind != "carrier" else "")
            for idx, (name, kind) in enumerate(zip(names, entry_kinds))
        ] + [(len(binders), "conclusion", "conclusion", "conclusion")],
        dao_entries=[
            (
                idx,
                kind,
                dname,
                name if kind != "carrier" else "",
                sigma_names[idx] if kind == "carrier" else f"{name}Glue",
            )
            for idx, (name, dname, kind) in enumerate(zip(names, dao_names, entry_kinds))
        ] + [(len(binders), "conclusion", "conclusion", "conclusion", "conclusionGlue")],
        full_ns=f"WenBridges.General.{mod}.{bns}",
        print_axioms=[
            "wenStatementIsExport",
            "daoStatementIsDao",
            *iff_helpers,
            *[f"{n}Glue" for n, k in zip(names, entry_kinds) if k == "premise"],
            "conclusionGlue",
            "wenFromDao",
            "daoFromWen",
        ],
    )
    lines.append(f"end {bns}")
    lines.append("")
    lines.append(f"end WenBridges.General.{mod}")
    lines.append("")
    return "\n".join(lines)


def _fmt_entry_binders(
    indices: Sequence[int],
    binders: Sequence[Tuple[str, Expr]],
    names: Sequence[str],
    var_map: Dict[str, str],
    umap: Dict[str, str],
    const_map: Dict[str, str],
    mode: str,
) -> str:
    parts = []
    for j in indices:
        dom_s = render_expr(binders[j][1], var_map=var_map, umap=umap, const_map=const_map, mode=mode)
        parts.append(f"({names[j]} : {dom_s})")
    return (" ".join(parts) + " ") if parts else ""


def _render_dao_prop(
    expr: Expr,
    cone: ParsedCone,
    var_map: Dict[str, str],
    umap: Dict[str, str],
    const_map: Dict[str, str],
    pred_defs: Dict[str, str],
) -> str:
    if isinstance(expr, App) and isinstance(expr.fn, Const):
        if expr.fn.name in pred_defs:
            rendered_args = [
                render_expr(a, var_map=var_map, umap=umap, const_map=const_map, mode="dao", parens=True)
                for a in expr.args
            ]
            tmpl = pred_defs[expr.fn.name]
            return tmpl.format(*rendered_args)
        if expr.fn.name == "Not" and len(expr.args) == 1:
            inner = _render_dao_prop(expr.args[0], cone, var_map, umap, const_map, pred_defs)
            return f"¬ ({inner})"
    return render_expr(expr, var_map=var_map, umap=umap, const_map=const_map, mode="dao")


def _auto_iff_proof(expr: Expr, cone: ParsedCone) -> str:
    if isinstance(expr, App) and isinstance(expr.fn, Const):
        if expr.fn.name == "Not" and len(expr.args) == 1:
            inner = expr.args[0]
            if isinstance(inner, App) and isinstance(inner.fn, Const) and inner.fn.name == "CsSafeOrder":
                return "notIff _"
            if isinstance(inner, App) and isinstance(inner.fn, Const) and inner.fn.name == "CkSays":
                return "⟨fun h hD => falseToDao (h (existsFromDao hD)), fun h hW => falseFromDao (h (existsToDao hW))⟩"
            return "notIff _"
    return "iffRefl _"


def _data_bridge_entries(needed_conn: set[str]) -> List[Tuple[str, str, str]]:
    out: List[Tuple[str, str, str]] = []
    for key, dao_name, thm in (
        ("False", "False", "falseToDao"),
        ("Not", "Not", "notIff"),
        ("And", "And", "andIff"),
        ("Or", "Or", "orIff"),
        ("Exists", "Exists", "existsIff"),
        ("Eq", "Eq", "eqIff"),
    ):
        if key in needed_conn:
            out.append((f"DaoliKernelV2Export.{key}", dao_name, thm))
    return out


# ---------------------------------------------------------------------------
# Pattern 2: nat_scale_right_cancellative
# ---------------------------------------------------------------------------


def _synth_nat_scale_right_cancellative(spec: Dict[str, object], cone: ParsedCone) -> str:
    dao = spec["dao"]
    mod = spec["module"]
    bns = spec["bridge_ns"]

    # Validate cone shape parsed from GeneralCorpus.lean.
    if not (isinstance(cone.theorem_type, App) and isinstance(cone.theorem_type.fn, Const)):
        raise SpecError(f"{cone.law_name}: expected RightCancellative application, got {cone.theorem_type}")
    if cone.theorem_type.fn.name != "RightCancellative":
        raise SpecError(f"{cone.law_name}: expected head RightCancellative, got {cone.theorem_type.fn.name}")

    lines = _doc_header(spec)
    lines += [
        f"namespace WenBridges.General.{mod}",
        "",
        "open WenBridges.General",
        "",
        f"namespace {bns}",
        "",
        f"open {cone.namespace}",
        "",
    ]
    helper_lines, helper_names, db1 = _emit_nat_scale_helpers()
    dle_lines, dle_names, db2 = _emit_dle_helpers()
    lines += helper_lines + dle_lines

    concl_iff_override = spec.get("conclusion_iff_proof_override")
    concl_iff_body = concl_iff_override if concl_iff_override else "\n".join([
        "  ⟨fun hW a b c hLe =>",
        "     have h1 : DaoliKernelV2Export.DLe",
        "         (DaoliKernelV2Export.add (natFromDao a) (natFromDao c))",
        "         (DaoliKernelV2Export.add (natFromDao b) (natFromDao c)) :=",
        "       eqSubst (p := fun x => DaoliKernelV2Export.DLe x _)",
        "         (addFromDao a c)",
        "         (eqSubst (p := fun y => DaoliKernelV2Export.DLe (natFromDao (Nat.add a c)) y)",
        "           (addFromDao b c)",
        "           (dleFromDaoNat hLe))",
        "     dleToDaoNat (hW (natFromDao a) (natFromDao b) (natFromDao c) h1),",
        "   fun hD a b c hLe =>",
        "     have h1 : Nat.le (Nat.add (natToDao a) (natToDao c))",
        "         (Nat.add (natToDao b) (natToDao c)) :=",
        "       eqSubst (p := fun x => Nat.le x _)",
        "         (addToDao a c)",
        "         (eqSubst (p := fun y => Nat.le (natToDao (DaoliKernelV2Export.add a c)) y)",
        "           (addToDao b c)",
        "           (dleToDao hLe))",
        "     dleFromDao (hD h1)⟩",
    ])

    concl_glue_override = spec.get("conclusion_glue_override")
    concl_glue_body = str(concl_glue_override) if concl_glue_override else "conclusionIff.mpr hDao"

    lines += [
        "namespace WenEntry",
        "",
        "def conclusion : Prop :=",
        "  DaoliKernelV2Export.RightCancellative.{0} DaoliKernelV2Export.Nat DaoliKernelV2Export.nat_is_ordered_scale",
        "",
        "end WenEntry",
        "",
        "def WenStatement : Prop := WenEntry.conclusion",
        "",
        "theorem wenStatementIsExport : WenStatement :=",
        f"  @DaoliKernelV2Export.{cone.law_name}",
        "",
        "namespace DaoEntry",
        "",
        "def conclusion : Prop :=",
        "  Dao.Core.Dissipation.OrderedScale.RightCancellative Dao.Core.Dissipation.OrderedScale.natOrderedScale",
        "",
        "end DaoEntry",
        "",
        "def DaoStatement : Prop := DaoEntry.conclusion",
        "",
        "theorem daoStatementIsDao : DaoStatement :=",
        f"  @{dao['theorem']}",
        "",
        "theorem conclusionIff : WenEntry.conclusion ↔ DaoEntry.conclusion :=",
        concl_iff_body,
        "",
        "section Substitutions",
        "set_option linter.unusedVariables false",
        "",
        "theorem conclusionGlue (hDao : DaoEntry.conclusion) : WenEntry.conclusion :=",
        f"  {concl_glue_body}",
        "",
        "end Substitutions",
        "",
        "theorem wenFromDao : WenStatement :=",
        f"  conclusionGlue (@{dao['theorem']})",
        "",
        "theorem daoFromWen : DaoStatement :=",
        f"  conclusionIff.mp (@DaoliKernelV2Export.{cone.law_name})",
        "",
    ]

    all_helpers = helper_names + dle_names + ["conclusionIff"]
    lines += _emit_guard_spec(
        spec=spec,
        data_bridges=db1 + db2,
        helpers=all_helpers,
        wen_entries=[(0, "conclusion", "conclusion", "conclusion")],
        dao_entries=[(0, "conclusion", "conclusion", "conclusion", "conclusionGlue")],
        full_ns=f"WenBridges.General.{mod}.{bns}",
        print_axioms=[
            "wenStatementIsExport",
            "daoStatementIsDao",
            "conclusionIff",
            "conclusionGlue",
            "wenFromDao",
            "daoFromWen",
        ],
    )
    lines += [f"end {bns}", "", f"end WenBridges.General.{mod}", ""]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Pattern 3: nat_scale_interchange
# ---------------------------------------------------------------------------


def _synth_nat_scale_interchange(spec: Dict[str, object], cone: ParsedCone) -> str:
    dao = spec["dao"]
    mod = spec["module"]
    bns = spec["bridge_ns"]

    binders, concl = split_telescope(cone.theorem_type)
    if len(binders) != 4:
        raise SpecError(f"{cone.law_name}: expected 4 binders for nat_scale_interchange, got {len(binders)}")
    if not (isinstance(concl, App) and isinstance(concl.fn, Const) and concl.fn.name == "Eq"):
        raise SpecError(f"{cone.law_name}: expected Eq conclusion, got {concl}")

    raw_names = spec.get("binder_names", ["a", "b", "c", "d"])
    if not isinstance(raw_names, list) or len(raw_names) != 4:
        raise SpecError(f"{spec['id']}: binder_names must have length 4")
    a, b, c, d = [str(n) for n in raw_names]

    lines = _doc_header(spec)
    lines += [
        f"namespace WenBridges.General.{mod}",
        "",
        "open WenBridges.General",
        "",
        f"namespace {bns}",
        "",
        f"open {cone.namespace}",
        "",
    ]
    helper_lines, helper_names, db1 = _emit_nat_scale_helpers()
    lines += helper_lines

    concl_iff_override = spec.get("conclusion_iff_proof_override")
    concl_iff_body = concl_iff_override if concl_iff_override else "\n".join([
        "  ⟨fun hW x y z w =>",
        "     have hL : natToDao (DaoliKernelV2Export.add",
        "         (DaoliKernelV2Export.add (natFromDao x) (natFromDao y))",
        "         (DaoliKernelV2Export.add (natFromDao z) (natFromDao w))) =",
        "         Nat.add (Nat.add x y) (Nat.add z w) :=",
        "       eqTrans (addToDao _ _)",
        "         (eqCongr2 Nat.add",
        "           (eqTrans (addToDao _ _) (eqCongr2 Nat.add (natRightInv x) (natRightInv y)))",
        "           (eqTrans (addToDao _ _) (eqCongr2 Nat.add (natRightInv z) (natRightInv w))))",
        "     have hR : natToDao (DaoliKernelV2Export.add",
        "         (DaoliKernelV2Export.add (natFromDao x) (natFromDao z))",
        "         (DaoliKernelV2Export.add (natFromDao y) (natFromDao w))) =",
        "         Nat.add (Nat.add x z) (Nat.add y w) :=",
        "       eqTrans (addToDao _ _)",
        "         (eqCongr2 Nat.add",
        "           (eqTrans (addToDao _ _) (eqCongr2 Nat.add (natRightInv x) (natRightInv z)))",
        "           (eqTrans (addToDao _ _) (eqCongr2 Nat.add (natRightInv y) (natRightInv w))))",
        "     eqTrans (eqSymm hL) (eqTrans (eqCongrArg natToDao ((eqIff _ _).mp (hW (natFromDao x) (natFromDao y) (natFromDao z) (natFromDao w)))) hR),",
        f"   fun hD {a} {b} {c} {d} =>",
        "     have hL : natFromDao (Nat.add",
        f"         (Nat.add (natToDao {a}) (natToDao {b}))",
        f"         (Nat.add (natToDao {c}) (natToDao {d}))) =",
        "         DaoliKernelV2Export.add",
        f"           (DaoliKernelV2Export.add {a} {b})",
        f"           (DaoliKernelV2Export.add {c} {d}) :=",
        "       eqTrans (addFromDao _ _)",
        "         (eqCongr2 DaoliKernelV2Export.add",
        f"           (eqTrans (addFromDao _ _) (eqCongr2 DaoliKernelV2Export.add (natLeftInv {a}) (natLeftInv {b})))",
        f"           (eqTrans (addFromDao _ _) (eqCongr2 DaoliKernelV2Export.add (natLeftInv {c}) (natLeftInv {d}))))",
        "     have hR : natFromDao (Nat.add",
        f"         (Nat.add (natToDao {a}) (natToDao {c}))",
        f"         (Nat.add (natToDao {b}) (natToDao {d}))) =",
        "         DaoliKernelV2Export.add",
        f"           (DaoliKernelV2Export.add {a} {c})",
        f"           (DaoliKernelV2Export.add {b} {d}) :=",
        "       eqTrans (addFromDao _ _)",
        "         (eqCongr2 DaoliKernelV2Export.add",
        f"           (eqTrans (addFromDao _ _) (eqCongr2 DaoliKernelV2Export.add (natLeftInv {a}) (natLeftInv {c})))",
        f"           (eqTrans (addFromDao _ _) (eqCongr2 DaoliKernelV2Export.add (natLeftInv {b}) (natLeftInv {d}))))",
        f"     (eqIff _ _).mpr (eqTrans (eqSymm hL) (eqTrans (eqCongrArg natFromDao (hD (natToDao {a}) (natToDao {b}) (natToDao {c}) (natToDao {d}))) hR))⟩",
    ])

    concl_glue_override = spec.get("conclusion_glue_override")
    concl_glue_body = str(concl_glue_override) if concl_glue_override else f"conclusionIff.mpr hDao {a} {b} {c} {d}"

    lines += [
        "namespace WenEntry",
        "",
        f"def conclusion ({a} {b} {c} {d} : DaoliKernelV2Export.Nat) : Prop :=",
        f"  DaoliKernelV2Export.Eq.{{1}} DaoliKernelV2Export.Nat",
        f"    (DaoliKernelV2Export.add (DaoliKernelV2Export.add {a} {b}) (DaoliKernelV2Export.add {c} {d}))",
        f"    (DaoliKernelV2Export.add (DaoliKernelV2Export.add {a} {c}) (DaoliKernelV2Export.add {b} {d}))",
        "",
        "end WenEntry",
        "",
        "set_option linter.unusedVariables false in",
        "def WenStatement : Prop :=",
        f"  ∀ ({a} {b} {c} {d} : DaoliKernelV2Export.Nat), WenEntry.conclusion {a} {b} {c} {d}",
        "",
        "theorem wenStatementIsExport : WenStatement :=",
        f"  @DaoliKernelV2Export.{cone.law_name}",
        "",
        "namespace DaoEntry",
        "",
        "def conclusion : Prop :=",
        "  Dao.Core.Dissipation.OrderedScale.Interchange Dao.Core.Dissipation.OrderedScale.natOrderedScale",
        "",
        "end DaoEntry",
        "",
        "def DaoStatement : Prop := DaoEntry.conclusion",
        "",
        "theorem daoStatementIsDao : DaoStatement :=",
        f"  @{dao['theorem']}",
        "",
        "theorem conclusionIff :",
        f"    (∀ {a} {b} {c} {d} : DaoliKernelV2Export.Nat, WenEntry.conclusion {a} {b} {c} {d}) ↔ DaoEntry.conclusion :=",
        concl_iff_body,
        "",
        "section Substitutions",
        "set_option linter.unusedVariables false",
        "",
        f"theorem conclusionGlue ({a} {b} {c} {d} : DaoliKernelV2Export.Nat)",
        "    (hDao : DaoEntry.conclusion) :",
        f"    WenEntry.conclusion {a} {b} {c} {d} :=",
        f"  {concl_glue_body}",
        "",
        "end Substitutions",
        "",
        "theorem wenFromDao : WenStatement :=",
        f"  fun {a} {b} {c} {d} => conclusionGlue {a} {b} {c} {d} (@{dao['theorem']})",
        "",
        "theorem daoFromWen : DaoStatement :=",
        f"  conclusionIff.mp (@DaoliKernelV2Export.{cone.law_name})",
        "",
    ]

    all_helpers = helper_names + ["conclusionIff"]
    lines += _emit_guard_spec(
        spec=spec,
        data_bridges=db1,
        helpers=all_helpers,
        wen_entries=[
            (0, "carrier", a, ""),
            (1, "carrier", b, ""),
            (2, "carrier", c, ""),
            (3, "carrier", d, ""),
            (4, "conclusion", "conclusion", "conclusion"),
        ],
        dao_entries=[(0, "conclusion", "conclusion", "conclusion", "conclusionGlue")],
        full_ns=f"WenBridges.General.{mod}.{bns}",
        print_axioms=[
            "wenStatementIsExport",
            "daoStatementIsDao",
            "conclusionIff",
            "conclusionGlue",
            "wenFromDao",
            "daoFromWen",
        ],
    )
    lines += [f"end {bns}", "", f"end WenBridges.General.{mod}", ""]
    return "\n".join(lines)


def _emit_guard_spec(
    *,
    spec: Dict[str, object],
    data_bridges: Sequence[Tuple[str, str, str]],
    helpers: Sequence[str],
    wen_entries: Sequence[Tuple[int, str, str, str]],
    dao_entries: Sequence[Tuple[int, str, str, str, str]],
    full_ns: str,
    print_axioms: Sequence[str],
) -> List[str]:
    wen = spec["wen"]
    dao = spec["dao"]
    def _escape(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    lines = [
        "def spec : Guard.Spec where",
        f'  id := "{_escape(str(spec["id"]))}"',
        f'  wenZh := "{_escape(str(wen["name_zh"]))}"',
        f'  wenEn := "{_escape(str(wen["name_en"]))}"',
        f'  wenUnit := "{_escape(str(wen["unit"]))}"',
        f'  wenFile := "{_escape(str(wen["file"]))}"',
        f"  wenThm := ``DaoliKernelV2Export.{wen['name_en']}",
        f"  daoThm := ``{dao['theorem']}",
        f'  daoFile := "{_escape(str(dao["file"]))}"',
        "  wenStatement := ``WenStatement",
        "  daoStatement := ``DaoStatement",
        "  wenStatementIsExport := ``wenStatementIsExport",
        "  daoStatementIsDao := ``daoStatementIsDao",
    ]
    if data_bridges:
        lines.append("  dataBridges := [")
        for i, (w, d, t) in enumerate(data_bridges):
            sep = "," if i + 1 < len(data_bridges) else "]"
            lines.append(f"    (``{w}, ``{d}, ``{t}){sep}")
    else:
        lines.append("  dataBridges := []")
    lines.append("  helpers := [" + ", ".join(f"``{h}" for h in helpers) + "]")
    lines.append("  wenFromDao := ``wenFromDao")
    lines.append("  daoFromWen := ``daoFromWen")
    lines.append(f'  grade := "{_escape(str(spec["grade"]))}"')
    lines.append(f'  relation := "{_escape(str(spec["relation"]))}"')
    lines.append(f'  specialised := "{_escape(str(spec["specialised"]))}"')
    lines.append("  wenSide := [")
    for i, (idx, sort, name, entry_name) in enumerate(wen_entries):
        sep = "," if i + 1 < len(wen_entries) else "]"
        ent = f", entry := ``WenEntry.{entry_name}" if entry_name else ""
        lines.append(f'    {{ sort := "{sort}", index := {idx}, name := "{name}"{ent} }}{sep}')
    lines.append("  daoSide := [")
    for i, (idx, sort, name, entry_name, glue) in enumerate(dao_entries):
        sep = "," if i + 1 < len(dao_entries) else "]"
        ent = f", entry := ``DaoEntry.{entry_name}" if entry_name else ""
        lines.append(f'    {{ sort := "{sort}", index := {idx}, name := "{name}"{ent}, glue := ``{glue} }}{sep}')
    lines.append("")
    lines.append(f"#eval Guard.run spec `{full_ns}")
    lines.append("")
    for ax in print_axioms:
        lines.append(f"#print axioms {ax}")
    lines.append("")
    return lines


def synthesize(spec: Dict[str, object], corpus_text: str) -> str:
    cone = parse_cone(corpus_text, spec["wen"]["name_en"])
    pattern = spec["pattern"]
    if pattern == "relational_prop":
        return _synth_relational_prop(spec, cone)
    if pattern == "nat_scale_right_cancellative":
        return _synth_nat_scale_right_cancellative(spec, cone)
    if pattern == "nat_scale_interchange":
        return _synth_nat_scale_interchange(spec, cone)
    raise SpecError(f"unsupported pattern: {pattern!r}")


def output_path_for_spec(spec: Dict[str, object]) -> Path:
    return HERE / f"{spec['module']}.lean"


def process_spec(spec_path: Path, corpus_text: str, *, out_override: Optional[Path] = None, check: bool = False) -> Tuple[Path, bool]:
    spec = load_spec(spec_path)
    rendered = synthesize(spec, corpus_text)
    out = out_override if out_override is not None else output_path_for_spec(spec)
    if check:
        if not out.exists():
            raise SpecError(f"missing synthesized file: {out}")
        actual = out.read_text(encoding="utf-8")
        if actual != rendered:
            raise SpecError(
                f"{out.name} is out of date with {spec_path.name}; "
                f"re-run synth_bridge.py --spec {spec_path.relative_to(REPO)}"
            )
        return out, True
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(rendered, encoding="utf-8")
    return out, False


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--spec", type=Path, help="synthesize a single declarative JSON spec")
    grp.add_argument("--all", action="store_true", help="process all specs in wen/bridges/general/specs/")
    ap.add_argument("--out", type=Path, help="output .lean path (only valid with --spec)")
    ap.add_argument("--corpus", type=Path, default=DEFAULT_CORPUS, help="path to GeneralCorpus.lean")
    ap.add_argument("--specs-dir", type=Path, default=DEFAULT_SPECS_DIR, help="directory of *.json specs")
    ap.add_argument("--check", action="store_true", help="verify byte-for-byte match without writing")
    args = ap.parse_args(argv)

    if args.out is not None and args.all:
        raise SpecError("--out can only be used with --spec")
    if not args.corpus.exists():
        raise SpecError(f"corpus not found: {args.corpus}")
    corpus_text = args.corpus.read_text(encoding="utf-8")

    if args.spec is not None:
        out, checked = process_spec(args.spec.resolve(), corpus_text, out_override=args.out, check=args.check)
        verb = "OK (byte-identical)" if checked else "WROTE"
        print(f"{verb}: {out}")
        return 0

    spec_files = sorted(args.specs_dir.glob("*.json"))
    if not spec_files:
        raise SpecError(f"no *.json specs found in {args.specs_dir}")
    for sp in spec_files:
        out, checked = process_spec(sp, corpus_text, check=args.check)
        verb = "OK (byte-identical)" if checked else "WROTE"
        print(f"{verb}: {sp.name} -> {out.name}")
    print(f"OK: {len(spec_files)} spec(s) {'checked' if args.check else 'synthesized'}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SpecError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
