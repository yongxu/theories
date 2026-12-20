"""Independent 0-TCB witness & FullGlyphDelta replayer for Wen 4.0 (`05-wen4-first-principles`).

Pure Python 3.11+ stdlib ONLY (`-B -O`-safe: ZERO bare ``assert``, ZERO
``float`` literals or conversions, ZERO local home paths, ZERO fixed-bit bitmap
shortcuts, ZERO hardcoded domain story dictionaries, ZERO solver heuristics).

Supported witness & trajectory verification kinds:
- Legacy `04c` witnesses (100% backward-compatible):
  `finite_countermodel`, `yun_split_pair`, `farkas_rat`, `holonomy_cycle`,
  `horizon_shift`, `ambient_sidechannel`
- New `05-wen4-first-principles` exact `Fraction` 0-TCB verifiers:
  1. `coproduct_branch` (`分`: `inl`/`inr`/`case_sum` evaluation, universal
     copairing property, branch counterexample, and 5-element Heyting `H_5`
     disjunction-independence verification)
  2. `cover_gluing` (`覆`: `CoverSite` `localValid`, constructive `chartOf`
     coverage, `环贯` global glued section, and `环戾` holonomy / `general_map`
     obstruction verification)
  3. `stoch_simplex` (`F5` `混/并`: simplex normalization `sum p_i = 1`,
     convex mixture, Chapman-Kolmogorov kernel pushforward, independent tensor
     product `并` cross-multiplication vs correlated `合` exact `TV` distance,
     and `ratBayesRecover` exact detailed-balance & prior-fixed verification)
  4. `precond_compat` (open refinable `PrecondFiber` DAG four-way causal verdict
     `定 / 缺 / 逾 / 悖` with exact `Fraction` scale deficit, orthogonal `愿 [S3]`
     normative alert, and explicit `映` bridge verification)
  5. `replay_full_glyph_deltas` (`FullGlyphDelta` lossless four-account
     `ΔΦ · Δ信 · Δ变 · Δ子` trajectory commit replay, SHA-256 chain check,
     `WriteFootprint` pre/post write-isolation Frame Theorem check, nested
     `L1 -> L0` `subtape` `ZoomClosure` commutativity check, and optional
     `yu_ledger` / `yu_boundary_violation` / `combinator_focus_events` checks)
  6. `combinator_eval` (deterministic combinator algebra over `I × 临`,
     max-`(scope_depth, weight)` focus resolution without breaking equal-weight
     same-scope ties, `E-WEN4-PRONOUN-AMBIG` fail-closed verification, and
     explicit `WriteFootprint` root validation)
  7. `yu_lax_functor` (first-class `喻` lax functor dual-ledger `契` vs
     `▼ 裂蕴` verification, exact `Fraction` subadditive `lax_slack`, monotonic
     composition `yu2 ∘ yu1`, and real-time `喻逾其界` / `E-YU-BEYOND-BOUND`)
"""
from __future__ import annotations

import copy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import operator
import sys
from typing import Any

CANON_VERSION_05: str = "05-wen4-first-principles"

CANONICAL_STATE_ROOTS_10: tuple[str, ...] = (
    "EnvRoot",
    "WindowRoot",
    "ClaimRoot",
    "CausalRoot",
    "ScaleRoot",
    "AtlasRoot",
    "StochRoot",
    "TaintRoot",
    "GoalRoot",
    "LedgerRoot",
)

_ROOT_ALIAS_MAP: dict[str, str] = {
    "EnvRoot": "EnvRoot",
    "WindowRoot": "WindowRoot",
    "ClaimRoot": "ClaimRoot",
    "CausalRoot": "CausalRoot",
    "ScaleRoot": "ScaleRoot",
    "AtlasRoot": "AtlasRoot",
    "StochRoot": "StochRoot",
    "TaintRoot": "TaintRoot",
    "GoalRoot": "GoalRoot",
    "LedgerRoot": "LedgerRoot",
    "env": "EnvRoot",
    "window": "WindowRoot",
    "claim": "ClaimRoot",
    "causal": "CausalRoot",
    "scale": "ScaleRoot",
    "atlas": "AtlasRoot",
    "stoch": "StochRoot",
    "taint": "TaintRoot",
    "goal": "GoalRoot",
    "ledger": "LedgerRoot",
    "dom_morph_root": "EnvRoot",
    "yun_fiber_root": "WindowRoot",
    "branch_coprod_root": "ClaimRoot",
    "cover_atlas_root": "AtlasRoot",
    "stoch_couple_root": "StochRoot",
    "scale_vessel_root": "ScaleRoot",
    "lin_retire_root": "LedgerRoot",
    "wall_mode_root": "TaintRoot",
    "proof_goal_root": "GoalRoot",
    "turing_exec_root": "LedgerRoot",
}

_VALID_POLARITIES: frozenset[str] = frozenset({
    "≡", "▼", "▲", "⊕", "⋈", "⚡", "◇",
    "conservative", "coarsen_forget", "refine_split",
    "introduce_extend", "branch_fork", "shock_conflict", "modal_defer",
})

_FORBIDDEN_BITMAP_KEYS: frozenset[str] = frozenset({
    "w4tr_u16", "w4tr_bytes", "w4tr_hex", "w4tr_bitmap", "packed_u16_delta",
})

_BIN_OPS = {
    "add": operator.add,
    "sub": operator.sub,
    "mul": operator.mul,
    "le": operator.le,
    "lt": operator.lt,
    "ge": operator.ge,
    "gt": operator.gt,
}

_COPROD_AST_OPS: frozenset[str] = frozenset({
    "inl", "inr", "is_inl", "is_inr", "case_sum", "sum_elim", "match_sum",
})

# Five-element Heyting algebra H_5 = {bot < left, right < mid < top}
# anchoring Dao.Core.Structure.HeytingCoproduct.HeytingFive.
_H5_ELEMENTS: frozenset[str] = frozenset({"bot", "left", "right", "mid", "top"})
_H5_REGULAR_FOUR: frozenset[str] = frozenset({"bot", "left", "right", "top"})
_H5_LE: dict[str, frozenset[str]] = {
    "bot": frozenset({"bot", "left", "right", "mid", "top"}),
    "left": frozenset({"left", "mid", "top"}),
    "right": frozenset({"right", "mid", "top"}),
    "mid": frozenset({"mid", "top"}),
    "top": frozenset({"top"}),
}
_H5_ORDER: tuple[str, ...] = ("bot", "left", "right", "mid", "top")


@dataclass(frozen=True, slots=True)
class ReplayResult:
    """Verification outcome of an independent 0-TCB witness or trace replay."""

    ok: bool
    kind: str
    reason: str


def _reject_scalar(raw: Any) -> Any:
    raise ValueError(f"Forbidden scalar: {raw!r}")


def _reject_floats_deep(obj: Any, path: str = "$") -> None:
    """Fail-closed scan rejecting Python floats anywhere inside a payload."""
    if isinstance(obj, float):
        raise ValueError(f"Float value forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float):
                raise ValueError(f"Float key forbidden at {path}")
            _reject_floats_deep(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _reject_floats_deep(item, f"{path}[{idx}]")


def _strict_eq(a: Any, b: Any) -> bool:
    """Exact structural equality preventing Python ``True == 1`` bool/int confusion."""
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and (a is b)
    if isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction)):
        return Fraction(a) == Fraction(b)
    if isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)):
        if type(a) is not type(b) and (
            (isinstance(a, tuple) and len(a) == 2 and a[0] in ("__sum_inl__", "__sum_inr__"))
            or (isinstance(b, tuple) and len(b) == 2 and b[0] in ("__sum_inl__", "__sum_inr__"))
        ):
            return False
        return len(a) == len(b) and all(_strict_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, dict) and isinstance(b, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_eq(a[k], b[k]) for k in a)
    return type(a) is type(b) and a == b


def _parse_rat(raw: Any) -> Fraction:
    """Parse an exact rational value (`RatWire`) while strictly banning floats and bools."""
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, (bool, float)):
        raise ValueError(f"Forbidden scalar: {type(raw).__name__}")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, str):
        s = raw.strip()
        if not s or any(c in s for c in ".eE"):
            raise ValueError(f"Float or empty string forbidden: {raw!r}")
        if "/" in s:
            n_str, d_str = s.split("/", 1)
            n, d = int(n_str), int(d_str)
            return Fraction(n, d) if d > 0 else _reject_scalar(raw)
        return Fraction(int(s), 1)
    if isinstance(raw, dict) and "num" in raw and "den" in raw:
        pair: Any = (raw["num"], raw["den"])
    else:
        pair = raw
    if (
        isinstance(pair, (list, tuple))
        and len(pair) == 2
        and not any(isinstance(x, (bool, float)) for x in pair)
    ):
        n, d = int(pair[0]), int(pair[1])
        return Fraction(n, d) if d > 0 else _reject_scalar(raw)
    raise ValueError(f"Invalid RatWire: {raw!r}")


def _lookup(tbl: Any, key: Any, default: Any = None) -> Any:
    if not isinstance(tbl, dict):
        return default
    if not isinstance(key, bool):
        for k, v in tbl.items():
            if not isinstance(k, bool) and k == key:
                return v
    else:
        for k, v in tbl.items():
            if isinstance(k, bool) and k is key:
                return v
    str_key = ",".join(str(x) for x in key) if isinstance(key, tuple) else str(key)
    return tbl.get(str_key, default)


def _make_sum_val(tag: str, payload: Any) -> tuple[str, Any]:
    if tag == "inl":
        return ("__sum_inl__", payload)
    if tag == "inr":
        return ("__sum_inr__", payload)
    raise ValueError(f"Invalid coproduct constructor tag: {tag!r}")


def _as_sum_val(val: Any) -> tuple[str, Any]:
    if isinstance(val, tuple) and len(val) == 2:
        if val[0] == "__sum_inl__":
            return ("inl", val[1])
        if val[0] == "__sum_inr__":
            return ("inr", val[1])
        if val[0] in ("inl", "inr"):
            return (val[0], val[1])
    if isinstance(val, dict):
        tag = val.get("sum_tag") or val.get("tag")
        if tag in ("inl", "inr") and ("value" in val or "arg" in val):
            payload = val["value"] if "value" in val else val["arg"]
            return (tag, payload)
    raise ValueError(f"Expected coproduct inl/inr value, got {val!r}")


def _eval(node: Any, env: dict[str, Any], model: dict[str, Any]) -> Any:
    """Evaluate finite first-order + coproduct `分` (`inl`/`inr`/`case_sum`) AST."""
    if isinstance(node, float):
        return _reject_scalar(node)
    if not isinstance(node, dict):
        if isinstance(node, str) and node in env:
            return env[node]
        return node
    if "sum_tag" in node and ("value" in node or "arg" in node) and "op" not in node and "kind" not in node:
        raw_payload = node["value"] if "value" in node else node["arg"]
        return _make_sum_val(str(node["sum_tag"]), _eval(raw_payload, env, model))
    op = node.get("op") or node.get("kind")
    if op == "var":
        return env[node["name"]]
    if op in ("bool", "lit", "int", "rat"):
        v = node["value"]
        if isinstance(v, float):
            return _reject_scalar(v)
        if op == "bool":
            if not isinstance(v, bool):
                raise ValueError(f"bool literal requires bool, got {v!r}")
            return v
        if op == "int":
            if isinstance(v, bool) or not isinstance(v, int):
                raise ValueError(f"int literal requires int, got {v!r}")
            return v
        if op == "rat":
            return _parse_rat(v)
        if isinstance(v, dict) and ("sum_tag" in v or "tag" in v) and ("value" in v or "arg" in v):
            t, p = _as_sum_val(v)
            return _make_sum_val(t, _eval(p, env, model))
        return _parse_rat(v) if isinstance(v, (list, dict)) else v
    if op in ("inl", "inr"):
        raw_arg = node["arg"] if "arg" in node else node["value"]
        return _make_sum_val(op, _eval(raw_arg, env, model))
    if op in ("is_inl", "is_inr"):
        raw_arg = node["arg"] if "arg" in node else node["value"]
        tag, _ = _as_sum_val(_eval(raw_arg, env, model))
        return tag == ("inl" if op == "is_inl" else "inr")
    if op in ("case_sum", "sum_elim", "match_sum"):
        scrut_node = (
            node["scrutinee"]
            if "scrutinee" in node
            else (node["target"] if "target" in node else node["arg"])
        )
        tag, payload = _as_sum_val(_eval(scrut_node, env, model))
        if tag == "inl":
            if isinstance(node.get("inl_branch"), dict):
                br = node["inl_branch"]
                var_name = str(br.get("var", "_inl"))
                return _eval(br["body"], {**env, var_name: payload}, model)
            if "inl_body" in node or "left_body" in node:
                var_name = str(node.get("inl_var", node.get("left_var", "_inl")))
                body = node["inl_body"] if "inl_body" in node else node["left_body"]
                return _eval(body, {**env, var_name: payload}, model)
            if "inl_map" in node or "left_map" in node:
                mp = node.get("inl_map") or node.get("left_map")
                res = _lookup(mp, payload)
                return res if res is not None else _reject_scalar("missing inl_map key")
            raise ValueError("case_sum missing inl branch")
        if isinstance(node.get("inr_branch"), dict):
            br = node["inr_branch"]
            var_name = str(br.get("var", "_inr"))
            return _eval(br["body"], {**env, var_name: payload}, model)
        if "inr_body" in node or "right_body" in node:
            var_name = str(node.get("inr_var", node.get("right_var", "_inr")))
            body = node["inr_body"] if "inr_body" in node else node["right_body"]
            return _eval(body, {**env, var_name: payload}, model)
        if "inr_map" in node or "right_map" in node:
            mp = node.get("inr_map") or node.get("right_map")
            res = _lookup(mp, payload)
            return res if res is not None else _reject_scalar("missing inr_map key")
        raise ValueError("case_sum missing inr branch")
    if op in ("app", "fn", "pred", "call"):
        args = tuple(_eval(a, env, model) for a in node.get("args", ()))
        key = args[0] if len(args) == 1 else args
        if op in ("app", "fn"):
            res = _lookup(model.get("functions", {}).get(node["name"], {}), key)
            return res if res is not None else _reject_scalar(f"missing fn {node['name']}")
        tbl = model.get("predicates", {}).get(node["name"], {})
        if isinstance(tbl, list):
            single = args[0] if len(args) == 1 else list(args)
            return any(_strict_eq(single, it) or _strict_eq(list(args), it) for it in tbl)
        return bool(_lookup(tbl, key, False))
    if op in _BIN_OPS:
        lhs = _parse_rat(_eval(node["left"], env, model))
        rhs = _parse_rat(_eval(node["right"], env, model))
        return _BIN_OPS[op](lhs, rhs)
    if op in ("eq", "neq", "iff"):
        eq_val = _strict_eq(_eval(node["left"], env, model), _eval(node["right"], env, model))
        return (not eq_val) if op == "neq" else eq_val
    if op in ("pair", "fst", "snd"):
        if op == "pair":
            return (_eval(node["left"], env, model), _eval(node["right"], env, model))
        pair_val = _eval(node["arg"], env, model)
        if not isinstance(pair_val, (tuple, list)) or len(pair_val) != 2:
            raise ValueError(f"fst/snd requires 2-tuple, got {pair_val!r}")
        return pair_val[0 if op == "fst" else 1]
    if op == "not":
        return not bool(_eval(node["arg"], env, model))
    if op == "implies":
        ante = node["left"] if "left" in node else node["ante"]
        cons = node["right"] if "right" in node else node["cons"]
        return (not bool(_eval(ante, env, model))) or bool(_eval(cons, env, model))
    if op in ("and", "or"):
        items = node.get("args") if isinstance(node.get("args"), list) else [node["left"], node["right"]]
        vals = [bool(_eval(it, env, model)) for it in items]
        return all(vals) if op == "and" else any(vals)
    if op in ("forall", "exists"):
        dom = node.get("domain", model.get("domain", []))
        if not isinstance(dom, list) or not dom:
            raise ValueError("quantifier requires non-empty domain list")
        guard, body, var = node.get("guard"), node["body"], node["var"]
        for item in dom:
            sub = {**env, var: item}
            if guard is None or bool(_eval(guard, sub, model)):
                if bool(_eval(body, sub, model)) == (op == "exists"):
                    return op == "exists"
        return op == "forall"
    raise ValueError(f"Unsupported AST op: {op!r}")


# ============================================================================
# 1. Legacy 04c Witnesses (100% Backward-Compatible)
# ============================================================================

def _verify_finite_countermodel(w: dict[str, Any]) -> ReplayResult:
    model = dict(w.get("model") or w)
    if (
        (not isinstance(model.get("domain"), list) or not model["domain"])
        and isinstance(model.get("domain_size"), int)
        and not isinstance(model.get("domain_size"), bool)
        and model["domain_size"] > 0
    ):
        model["domain"] = list(range(model["domain_size"]))
    dom = model.get("domain")
    premises = w.get("premises")
    claim = w.get("claim") if "claim" in w else w.get("conclusion")
    if not isinstance(dom, list) or not dom or not isinstance(premises, list) or claim is None:
        return ReplayResult(False, "finite_countermodel", "missing domain, premises, or claim")
    fns = model.get("functions")
    if fns is not None:
        dom_has_bool = any(isinstance(d, bool) for d in dom)
        if not isinstance(fns, dict):
            return ReplayResult(False, "finite_countermodel", "functions must be a dict")
        for tbl in fns.values():
            if not isinstance(tbl, dict):
                return ReplayResult(False, "finite_countermodel", "function table must be a dict")
            for v in tbl.values():
                if isinstance(v, bool) and not dom_has_bool:
                    return ReplayResult(False, "finite_countermodel", "bool smuggled into non-bool domain")
                if not any(_strict_eq(v, d) for d in dom):
                    return ReplayResult(False, "finite_countermodel", "function image outside domain")
    env = dict(model.get("assignment") or model.get("vars") or {})
    for idx, prem in enumerate(premises):
        if not bool(_eval(prem, env, model)):
            return ReplayResult(False, "finite_countermodel", f"premise[{idx}] evaluated False")
    if bool(_eval(claim, env, model)):
        return ReplayResult(False, "finite_countermodel", "claim evaluated True")
    return ReplayResult(True, "finite_countermodel", "all premises True and claim False")


def _verify_yun_split_pair(w: dict[str, Any]) -> ReplayResult:
    pair = w.get("pair")
    u1, u2 = (pair[0], pair[1]) if isinstance(pair, list) and len(pair) == 2 else (w.get("u1"), w.get("u2"))
    if u1 is None or u2 is None:
        return ReplayResult(False, "yun_split_pair", "missing witness pair")

    def attr(field: str) -> tuple[Any, Any]:
        if f"{field}_map" in w:
            return _lookup(w[f"{field}_map"], u1), _lookup(w[f"{field}_map"], u2)
        if f"{field}_u1" in w and f"{field}_u2" in w:
            return w[f"{field}_u1"], w[f"{field}_u2"]
        if isinstance(u1, dict) and isinstance(u2, dict) and field in u1 and field in u2:
            return u1[field], u2[field]
        if field == "proj" and w.get("view_agree") is True:
            return (True, True)
        return (None, None)

    p1, p2 = attr("proj")
    v1, v2 = attr("prop")
    if p1 is None or p2 is None or not _strict_eq(p1, p2):
        return ReplayResult(False, "yun_split_pair", "proj(u1) != proj(u2)")
    if v1 is None or v2 is None or _strict_eq(v1, v2):
        return ReplayResult(False, "yun_split_pair", "prop(u1) == prop(u2)")
    return ReplayResult(True, "yun_split_pair", "proj(u1) == proj(u2) and prop(u1) != prop(u2)")


def _verify_farkas_rat(w: dict[str, Any]) -> ReplayResult:
    lam_r = w.get("lambda") if "lambda" in w else w.get("multipliers")
    a_r = w.get("A") if "A" in w else w.get("matrix")
    b_r = w.get("b") if "b" in w else w.get("rhs")
    if not isinstance(lam_r, list) or not isinstance(a_r, list) or not isinstance(b_r, list) or not lam_r:
        return ReplayResult(False, "farkas_rat", "missing lambda, A, or b")
    lam = [_parse_rat(x) for x in lam_r]
    b = [_parse_rat(x) for x in b_r]
    a = [[_parse_rat(c) for c in r] for r in a_r if isinstance(r, list)]
    if len(a) != len(a_r):
        return ReplayResult(False, "farkas_rat", "matrix rows must be lists")
    ncols = len(a[0]) if a else 0
    if len(lam) != len(a) or len(lam) != len(b) or any(len(r) != ncols for r in a) or any(li < 0 for li in lam):
        return ReplayResult(False, "farkas_rat", "invalid dimensions or negative multiplier")
    form = w.get("form", "eq")
    if form not in ("eq", "le", "ge"):
        return ReplayResult(False, "farkas_rat", f"unsupported Farkas form: {form!r}")
    lam_a = [sum(lam[i] * a[i][j] for i in range(len(lam))) for j in range(ncols)]
    if (
        (form == "eq" and any(v != 0 for v in lam_a))
        or (form == "le" and any(v > 0 for v in lam_a))
        or (form == "ge" and any(v < 0 for v in lam_a))
        or sum(lam[i] * b[i] for i in range(len(lam))) >= 0
    ):
        return ReplayResult(False, "farkas_rat", "Farkas sign condition failed")
    if w.get("scale_kind") == "Nat" and all(k in w for k in ("r0", "floor", "delta", "t_star")):
        r0 = _parse_rat(w["r0"])
        floor = _parse_rat(w["floor"])
        delta = _parse_rat(w["delta"])
        t_star = w["t_star"]
        if (
            any(x.denominator != 1 for x in (r0, floor, delta))
            or delta <= 0
            or not isinstance(t_star, int)
            or isinstance(t_star, bool)
            or t_star <= 0
            or (r0 - t_star * delta >= floor)
        ):
            return ReplayResult(False, "farkas_rat", "Nat integrality or exhaustion T* failed")
    return ReplayResult(True, "farkas_rat", "exact Farkas certificate verified")


def _verify_holonomy_cycle(w: dict[str, Any]) -> ReplayResult:
    edges = w.get("edges") if "edges" in w else w.get("transitions")
    if not isinstance(edges, list) or not edges:
        return ReplayResult(False, "holonomy_cycle", "missing cycle edges")
    if all(isinstance(e, dict) and "src" in e and "dst" in e for e in edges):
        if any(edges[i]["dst"] != edges[(i + 1) % len(edges)]["src"] for i in range(len(edges))):
            return ReplayResult(False, "holonomy_cycle", "edges do not form a closed cycle")
    perms = [e.get("perm", e.get("map")) if isinstance(e, dict) else e for e in edges]
    if all(isinstance(p, list) for p in perms):
        n = len(perms[0])
        if n == 0 or any(len(p) != n or any(isinstance(x, bool) for x in p) or sorted(p) != list(range(n)) for p in perms):
            return ReplayResult(False, "holonomy_cycle", "invalid edge bijection")
        cur = list(range(n))
        for p in perms:
            cur = [p[x] for x in cur]
        ok = cur != list(range(n))
        return ReplayResult(ok, "holonomy_cycle", "holonomy != identity" if ok else "holonomy equals identity")
    if w.get("group") == "Z2" or all(isinstance(p, int) and not isinstance(p, bool) for p in perms):
        mod = w.get("modulus", 2)
        if isinstance(mod, bool) or not isinstance(mod, int) or mod <= 0:
            return ReplayResult(False, "holonomy_cycle", "invalid modulus")
        if any(isinstance(p, bool) or not isinstance(p, int) for p in perms):
            return ReplayResult(False, "holonomy_cycle", "invalid modular edge shift")
        total = sum(int(p) for p in perms) % mod
        return ReplayResult(total != 0, "holonomy_cycle", f"modular holonomy defect={total}")
    return ReplayResult(False, "holonomy_cycle", "unsupported edge representation")


# ============================================================================
# 2. Wen 4.0 (`05`) Coproduct `分` Witness (`coproduct_branch`)
# ============================================================================

def _ast_contains_coprod(node: Any) -> bool:
    if isinstance(node, dict):
        if (node.get("op") or node.get("kind")) in _COPROD_AST_OPS:
            return True
        if node.get("sum_tag") in ("inl", "inr"):
            return True
        return any(_ast_contains_coprod(v) for v in node.values())
    if isinstance(node, (list, tuple)):
        return any(_ast_contains_coprod(x) for x in node)
    return False


def _h5_meet(a: str, b: str) -> str:
    if b in _H5_LE[a]:
        return a
    if a in _H5_LE[b]:
        return b
    if {a, b} == {"left", "right"}:
        return "bot"
    raise ValueError(f"Invalid H_5 pair: {a!r}, {b!r}")


def _h5_join(a: str, b: str) -> str:
    if b in _H5_LE[a]:
        return b
    if a in _H5_LE[b]:
        return a
    if {a, b} == {"left", "right"}:
        return "mid"
    raise ValueError(f"Invalid H_5 pair: {a!r}, {b!r}")


def _h5_imp(a: str, b: str) -> str:
    # Greatest c in H_5 such that meet(a, c) <= b
    best = "bot"
    for cand in _H5_ORDER:
        if b in _H5_LE[_h5_meet(a, cand)] and cand in _H5_LE[best]:
            best = cand
        elif b in _H5_LE[_h5_meet(a, cand)] and best in _H5_LE[cand]:
            best = cand
    return best


def _eval_heyting5_disjunction_free(formula: Any, valuation: dict[str, str]) -> str:
    """Evaluate a strictly disjunction-free IPC formula in 5-element Heyting algebra H_5."""
    if not isinstance(formula, dict):
        raise ValueError("H_5 formula must be an AST object")
    op = formula.get("op") or formula.get("kind")
    if op in ("or", "join", "case_sum", "sum_elim", "match_sum"):
        raise ValueError("Disjunction/coproduct forbidden in disjunction-free H_5 formula")
    if op == "bot":
        return "bot"
    if op == "top":
        return "top"
    if op == "var":
        val = str(valuation[str(formula["name"])])
        if val not in _H5_ELEMENTS:
            raise ValueError(f"Invalid H_5 valuation element: {val!r}")
        return val
    if op == "neg":
        return _h5_imp(_eval_heyting5_disjunction_free(formula["arg"], valuation), "bot")
    if op == "and":
        lhs = _eval_heyting5_disjunction_free(formula["left"], valuation)
        rhs = _eval_heyting5_disjunction_free(formula["right"], valuation)
        return _h5_meet(lhs, rhs)
    if op in ("imp", "implies"):
        ante = formula["left"] if "left" in formula else formula["ante"]
        cons = formula["right"] if "right" in formula else formula["cons"]
        return _h5_imp(
            _eval_heyting5_disjunction_free(ante, valuation),
            _eval_heyting5_disjunction_free(cons, valuation),
        )
    raise ValueError(f"Unsupported H_5 formula op: {op!r}")


def _verify_coproduct_branch(w: dict[str, Any], kind: str = "coproduct_branch") -> ReplayResult:
    """Verify constructive coproduct `分` (`inl`/`inr`/`case_sum`) evaluation or counterexample."""
    model = dict(w.get("model") or {})
    base_env = dict(w.get("env") or model.get("assignment") or model.get("vars") or {})
    mode = str(w.get("mode") or w.get("check") or "")
    checks_done = 0

    # 1. HeytingFive (H_5) disjunction-independence witness
    if mode == "heyting5_independence" or "heyting5_formula" in w:
        formula = w.get("heyting5_formula") or w.get("formula")
        raw_val = w.get("valuation") or {"0": "left", "1": "right"}
        if not isinstance(raw_val, dict) or not raw_val:
            return ReplayResult(False, kind, "invalid H_5 valuation")
        valuation = {str(k): str(v) for k, v in raw_val.items()}
        if any(v not in _H5_REGULAR_FOUR for v in valuation.values()):
            return ReplayResult(False, kind, "H_5 separating valuation must lie in RegularFour")
        v0 = valuation.get("0", "left")
        v1 = valuation.get("1", "right")
        target_or = _h5_join(v0, v1)
        actual_val = _eval_heyting5_disjunction_free(formula, valuation)
        if actual_val not in _H5_REGULAR_FOUR or actual_val == target_or:
            return ReplayResult(False, kind, "formula failed H_5 RegularFour separation from left v right = mid")
        checks_done += 1

    # 2. Explicit `inl`/`inr`/`case_sum` evaluation checks
    eval_items: list[dict[str, Any]] = []
    if isinstance(w.get("evaluations"), list):
        if not w["evaluations"]:
            return ReplayResult(False, kind, "evaluations list cannot be empty")
        eval_items.extend(w["evaluations"])
    elif "expr" in w and "expected" in w:
        eval_items.append({"expr": w["expr"], "expected": w["expected"], "env": base_env})

    for idx, item in enumerate(eval_items):
        if not isinstance(item, dict) or "expr" not in item or "expected" not in item:
            return ReplayResult(False, kind, f"malformed evaluation[{idx}]")
        if not _ast_contains_coprod(item["expr"]):
            return ReplayResult(False, kind, f"evaluation[{idx}] does not exercise inl/inr/case_sum")
        item_env = {**base_env, **dict(item.get("env") or {})}
        actual = _eval(item["expr"], item_env, model)
        expected = _eval(item["expected"], item_env, model)
        if not _strict_eq(actual, expected):
            return ReplayResult(False, kind, f"evaluation[{idx}] mismatch: {actual!r} != {expected!r}")
        checks_done += 1

    # 3. Categorical coproduct universal property (`coproductUniversalIff`) or copairing counterexample
    if any(k in w for k in ("left_fn", "right_fn", "copair_fn")):
        left_dom = w.get("left_domain")
        right_dom = w.get("right_domain")
        left_fn = w.get("left_fn")
        right_fn = w.get("right_fn")
        copair_fn = w.get("copair_fn")
        if (
            not isinstance(left_dom, list) or not left_dom
            or not isinstance(right_dom, list) or not right_dom
            or not isinstance(left_fn, dict) or not isinstance(right_fn, dict)
            or not isinstance(copair_fn, dict)
        ):
            return ReplayResult(False, kind, "universal property requires non-empty domains and fn tables")

        def eval_sum_elim(tag: str, val: Any) -> Any:
            fn_tbl = left_fn if tag == "inl" else right_fn
            out = _lookup(fn_tbl, val)
            if out is None:
                raise ValueError(f"missing {tag} function entry for {val!r}")
            return out

        def eval_copair(tag: str, val: Any) -> Any:
            nested = copair_fn.get(tag)
            if isinstance(nested, dict):
                out = _lookup(nested, val)
            else:
                out = _lookup(copair_fn, f"{tag}:{val}")
                if out is None:
                    out = _lookup(copair_fn, (tag, val))
            if out is None:
                raise ValueError(f"missing copair_fn entry for ({tag}, {val!r})")
            return out

        if mode in ("counterexample", "universal_counterexample") or "counterexample_input" in w:
            ce = w.get("counterexample_input")
            if not isinstance(ce, dict):
                return ReplayResult(False, kind, "universal counterexample requires counterexample_input")
            ce_tag, ce_val = _as_sum_val(ce)
            dom_list = left_dom if ce_tag == "inl" else right_dom
            if not any(_strict_eq(ce_val, d) for d in dom_list):
                return ReplayResult(False, kind, "counterexample_input outside declared branch domain")
            if _strict_eq(eval_copair(ce_tag, ce_val), eval_sum_elim(ce_tag, ce_val)):
                return ReplayResult(False, kind, "copair_fn agrees with sumElim at claimed counterexample")
            checks_done += 1
        else:
            for a in left_dom:
                if not _strict_eq(eval_copair("inl", a), eval_sum_elim("inl", a)):
                    return ReplayResult(False, kind, f"copair_fn(inl {a!r}) != left_fn({a!r})")
            for b in right_dom:
                if not _strict_eq(eval_copair("inr", b), eval_sum_elim("inr", b)):
                    return ReplayResult(False, kind, f"copair_fn(inr {b!r}) != right_fn({b!r})")
            checks_done += 1

    # 4. Branch counterexample refutation (`premises` all True, witnessed `inl`/`inr` branch claim False)
    if "claim" in w or "failing_branch" in w or mode == "branch_counterexample":
        premises = w.get("premises", [])
        if not isinstance(premises, list):
            return ReplayResult(False, kind, "premises must be a list")
        eval_env = dict(base_env)
        if "scrutinee" in w:
            scrut_val = _eval(w["scrutinee"], eval_env, model)
            scrut_tag, scrut_payload = _as_sum_val(scrut_val)
            if "failing_branch" in w and w["failing_branch"] != scrut_tag:
                return ReplayResult(False, kind, "scrutinee tag does not match failing_branch")
            scrut_name = str(w.get("scrutinee_var", "_scrutinee"))
            eval_env[scrut_name] = _make_sum_val(scrut_tag, scrut_payload)
        elif "failing_branch" in w:
            return ReplayResult(False, kind, "failing_branch requires explicit scrutinee")
        claim = w.get("claim")
        if claim is None and "scrutinee" in w and ("inl_body" in w or "inl_branch" in w):
            claim = {
                "op": "case_sum",
                "scrutinee": {"op": "var", "name": str(w.get("scrutinee_var", "_scrutinee"))},
                **{k: w[k] for k in ("inl_var", "inl_body", "inr_var", "inr_body", "inl_branch", "inr_branch") if k in w},
            }
        if claim is None or (not _ast_contains_coprod(claim) and "scrutinee" not in w):
            return ReplayResult(False, kind, "branch counterexample requires coproduct claim or scrutinee")
        for idx, prem in enumerate(premises):
            if not bool(_eval(prem, eval_env, model)):
                return ReplayResult(False, kind, f"premise[{idx}] evaluated False")
        if bool(_eval(claim, eval_env, model)):
            return ReplayResult(False, kind, "branch counterexample claim evaluated True")
        checks_done += 1

    if checks_done == 0:
        return ReplayResult(False, kind, "empty coproduct_branch witness")
    return ReplayResult(True, kind, f"coproduct_branch verified ({checks_done} check(s))")


# ============================================================================
# 3. Wen 4.0 (`05`) Covering & Colimit Gluing `覆` Witness (`cover_gluing`)
# ============================================================================

def _normalize_cover_site(
    w: dict[str, Any],
) -> tuple[list[Any], dict[str, dict[str, Any]], dict[Any, str], list[Any] | None]:
    points = w.get("points")
    if not isinstance(points, list) or not points or any(isinstance(p, (bool, float, dict, list)) for p in points):
        raise ValueError("CoverSite requires non-empty scalar points list")
    if len(set(points)) != len(points):
        raise ValueError("CoverSite points must be distinct")

    raw_patches = w.get("patches")
    patches: dict[str, dict[str, Any]] = {}
    if isinstance(raw_patches, dict) and raw_patches:
        for pid, pspec in raw_patches.items():
            if isinstance(pspec, list):
                patches[str(pid)] = {"covers": list(pspec)}
            elif isinstance(pspec, dict):
                patches[str(pid)] = dict(pspec)
            else:
                raise ValueError(f"Invalid patch spec for {pid!r}")
    elif isinstance(raw_patches, list) and raw_patches:
        for item in raw_patches:
            if not isinstance(item, dict) or "id" not in item:
                raise ValueError("Patch list entries must be objects with 'id'")
            pid = str(item["id"])
            if pid in patches:
                raise ValueError(f"Duplicate patch id: {pid!r}")
            patches[pid] = dict(item)
    else:
        raise ValueError("CoverSite requires non-empty patches")

    covered_union: set[Any] = set()
    for pid, pspec in patches.items():
        cov = pspec.get("covers")
        if not isinstance(cov, list) or not cov:
            raise ValueError(f"Patch {pid!r} requires non-empty covers list")
        if any(not any(_strict_eq(x, pt) for pt in points) for x in cov):
            raise ValueError(f"Patch {pid!r} covers unknown point outside CoverSite.points")
        covered_union.update(cov)
    if len(covered_union) != len(points):
        raise ValueError("Patches do not cover all points of CoverSite")

    raw_chart_of = w.get("chartOf") if "chartOf" in w else w.get("chart_of")
    if not isinstance(raw_chart_of, dict):
        raise ValueError("CoverSite requires constructive chartOf mapping")
    chart_of: dict[Any, str] = {}
    for pt in points:
        chosen = _lookup(raw_chart_of, pt)
        if chosen is None or str(chosen) not in patches:
            raise ValueError(f"chartOf missing valid patch for point {pt!r}")
        chosen_id = str(chosen)
        if not any(_strict_eq(pt, c) for c in patches[chosen_id]["covers"]):
            raise ValueError(f"chartCovers violated: chartOf({pt!r})={chosen_id!r} does not cover {pt!r}")
        chart_of[pt] = chosen_id

    raw_sections = w.get("sections")
    if isinstance(raw_sections, dict):
        for pid, sec in raw_sections.items():
            if str(pid) in patches and "section" not in patches[str(pid)]:
                patches[str(pid)]["section"] = sec
    raw_constraints = w.get("local_constraints") or w.get("localValid") or w.get("local_valid")
    if isinstance(raw_constraints, dict):
        for pid, cspec in raw_constraints.items():
            if str(pid) in patches and "constraints" not in patches[str(pid)] and "admissible_sections" not in patches[str(pid)]:
                if isinstance(cspec, list) and cspec and all(isinstance(x, dict) and "op" not in x and "kind" not in x and "rel" not in x for x in cspec):
                    patches[str(pid)]["admissible_sections"] = cspec
                elif isinstance(cspec, list):
                    patches[str(pid)]["constraints"] = cspec
                else:
                    raise ValueError(f"Unsupported localValid spec for patch {pid!r}")

    values = w.get("values")
    if values is not None:
        if not isinstance(values, list) or not values:
            raise ValueError("values domain, when present, must be a non-empty list")
    return points, patches, chart_of, values


def _patch_has_verifiable_local_law(pspec: dict[str, Any], has_general_edges: bool) -> bool:
    if isinstance(pspec.get("admissible_sections"), list) and pspec["admissible_sections"]:
        return True
    if isinstance(pspec.get("constraints"), list):
        return True
    return has_general_edges


def _eval_patch_local_valid(
    pid: str,
    pspec: dict[str, Any],
    sec: dict[Any, Any],
    values: list[Any] | None,
    model: dict[str, Any],
) -> bool:
    covers = pspec["covers"]
    local_env: dict[str, Any] = {}
    for pt in covers:
        val = _lookup(sec, pt)
        if val is None and pt not in sec and str(pt) not in sec:
            return False
        if values is not None and not any(_strict_eq(val, v) for v in values):
            return False
        local_env[str(pt)] = val

    adm = pspec.get("admissible_sections")
    if isinstance(adm, list):
        if not adm:
            return False
        matched = False
        for cand in adm:
            if isinstance(cand, dict) and all(_strict_eq(_lookup(cand, pt), local_env[str(pt)]) for pt in covers):
                matched = True
                break
        if not matched:
            return False

    constraints = pspec.get("constraints")
    if isinstance(constraints, list):
        for c in constraints:
            if isinstance(c, dict) and "rel" in c and "lhs" in c and "rhs" in c:
                lv = local_env[str(c["lhs"])]
                rv = local_env[str(c["rhs"])]
                rel = c["rel"]
                if rel == "eq" and not _strict_eq(lv, rv):
                    return False
                if rel == "neq" and _strict_eq(lv, rv):
                    return False
                if rel == "map":
                    mapped = _lookup(c.get("map"), lv)
                    if mapped is None or not _strict_eq(mapped, rv):
                        return False
                if rel not in ("eq", "neq", "map"):
                    raise ValueError(f"Unsupported local relation {rel!r} on patch {pid!r}")
            else:
                if not bool(_eval(c, local_env, model)):
                    return False
    return True


def _enumerate_patch_valid_sections(
    pid: str,
    pspec: dict[str, Any],
    values: list[Any] | None,
    model: dict[str, Any],
) -> list[dict[Any, Any]]:
    covers = pspec["covers"]
    adm = pspec.get("admissible_sections")
    if isinstance(adm, list) and adm:
        valid_out: list[dict[Any, Any]] = []
        for cand in adm:
            if isinstance(cand, dict) and _eval_patch_local_valid(pid, pspec, cand, values, model):
                valid_out.append({pt: _lookup(cand, pt) for pt in covers})
        return valid_out
    if values is None:
        raise ValueError(f"Patch {pid!r} requires finite 'values' or 'admissible_sections' to enumerate localValid")
    total_combos = 1
    for _ in covers:
        total_combos *= len(values)
        if total_combos > 16384:
            raise ValueError("CoverSite finite enumeration exceeds 16384-state safety cap")
    results: list[dict[Any, Any]] = []

    def backtrack(idx: int, cur: dict[Any, Any]) -> None:
        if idx == len(covers):
            if _eval_patch_local_valid(pid, pspec, cur, values, model):
                results.append(dict(cur))
            return
        pt = covers[idx]
        for v in values:
            cur[pt] = v
            backtrack(idx + 1, cur)
        cur.pop(pt, None)

    backtrack(0, {})
    return results


def _verify_cover_gluing(w: dict[str, Any]) -> ReplayResult:
    """Verify `覆` (`CoverSite`) `localValid`, `chartOf`, `环贯` global section or `环戾` twist."""
    points, patches, chart_of, values = _normalize_cover_site(w)
    model = dict(w.get("model") or {})
    edges = w.get("edges") or w.get("transitions") or w.get("cycle")
    has_edges = isinstance(edges, list) and len(edges) > 0
    for pid, pspec in patches.items():
        if not _patch_has_verifiable_local_law(pspec, has_edges):
            return ReplayResult(False, "cover_gluing", f"patch {pid!r} lacks verifiable localValid specification")

    outcome = str(w.get("outcome") or w.get("verdict") or "")
    if outcome in ("环贯", "glued", "global_glue"):
        sections: dict[str, dict[Any, Any]] = {}
        for pid, pspec in patches.items():
            sec = pspec.get("section")
            if not isinstance(sec, dict):
                return ReplayResult(False, "cover_gluing", f"missing local section for patch {pid!r}")
            if not _eval_patch_local_valid(pid, pspec, sec, values, model):
                return ReplayResult(False, "cover_gluing", f"localValid failed on patch {pid!r}")
            sections[pid] = sec

        # Pairwise overlap agreement (`CompatCocone.overlapAgree`)
        patch_ids = list(patches.keys())
        for i in range(len(patch_ids)):
            p1 = patch_ids[i]
            cov1 = patches[p1]["covers"]
            for j in range(i + 1, len(patch_ids)):
                p2 = patch_ids[j]
                for pt in patches[p2]["covers"]:
                    if any(_strict_eq(pt, c) for c in cov1):
                        v1 = _lookup(sections[p1], pt)
                        v2 = _lookup(sections[p2], pt)
                        if not _strict_eq(v1, v2):
                            return ReplayResult(
                                False,
                                "cover_gluing",
                                f"overlap mismatch between {p1!r} and {p2!r} at point {pt!r}",
                            )

        # Optional general_map edge transport compatibility
        if has_edges:
            for idx, e in enumerate(edges):
                if not isinstance(e, dict) or "src" not in e or "dst" not in e:
                    return ReplayResult(False, "cover_gluing", f"malformed transition edge[{idx}]")
                src_id, dst_id = str(e["src"]), str(e["dst"])
                if src_id not in patches or dst_id not in patches:
                    return ReplayResult(False, "cover_gluing", f"unknown patch in edge[{idx}]")
                overlap = [
                    pt for pt in patches[src_id]["covers"]
                    if any(_strict_eq(pt, c) for c in patches[dst_id]["covers"])
                ]
                if not overlap:
                    return ReplayResult(False, "cover_gluing", f"edge[{idx}] patches have empty overlap")
                if "map" in e:
                    mp = e["map"]
                    for pt in overlap:
                        sv = _lookup(sections[src_id], pt)
                        dv = _lookup(sections[dst_id], pt)
                        mapped = mp[sv] if isinstance(mp, list) and isinstance(sv, int) and not isinstance(sv, bool) and 0 <= sv < len(mp) else _lookup(mp, sv)
                        if mapped is None or not _strict_eq(mapped, dv):
                            return ReplayResult(False, "cover_gluing", f"general_map edge[{idx}] violated at {pt!r}")

        # Constructive glued global section via `chartOf` (`glueOfCompatCocone`)
        glued: dict[Any, Any] = {pt: _lookup(sections[chart_of[pt]], pt) for pt in points}
        claimed_global = w.get("global_section")
        if claimed_global is not None:
            if not isinstance(claimed_global, dict):
                return ReplayResult(False, "cover_gluing", "global_section must be an object")
            for pt in points:
                if not _strict_eq(_lookup(claimed_global, pt), glued[pt]):
                    return ReplayResult(False, "cover_gluing", f"global_section mismatch at point {pt!r}")

        for pid, pspec in patches.items():
            if not _eval_patch_local_valid(pid, pspec, glued, values, model):
                return ReplayResult(False, "cover_gluing", f"glued section failed localValid on patch {pid!r}")
        return ReplayResult(True, "cover_gluing", "CoverSite localValid, chartOf, and 环贯 global section verified")

    if outcome in ("环戾", "twisted", "holonomy_obstruction", "环阻", "obstructed"):
        verified_obstruction = False

        # (A) General-map / holonomy closed-loop monodromy verification (`mode == "general_map"` or cycle edges)
        if has_edges:
            if len(edges) < 2:
                return ReplayResult(False, "cover_gluing", "holonomy cycle requires at least 2 edges")
            if values is None:
                return ReplayResult(False, "cover_gluing", "cycle transport requires explicit fiber values list")
            for i, e in enumerate(edges):
                if not isinstance(e, dict) or "src" not in e or "dst" not in e:
                    return ReplayResult(False, "cover_gluing", f"malformed cycle edge[{i}]")
                src_id, dst_id = str(e["src"]), str(e["dst"])
                next_src = str(edges[(i + 1) % len(edges)]["src"])
                if src_id not in patches or dst_id not in patches or dst_id != next_src:
                    return ReplayResult(False, "cover_gluing", "edges do not form a closed CoverSite cycle")
                overlap = [
                    pt for pt in patches[src_id]["covers"]
                    if any(_strict_eq(pt, c) for c in patches[dst_id]["covers"])
                ]
                if not overlap:
                    return ReplayResult(False, "cover_gluing", f"cycle edge {src_id}->{dst_id} has empty patch overlap")

            # Compose general maps or relations around the cycle and verify fixed-point-free monodromy
            rel_cur: set[tuple[int, int]] = {(idx, idx) for idx in range(len(values))}

            def val_index(v: Any) -> int:
                for idx, item in enumerate(values):
                    if _strict_eq(v, item):
                        return idx
                raise ValueError(f"Transport image {v!r} outside CoverSite values")

            for i, e in enumerate(edges):
                step_rel: set[tuple[int, int]] = set()
                if isinstance(e.get("admissible"), list):
                    for pair in e["admissible"]:
                        if not isinstance(pair, list) or len(pair) != 2:
                            return ReplayResult(False, "cover_gluing", f"invalid admissible pair on edge[{i}]")
                        step_rel.add((val_index(pair[0]), val_index(pair[1])))
                else:
                    mp = e.get("map") if "map" in e else e.get("perm")
                    if isinstance(mp, list):
                        if len(mp) != len(values):
                            return ReplayResult(False, "cover_gluing", f"edge[{i}] map length != len(values)")
                        for s_idx, img in enumerate(mp):
                            if isinstance(img, int) and not isinstance(img, bool) and values == list(range(len(values))):
                                step_rel.add((s_idx, val_index(img)))
                            else:
                                step_rel.add((s_idx, val_index(img)))
                    elif isinstance(mp, dict):
                        for s_idx, sv in enumerate(values):
                            img = _lookup(mp, sv)
                            if img is None:
                                return ReplayResult(False, "cover_gluing", f"edge[{i}] general_map not total at {sv!r}")
                            step_rel.add((s_idx, val_index(img)))
                    else:
                        return ReplayResult(False, "cover_gluing", f"edge[{i}] missing map or admissible relation")
                if not step_rel:
                    return ReplayResult(False, "cover_gluing", f"edge[{i}] empty transport relation")
                rel_cur = {
                    (a, c)
                    for (a, b) in rel_cur
                    for (b2, c) in step_rel
                    if b == b2
                }

            if any((idx, idx) in rel_cur for idx in range(len(values))):
                return ReplayResult(False, "cover_gluing", "cycle monodromy admits a fixed point (no 环戾 twist)")
            verified_obstruction = True

        # (B) Exact finite CoverSite section-join refutation whenever per-patch constraints/tables exist
        has_explicit_patch_laws = any(
            "admissible_sections" in p or "constraints" in p for p in patches.values()
        )
        if has_explicit_patch_laws:
            per_patch_valid: dict[str, list[dict[Any, Any]]] = {}
            for pid, pspec in patches.items():
                sec_list = _enumerate_patch_valid_sections(pid, pspec, values, model)
                if not sec_list:
                    return ReplayResult(False, "cover_gluing", f"patch {pid!r} is locally unsatisfiable")
                per_patch_valid[pid] = sec_list

            if w.get("pairwise_compatible") is True:
                pids = list(patches.keys())
                for i in range(len(pids)):
                    for j in range(i + 1, len(pids)):
                        p1, p2 = pids[i], pids[j]
                        ov = [pt for pt in patches[p1]["covers"] if any(_strict_eq(pt, c) for c in patches[p2]["covers"])]
                        pair_ok = any(
                            all(_strict_eq(s1[pt], s2[pt]) for pt in ov)
                            for s1 in per_patch_valid[p1]
                            for s2 in per_patch_valid[p2]
                        )
                        if not pair_ok:
                            return ReplayResult(
                                False,
                                "cover_gluing",
                                f"claimed pairwise_compatible failed on ({p1!r}, {p2!r})",
                            )

            # Relational join across all patches: verify zero global glued sections exist
            ordered_pids = list(patches.keys())
            candidates: list[dict[Any, Any]] = [{}]
            for pid in ordered_pids:
                next_candidates: list[dict[Any, Any]] = []
                for partial in candidates:
                    for loc in per_patch_valid[pid]:
                        if all(pt not in partial or _strict_eq(partial[pt], loc[pt]) for pt in loc):
                            merged = dict(partial)
                            merged.update(loc)
                            next_candidates.append(merged)
                            if len(next_candidates) > 16384:
                                raise ValueError("CoverSite join exceeded 16384-state cap")
                candidates = next_candidates
                if not candidates:
                    break
            if candidates:
                return ReplayResult(
                    False,
                    "cover_gluing",
                    "CoverSite admits a valid global section; 环戾/obstruction claim refuted",
                )
            verified_obstruction = True

        if not verified_obstruction:
            return ReplayResult(False, "cover_gluing", "obstruction witness lacks cycle maps or patch constraints")
        return ReplayResult(True, "cover_gluing", "CoverSite localValid, chartOf, and 环戾 obstruction verified")

    return ReplayResult(False, "cover_gluing", f"unsupported cover_gluing outcome: {outcome!r}")


# ============================================================================
# 4. Wen 4.0 (`05`) `F5` Exact Rational Stochastic Witness (`stoch_simplex`)
# ============================================================================

def _parse_simplex_dist(
    raw: Any,
    expected_support: list[str] | None = None,
) -> tuple[list[str], dict[str, Fraction]]:
    """Parse and verify an exact rational probability distribution (`p_i >= 0`, `sum p_i == 1`)."""
    support: list[str] = []
    weights: dict[str, Fraction] = {}
    if isinstance(raw, dict):
        if "weights" in raw and isinstance(raw["weights"], (list, dict)):
            sup_raw = raw.get("support")
            if isinstance(raw["weights"], dict):
                return _parse_simplex_dist(raw["weights"], [str(s) for s in sup_raw] if isinstance(sup_raw, list) else expected_support)
            w_list = raw["weights"]
            if isinstance(sup_raw, list):
                if len(sup_raw) != len(w_list):
                    raise ValueError("distribution support/weights length mismatch")
                support = [str(s) for s in sup_raw]
            elif expected_support is not None and len(expected_support) == len(w_list):
                support = list(expected_support)
            else:
                support = [str(i) for i in range(len(w_list))]
            if len(set(support)) != len(support):
                raise ValueError("duplicate state in distribution support")
            for s, rw in zip(support, w_list):
                weights[s] = _parse_rat(rw)
        else:
            for k, rw in raw.items():
                sk = str(k)
                if sk in weights:
                    raise ValueError(f"duplicate distribution key: {sk!r}")
                support.append(sk)
                weights[sk] = _parse_rat(rw)
    elif isinstance(raw, list) and raw:
        if expected_support is not None:
            if len(expected_support) != len(raw):
                raise ValueError("distribution list length != expected support length")
            support = list(expected_support)
        else:
            support = [str(i) for i in range(len(raw))]
        for s, rw in zip(support, raw):
            weights[s] = _parse_rat(rw)
    else:
        raise ValueError("distribution must be a non-empty dict or list")

    if not support:
        raise ValueError("distribution support cannot be empty")
    if expected_support is not None:
        if set(support) != set(expected_support):
            raise ValueError(f"distribution support {support!r} != expected {expected_support!r}")
        support = list(expected_support)
    for s in support:
        if weights[s] < 0:
            raise ValueError(f"negative probability weight at {s!r}: {weights[s]}")
    total = sum(weights.values(), Fraction(0, 1))
    if total != Fraction(1, 1):
        raise ValueError(f"simplex normalization failed: sum={total} != 1")
    return support, weights


def _parse_stoch_kernel(
    raw: Any,
    src_support: list[str] | None = None,
    dst_support: list[str] | None = None,
) -> tuple[list[str], list[str], dict[str, dict[str, Fraction]]]:
    """Parse and verify an exact row-stochastic Markov kernel `K : X -> Δ_ℚ(Y)`."""
    if isinstance(raw, dict) and "matrix" in raw:
        mat = raw["matrix"]
        xs = [str(x) for x in raw["src_support"]] if isinstance(raw.get("src_support"), list) else src_support
        ys = [str(y) for y in raw["dst_support"]] if isinstance(raw.get("dst_support"), list) else dst_support
        if not isinstance(mat, list) or not mat:
            raise ValueError("kernel matrix must be a non-empty list")
        if xs is None:
            xs = [str(i) for i in range(len(mat))]
        if len(xs) != len(mat) or len(set(xs)) != len(xs):
            raise ValueError("kernel src_support/matrix row mismatch")
        rows: dict[str, dict[str, Fraction]] = {}
        inferred_ys = ys
        for x, row_raw in zip(xs, mat):
            row_sup, row_w = _parse_simplex_dist(row_raw, inferred_ys)
            if inferred_ys is None:
                inferred_ys = row_sup
            rows[x] = row_w
        if inferred_ys is None:
            raise ValueError("empty kernel target support")
        return xs, inferred_ys, rows

    if isinstance(raw, dict) and raw:
        xs_list = list(src_support) if src_support is not None else [str(k) for k in raw.keys()]
        if set(xs_list) != {str(k) for k in raw.keys()}:
            raise ValueError("kernel keys do not match src_support")
        rows = {}
        inferred_ys = list(dst_support) if dst_support is not None else None
        for x in xs_list:
            row_val = raw[x] if x in raw else _lookup(raw, x)
            row_sup, row_w = _parse_simplex_dist(row_val, inferred_ys)
            if inferred_ys is None:
                inferred_ys = row_sup
            rows[x] = row_w
        if inferred_ys is None:
            raise ValueError("empty kernel target support")
        return xs_list, inferred_ys, rows

    if isinstance(raw, list) and raw:
        return _parse_stoch_kernel({"matrix": raw, "src_support": src_support, "dst_support": dst_support})
    raise ValueError("kernel must be a non-empty dict or matrix")


def _push_kernel_rat(
    mu: dict[str, Fraction],
    xs: list[str],
    ys: list[str],
    kernel: dict[str, dict[str, Fraction]],
) -> dict[str, Fraction]:
    return {
        y: sum((mu[x] * kernel[x][y] for x in xs), Fraction(0, 1))
        for y in ys
    }


def _rat_tv_dist(d1: dict[Any, Fraction], d2: dict[Any, Fraction]) -> Fraction:
    keys = set(d1.keys()) | set(d2.keys())
    l1 = sum((abs(d1.get(k, Fraction(0, 1)) - d2.get(k, Fraction(0, 1))) for k in keys), Fraction(0, 1))
    return Fraction(1, 2) * l1


def _parse_joint_dist(
    raw: Any,
    x_sup_hint: list[str] | None = None,
    y_sup_hint: list[str] | None = None,
) -> tuple[list[str], list[str], dict[tuple[str, str], Fraction]]:
    """Parse and verify a joint probability distribution on `X × Y` (`sum == 1`, `w >= 0`)."""
    joint: dict[tuple[str, str], Fraction] = {}
    xs: list[str] = list(x_sup_hint) if x_sup_hint else []
    ys: list[str] = list(y_sup_hint) if y_sup_hint else []

    if isinstance(raw, dict) and "matrix" in raw:
        mat = raw["matrix"]
        if isinstance(raw.get("x_support"), list):
            xs = [str(x) for x in raw["x_support"]]
        if isinstance(raw.get("y_support"), list):
            ys = [str(y) for y in raw["y_support"]]
        if not isinstance(mat, list) or not mat or not all(isinstance(r, list) for r in mat):
            raise ValueError("joint matrix must be a non-empty 2D list")
        if not xs:
            xs = [str(i) for i in range(len(mat))]
        if not ys:
            ys = [str(j) for j in range(len(mat[0]))]
        if len(xs) != len(mat) or any(len(r) != len(ys) for r in mat):
            raise ValueError("joint matrix dimension mismatch")
        for i, x in enumerate(xs):
            for j, y in enumerate(ys):
                joint[(x, y)] = _parse_rat(mat[i][j])
    elif isinstance(raw, list) and raw and all(isinstance(r, list) for r in raw):
        return _parse_joint_dist({"matrix": raw}, xs or None, ys or None)
    elif isinstance(raw, list) and raw and all(isinstance(it, dict) for it in raw):
        for it in raw:
            x = str(it["fst"] if "fst" in it else it["x"])
            y = str(it["snd"] if "snd" in it else it["y"])
            if (x, y) in joint:
                raise ValueError(f"duplicate joint entry ({x!r}, {y!r})")
            if x not in xs:
                xs.append(x)
            if y not in ys:
                ys.append(y)
            joint[(x, y)] = _parse_rat(it["weight"] if "weight" in it else it["p"])
    elif isinstance(raw, dict) and raw:
        first_val = next(iter(raw.values()))
        if isinstance(first_val, dict):
            for xk, row in raw.items():
                if not isinstance(row, dict):
                    raise ValueError("inconsistent nested joint dict")
                sx = str(xk)
                if sx not in xs:
                    xs.append(sx)
                for yk, rv in row.items():
                    sy = str(yk)
                    if sy not in ys:
                        ys.append(sy)
                    joint[(sx, sy)] = _parse_rat(rv)
        else:
            for k, rv in raw.items():
                sk = str(k)
                sep = "," if "," in sk else ("|" if "|" in sk else None)
                if sep is None:
                    raise ValueError(f"joint key {sk!r} must use 'x,y' or nested dict/matrix format")
                sx, sy = (part.strip() for part in sk.split(sep, 1))
                if (sx, sy) in joint:
                    raise ValueError(f"duplicate joint key ({sx!r}, {sy!r})")
                if sx not in xs:
                    xs.append(sx)
                if sy not in ys:
                    ys.append(sy)
                joint[(sx, sy)] = _parse_rat(rv)
    else:
        raise ValueError("invalid joint distribution representation")

    if not xs or not ys or len(set(xs)) != len(xs) or len(set(ys)) != len(ys):
        raise ValueError("joint distribution requires non-empty distinct X and Y supports")
    for x in xs:
        for y in ys:
            w = joint.get((x, y), Fraction(0, 1))
            if w < 0:
                raise ValueError(f"negative joint weight at ({x!r}, {y!r}): {w}")
            joint[(x, y)] = w
    if any(k[0] not in xs or k[1] not in ys for k in joint):
        raise ValueError("joint entry outside declared supports")
    total = sum(joint.values(), Fraction(0, 1))
    if total != Fraction(1, 1):
        raise ValueError(f"joint simplex normalization failed: sum={total} != 1")
    return xs, ys, joint


def _verify_stoch_simplex(w: dict[str, Any]) -> ReplayResult:
    """Verify `F5` exact rational stochastic simplex, pushforward, `并` vs `合` TV, and `ratBayesRecover`."""
    checks_done = 0

    # 1. Explicit simplex distribution(s) normalization (`p_i >= 0`, `sum p_i == 1`)
    if "distribution" in w:
        _parse_simplex_dist(w["distribution"])
        checks_done += 1
    if "distributions" in w:
        dists = w["distributions"]
        if isinstance(dists, dict) and dists:
            for d in dists.values():
                _parse_simplex_dist(d)
                checks_done += 1
        elif isinstance(dists, list) and dists:
            for d in dists:
                _parse_simplex_dist(d)
                checks_done += 1
        else:
            return ReplayResult(False, "stoch_simplex", "distributions must be a non-empty list or dict")

    # 2. Convex mixture `混` (`convexMixDist`: `sum_k alpha_k * mu_k`)
    mix_spec = w.get("convex_mix") or w.get("mixture")
    if mix_spec is not None:
        if not isinstance(mix_spec, dict):
            return ReplayResult(False, "stoch_simplex", "convex_mix must be an object")
        alphas_raw = mix_spec.get("alphas") if "alphas" in mix_spec else mix_spec.get("weights")
        comps_raw = mix_spec.get("components")
        mixed_raw = mix_spec.get("mixed_dist") if "mixed_dist" in mix_spec else mix_spec.get("expected")
        if not isinstance(alphas_raw, list) or not isinstance(comps_raw, list) or len(alphas_raw) != len(comps_raw) or not comps_raw or mixed_raw is None:
            return ReplayResult(False, "stoch_simplex", "convex_mix requires matching alphas, components, and mixed_dist")
        _, alpha_map = _parse_simplex_dist(alphas_raw)
        alphas = [alpha_map[str(i)] for i in range(len(alphas_raw))]
        sup0, comp0 = _parse_simplex_dist(comps_raw[0])
        comps = [comp0] + [_parse_simplex_dist(c, sup0)[1] for c in comps_raw[1:]]
        _, expected_mix = _parse_simplex_dist(mixed_raw, sup0)
        for s in sup0:
            actual_w = sum((alphas[k] * comps[k][s] for k in range(len(comps))), Fraction(0, 1))
            if actual_w != expected_mix[s]:
                return ReplayResult(False, "stoch_simplex", f"convex_mix mismatch at {s!r}: {actual_w} != {expected_mix[s]}")
        checks_done += 1

    # 3. Chapman-Kolmogorov kernel pushforward (`ratPushKernel`) & kernel composition
    pf_spec = w.get("pushforward")
    if pf_spec is None and all(k in w for k in ("input_dist", "kernel", "pushed_dist")):
        pf_spec = {"input_dist": w["input_dist"], "kernel": w["kernel"], "pushed_dist": w["pushed_dist"]}
    if pf_spec is not None:
        if not isinstance(pf_spec, dict):
            return ReplayResult(False, "stoch_simplex", "pushforward must be an object")
        xs, mu = _parse_simplex_dist(pf_spec.get("input_dist") if "input_dist" in pf_spec else pf_spec.get("prior"))
        _, ys, kern = _parse_stoch_kernel(pf_spec["kernel"], src_support=xs)
        _, claimed_pushed = _parse_simplex_dist(
            pf_spec.get("pushed_dist") if "pushed_dist" in pf_spec else pf_spec.get("expected"),
            expected_support=ys,
        )
        actual_pushed = _push_kernel_rat(mu, xs, ys, kern)
        for y in ys:
            if actual_pushed[y] != claimed_pushed[y]:
                return ReplayResult(
                    False,
                    "stoch_simplex",
                    f"Chapman-Kolmogorov pushforward mismatch at {y!r}: {actual_pushed[y]} != {claimed_pushed[y]}",
                )
        if "kernel_2" in pf_spec and "composed_kernel" in pf_spec:
            _, zs, kern2 = _parse_stoch_kernel(pf_spec["kernel_2"], src_support=ys)
            _, _, claimed_comp = _parse_stoch_kernel(pf_spec["composed_kernel"], src_support=xs, dst_support=zs)
            for x in xs:
                for z in zs:
                    ck_val = sum((kern[x][y] * kern2[y][z] for y in ys), Fraction(0, 1))
                    if ck_val != claimed_comp[x][z]:
                        return ReplayResult(False, "stoch_simplex", f"2-step Chapman-Kolmogorov mismatch at ({x!r}, {z!r})")
        checks_done += 1

    # 4. Independent tensor product `并` cross-multiplication vs correlated `合` & exact `TV` distance
    if "joint_dist" in w or "coupling_check" in w:
        cc = w["coupling_check"] if isinstance(w.get("coupling_check"), dict) else w
        x_hint = [str(x) for x in cc["x_support"]] if isinstance(cc.get("x_support"), list) else None
        y_hint = [str(y) for y in cc["y_support"]] if isinstance(cc.get("y_support"), list) else None
        xs, ys, joint = _parse_joint_dist(cc["joint_dist"], x_hint, y_hint)

        marg_x = {x: sum((joint[(x, y)] for y in ys), Fraction(0, 1)) for x in xs}
        marg_y = {y: sum((joint[(x, y)] for x in xs), Fraction(0, 1)) for y in ys}

        ref_x, ref_y = marg_x, marg_y
        if "marginal_fst" in cc or "factor_fst" in cc:
            _, fx = _parse_simplex_dist(cc.get("marginal_fst") if "marginal_fst" in cc else cc["factor_fst"], xs)
            if "marginal_fst" in cc and fx != marg_x:
                return ReplayResult(False, "stoch_simplex", "marginal_fst does not match exact X marginal of joint_dist")
            ref_x = fx
        if "marginal_snd" in cc or "factor_snd" in cc:
            _, fy = _parse_simplex_dist(cc.get("marginal_snd") if "marginal_snd" in cc else cc["factor_snd"], ys)
            if "marginal_snd" in cc and fy != marg_y:
                return ReplayResult(False, "stoch_simplex", "marginal_snd does not match exact Y marginal of joint_dist")
            ref_y = fy

        prod_dist: dict[tuple[str, str], Fraction] = {(x, y): ref_x[x] * ref_y[y] for x in xs for y in ys}
        if "product_dist" in cc or "tensor_dist" in cc:
            _, _, claimed_prod = _parse_joint_dist(
                cc["product_dist"] if "product_dist" in cc else cc["tensor_dist"],
                xs,
                ys,
            )
            if claimed_prod != prod_dist:
                return ReplayResult(False, "stoch_simplex", "product_dist != exact tensor product mu_1 (x) mu_2")

        # Exact cross-multiplication & factorization check (`IsIndependentProduct`)
        cross_ok = all(
            joint[(x1, y1)] * joint[(x2, y2)] == joint[(x1, y2)] * joint[(x2, y1)]
            for x1 in xs for x2 in xs for y1 in ys for y2 in ys
        )
        factor_ok = all(joint[(x, y)] == ref_x[x] * ref_y[y] for x in xs for y in ys)
        is_indep = cross_ok and factor_ok

        exp_indep_key = "is_independent" if "is_independent" in cc else ("expected_independent" if "expected_independent" in cc else None)
        if exp_indep_key is not None:
            exp_indep = cc[exp_indep_key]
            if not isinstance(exp_indep, bool) or is_indep != exp_indep:
                return ReplayResult(
                    False,
                    "stoch_simplex",
                    f"independence mismatch: actual is_independent={is_indep}, expected={exp_indep!r}",
                )

        tv_val = _rat_tv_dist(joint, prod_dist)
        tv_key = "tv_distance" if "tv_distance" in cc else ("expected_tv" if "expected_tv" in cc else None)
        if tv_key is not None:
            claimed_tv = _parse_rat(cc[tv_key])
            if tv_val != claimed_tv:
                return ReplayResult(
                    False,
                    "stoch_simplex",
                    f"exact TV distance mismatch: computed {tv_val} != claimed {claimed_tv}",
                )
        if "tv_upper_bound" in cc and tv_val > _parse_rat(cc["tv_upper_bound"]):
            return ReplayResult(False, "stoch_simplex", f"TV distance {tv_val} exceeds bound")
        checks_done += 1

    # Standalone pairwise TV check (`dist_a` vs `dist_b`)
    if "dist_a" in w and "dist_b" in w and ("tv_distance" in w or "expected_tv" in w):
        sup_a, da = _parse_simplex_dist(w["dist_a"])
        _, db = _parse_simplex_dist(w["dist_b"], sup_a)
        tv_ab = _rat_tv_dist(da, db)
        claimed_tv = _parse_rat(w["tv_distance"] if "tv_distance" in w else w["expected_tv"])
        if tv_ab != claimed_tv:
            return ReplayResult(False, "stoch_simplex", f"TV(dist_a, dist_b)={tv_ab} != {claimed_tv}")
        checks_done += 1

    # 5. Rational Bayesian recovery (`ratBayesRecover`) & detailed balance verification
    br_spec = w.get("bayes_recover")
    if br_spec is None and all(k in w for k in ("prior", "kernel", "recovery_kernel")):
        br_spec = {
            "prior": w["prior"],
            "kernel": w["kernel"],
            "recovery_kernel": w["recovery_kernel"],
            **({k: w[k] for k in ("predicted_obs", "alt_prior") if k in w}),
        }
    if br_spec is not None:
        if not isinstance(br_spec, dict):
            return ReplayResult(False, "stoch_simplex", "bayes_recover must be an object")
        xs, prior = _parse_simplex_dist(br_spec["prior"])
        _, ys, fwd_k = _parse_stoch_kernel(br_spec["kernel"], src_support=xs)
        _, _, rec_k = _parse_stoch_kernel(br_spec["recovery_kernel"], src_support=ys, dst_support=xs)
        pred_obs = _push_kernel_rat(prior, xs, ys, fwd_k)

        if "predicted_obs" in br_spec:
            _, claimed_obs = _parse_simplex_dist(br_spec["predicted_obs"], expected_support=ys)
            if pred_obs != claimed_obs:
                return ReplayResult(False, "stoch_simplex", "predicted_obs != pushKernel(K, prior)")

        # Check exact `ratBayesRecover` definition (incl. zero-mass prior fallback) & detailed balance
        for y in ys:
            py = pred_obs[y]
            for x in xs:
                # Detailed balance: (K_* pi)(y) * R(y, x) == pi(x) * K(x, y)
                if py * rec_k[y][x] != prior[x] * fwd_k[x][y]:
                    return ReplayResult(
                        False,
                        "stoch_simplex",
                        f"detailed balance violated at (x={x!r}, y={y!r})",
                    )
                expected_ryx = prior[x] if py == 0 else (prior[x] * fwd_k[x][y]) / py
                if rec_k[y][x] != expected_ryx:
                    return ReplayResult(
                        False,
                        "stoch_simplex",
                        f"ratBayesRecover posterior mismatch at (y={y!r}, x={x!r})",
                    )

        # Prior fixed-point reconstruction: R_*(K_* pi) == pi
        recon_prior = _push_kernel_rat(pred_obs, ys, xs, rec_k)
        if recon_prior != prior:
            return ReplayResult(False, "stoch_simplex", "ratBayesRecover failed prior reconstruction R_*(K_* pi) == pi")

        # Optional DPI contraction check on an alternate prior `alt_prior`
        if "alt_prior" in br_spec:
            _, alt_mu = _parse_simplex_dist(br_spec["alt_prior"], expected_support=xs)
            pushed_alt = _push_kernel_rat(alt_mu, xs, ys, fwd_k)
            rec_alt = _push_kernel_rat(pushed_alt, ys, xs, rec_k)
            if _rat_tv_dist(rec_alt, prior) > _rat_tv_dist(pushed_alt, pred_obs):
                return ReplayResult(False, "stoch_simplex", "TV data-processing contraction violated")
        checks_done += 1

    if checks_done == 0:
        return ReplayResult(False, "stoch_simplex", "empty stoch_simplex witness")
    return ReplayResult(True, "stoch_simplex", f"exact F5 rational stochastic witness verified ({checks_done} check(s))")


# ============================================================================
# 5. Wen 4.0 (`05`) Open Precondition Fiber `PrecondFiber` (`precond_compat`)
# ============================================================================

_PRECOND_SEVERITY: dict[str, int] = {"定": 0, "缺": 1, "逾": 2, "悖": 3}
_CMP_OPS = {
    "le": operator.le,
    "<=": operator.le,
    "不逾": operator.le,
    "lt": operator.lt,
    "<": operator.lt,
    "ge": operator.ge,
    ">=": operator.ge,
    "gt": operator.gt,
    ">": operator.gt,
    "逾": operator.gt,
    "eq": operator.eq,
    "==": operator.eq,
    "同": operator.eq,
}


@dataclass(frozen=True, slots=True)
class _PrecondEval:
    verdict: str
    diagnostic: str
    deficit: Fraction | None
    yuan_alert: bool


def _is_domain_subtype(actual_dom: str, target_dom: str, subtypes: dict[str, list[str]]) -> bool:
    if actual_dom == target_dom:
        return True
    visited: set[str] = set()
    stack = [actual_dom]
    while stack:
        cur = stack.pop()
        if cur == target_dom:
            return True
        if cur in visited:
            continue
        visited.add(cur)
        for parent in subtypes.get(cur, ()):
            stack.append(str(parent))
    return False


def _resolve_scale_term(term: Any, eff_args: dict[str, dict[str, Any]], scale_env: dict[str, Any]) -> Fraction:
    if isinstance(term, (int, Fraction)) and not isinstance(term, bool):
        return _parse_rat(term)
    if isinstance(term, list):
        return _parse_rat(term)
    if isinstance(term, str):
        s = term.strip()
        if s in scale_env:
            return _parse_rat(scale_env[s])
        if "." in s and not any(ch.isdigit() for ch in s.split(".", 1)[0]):
            slot, attr = s.split(".", 1)
            return _parse_rat(eff_args[slot]["attrs"][attr])
        if "之" in s:
            slot, attr = s.split("之", 1)
            if slot in eff_args and attr in eff_args[slot].get("attrs", {}):
                return _parse_rat(eff_args[slot]["attrs"][attr])
        return _parse_rat(s)
    if isinstance(term, dict):
        if "num" in term and "den" in term:
            return _parse_rat(term)
        if "arg" in term and ("attr" in term or "field" in term):
            slot = str(term["arg"])
            attr = str(term.get("attr") if "attr" in term else term["field"])
            return _parse_rat(eff_args[slot]["attrs"][attr])
        if "const" in term or "value" in term:
            return _parse_rat(term["const"] if "const" in term else term["value"])
        op = term.get("op")
        if op in ("add", "sub", "mul"):
            lv = _resolve_scale_term(term["left"], eff_args, scale_env)
            rv = _resolve_scale_term(term["right"], eff_args, scale_env)
            return _BIN_OPS[op](lv, rv)
    raise ValueError(f"Invalid ScaleTerm: {term!r}")


def _SignedScaleDeficit(lhs_val: Fraction, cmp_name: str, rhs_val: Fraction, scale_kind: str) -> tuple[bool, Fraction]:
    """Compute `(holds, signed_margin)` where violation implies `signed_margin < 0`."""
    if cmp_name not in _CMP_OPS:
        raise ValueError(f"Unsupported ScaleInEq comparator: {cmp_name!r}")
    holds = bool(_CMP_OPS[cmp_name](lhs_val, rhs_val))
    if holds:
        margin = (rhs_val - lhs_val) if cmp_name in ("le", "<=", "不逾", "lt", "<") else (lhs_val - rhs_val)
        return (True, margin)
    unit = Fraction(1, 1) if scale_kind == "Nat" and lhs_val.denominator == 1 and rhs_val.denominator == 1 else Fraction(0, 1)
    if cmp_name in ("le", "<=", "不逾"):
        return (False, rhs_val - lhs_val)
    if cmp_name in ("lt", "<"):
        raw = rhs_val - lhs_val - unit
        return (False, raw if raw < 0 else Fraction(-1, 1))
    if cmp_name in ("ge", ">="):
        return (False, lhs_val - rhs_val)
    if cmp_name in ("gt", ">", "逾"):
        raw = lhs_val - rhs_val - unit
        return (False, raw if raw < 0 else Fraction(-1, 1))
    return (False, -abs(lhs_val - rhs_val))


def _combine_precond_all(evals: list[_PrecondEval]) -> _PrecondEval:
    verdict = "定"
    diagnostic = ""
    deficit: Fraction | None = None
    yuan_alert = False
    for ev in evals:
        yuan_alert = yuan_alert or ev.yuan_alert
        if _PRECOND_SEVERITY[ev.verdict] > _PRECOND_SEVERITY[verdict]:
            verdict = ev.verdict
            diagnostic = ev.diagnostic
            deficit = ev.deficit if ev.verdict == "逾" else None
        elif ev.verdict == "逾" and verdict == "逾" and ev.deficit is not None:
            if deficit is None or ev.deficit < deficit:
                deficit = ev.deficit
    if verdict != "逾":
        deficit = None
    return _PrecondEval(verdict, diagnostic, deficit, yuan_alert)


def _combine_precond_any(evals: list[_PrecondEval]) -> _PrecondEval:
    if not evals:
        raise ValueError("PrecondNode::Any requires non-empty children")
    best = min(evals, key=lambda e: (_PRECOND_SEVERITY[e.verdict], e.yuan_alert))
    return best


def _collect_leaf_signatures(node_or_id: Any, node_table: dict[str, Any], visiting: set[str]) -> set[str]:
    if isinstance(node_or_id, (str, int)) and not isinstance(node_or_id, bool):
        nid = str(node_or_id)
        if nid in visiting:
            raise ValueError(f"Cyclic PrecondNode DAG at {nid!r}")
        if nid not in node_table:
            raise ValueError(f"Missing PrecondNode id {nid!r}")
        return _collect_leaf_signatures(node_table[nid], node_table, visiting | {nid})
    if not isinstance(node_or_id, dict):
        raise ValueError("PrecondNode must be an object or node id")
    nk = str(node_or_id.get("kind") or node_or_id.get("op") or "")
    if nk == "Top":
        return set()
    if nk in ("All", "And"):
        children = node_or_id.get("children") or node_or_id.get("nodes") or node_or_id.get("args") or []
        out: set[str] = set()
        for ch in children:
            out |= _collect_leaf_signatures(ch, node_table, visiting)
        return out
    if nk == "Refines":
        return (
            _collect_leaf_signatures(node_or_id["coarse"], node_table, visiting)
            | _collect_leaf_signatures(node_or_id["added"], node_table, visiting)
        )
    return {json.dumps(node_or_id, sort_keys=True, ensure_ascii=False)}


def _eval_yuan_only(
    node_or_id: Any,
    node_table: dict[str, Any],
    eff_args: dict[str, dict[str, Any]],
    ctx: dict[str, Any],
    visiting: set[str],
) -> bool:
    """Evaluate orthogonal `YuanPermitted` [S3] alerts without projecting ill-typed domain attributes."""
    if isinstance(node_or_id, (str, int)) and not isinstance(node_or_id, bool):
        nid = str(node_or_id)
        if nid in visiting:
            raise ValueError(f"Cyclic PrecondNode DAG at {nid!r}")
        if nid not in node_table:
            raise ValueError(f"Unknown PrecondNode id {nid!r}")
        return _eval_yuan_only(node_table[nid], node_table, eff_args, ctx, visiting | {nid})
    if not isinstance(node_or_id, dict):
        raise ValueError(f"Invalid PrecondNode: {node_or_id!r}")
    nk = str(node_or_id.get("kind") or node_or_id.get("op") or "")
    if nk == "YuanPermitted":
        return _eval_precond_dag(node_or_id, node_table, eff_args, ctx, visiting).yuan_alert
    if nk in ("All", "And"):
        children = node_or_id.get("children") or node_or_id.get("nodes") or node_or_id.get("args") or []
        return any(_eval_yuan_only(ch, node_table, eff_args, ctx, visiting) for ch in children)
    if nk in ("Any", "Or"):
        children = node_or_id.get("children") or node_or_id.get("nodes") or node_or_id.get("args") or []
        return all(_eval_yuan_only(ch, node_table, eff_args, ctx, visiting) for ch in children) if children else False
    if nk == "Refines":
        return (
            _eval_yuan_only(node_or_id["coarse"], node_table, eff_args, ctx, visiting)
            or _eval_yuan_only(node_or_id["added"], node_table, eff_args, ctx, visiting)
        )
    return False


def _is_domain_sub_node(node_or_id: Any, node_table: dict[str, Any]) -> bool:
    cur = node_table.get(str(node_or_id)) if isinstance(node_or_id, (str, int)) and not isinstance(node_or_id, bool) else node_or_id
    return isinstance(cur, dict) and (cur.get("kind") or cur.get("op")) == "DomainSub"


def _eval_precond_dag(
    node_or_id: Any,
    node_table: dict[str, Any],
    eff_args: dict[str, dict[str, Any]],
    ctx: dict[str, Any],
    visiting: set[str],
) -> _PrecondEval:
    if isinstance(node_or_id, (str, int)) and not isinstance(node_or_id, bool):
        nid = str(node_or_id)
        if nid in visiting:
            raise ValueError(f"Cyclic PrecondNode DAG at {nid!r}")
        if nid not in node_table:
            raise ValueError(f"Unknown PrecondNode id {nid!r}")
        return _eval_precond_dag(node_table[nid], node_table, eff_args, ctx, visiting | {nid})
    if not isinstance(node_or_id, dict):
        raise ValueError(f"Invalid PrecondNode: {node_or_id!r}")

    nk = str(node_or_id.get("kind") or node_or_id.get("op") or "")
    subtypes: dict[str, list[str]] = ctx.get("domain_subtypes") or {}
    scale_env: dict[str, Any] = ctx.get("scale_env") or {}
    scale_kind: str = str(ctx.get("scale_kind", "Nat"))

    if nk == "Top":
        return _PrecondEval("定", "", None, False)

    if nk == "DomainSub":
        slot = str(node_or_id["arg"])
        target_dom = str(node_or_id.get("target_dom") if "target_dom" in node_or_id else node_or_id["domain"])
        if slot not in eff_args:
            raise ValueError(f"DomainSub references missing argument slot {slot!r}")
        actual_dom = str(eff_args[slot]["domain"])
        if _is_domain_subtype(actual_dom, target_dom, subtypes):
            return _PrecondEval("定", "", None, False)
        return _PrecondEval("悖", "ORTHOGONAL_DOMAIN_EMPTY", None, False)

    if nk == "HorizonClosed":
        slot = str(node_or_id["arg"])
        if slot not in eff_args:
            raise ValueError(f"HorizonClosed references missing argument slot {slot!r}")
        obj = eff_args[slot]
        attrs = obj.get("attrs", {})
        closures = obj.get("closures", {})
        pred = node_or_id.get("pred")
        if "lhs" in node_or_id and "rhs" in node_or_id:
            lv = _resolve_scale_term(node_or_id["lhs"], eff_args, scale_env)
            rv = _resolve_scale_term(node_or_id["rhs"], eff_args, scale_env)
            holds, _ = _SignedScaleDeficit(lv, str(node_or_id.get("cmp", "gt")), rv, scale_kind)
        elif isinstance(pred, str) and pred in closures:
            holds = closures[pred] is True
        elif isinstance(pred, str) and pred in attrs:
            val = attrs[pred]
            holds = (val is True) if isinstance(val, bool) else (_parse_rat(val) > 0)
        elif "min_positive_attr" in node_or_id:
            attr_name = str(node_or_id["min_positive_attr"])
            holds = _parse_rat(attrs[attr_name]) > 0
        else:
            holds = False
        if holds:
            return _PrecondEval("定", "", None, False)
        return _PrecondEval("缺", "MISSING_CLOSURE_MEDIATOR", None, False)

    if nk in ("ScaleInEq", "ScaleLeq"):
        lv = _resolve_scale_term(node_or_id["lhs"], eff_args, scale_env)
        rv = _resolve_scale_term(node_or_id["rhs"], eff_args, scale_env)
        cmp_name = "le" if nk == "ScaleLeq" and "cmp" not in node_or_id else str(node_or_id.get("cmp", "le"))
        holds, margin = _SignedScaleDeficit(lv, cmp_name, rv, scale_kind)
        if holds:
            return _PrecondEval("定", "", None, False)
        if node_or_id.get("role") == "closure_mediator":
            return _PrecondEval("缺", "MISSING_CLOSURE_MEDIATOR", None, False)
        return _PrecondEval("逾", "SCALE_BOUND_EXCEEDED", margin, False)

    if nk == "SurgicalIso":
        zi = str(node_or_id["zi"])
        chan = str(node_or_id["chan"])
        iso_set = ctx.get("isolated_channels") or []
        holds = (
            [zi, chan] in iso_set
            or (zi, chan) in iso_set
            or f"{zi}:{chan}" in iso_set
            or (zi in eff_args and chan in (eff_args[zi].get("isolated_channels") or []))
        )
        return _PrecondEval("定", "", None, False) if holds else _PrecondEval("悖", "WRITE_ISOLATION_VIOLATED", None, False)

    if nk == "CoverGlued":
        if isinstance(node_or_id.get("cover_witness"), dict):
            sub_res = _verify_cover_gluing(node_or_id["cover_witness"])
            out_v = str(node_or_id["cover_witness"].get("outcome") or node_or_id["cover_witness"].get("verdict") or "")
            if sub_res.ok and out_v in ("环贯", "glued", "global_glue"):
                return _PrecondEval("定", "", None, False)
            return _PrecondEval("悖", "COVER_HOLONOMY_TWISTED", None, False)
        atlas_id = str(node_or_id["atlas"])
        status = (ctx.get("atlases") or {}).get(atlas_id)
        if status in ("环贯", "glued", True):
            return _PrecondEval("定", "", None, False)
        if status in ("缺", "incomplete"):
            return _PrecondEval("缺", "MISSING_ATLAS_PATCH", None, False)
        return _PrecondEval("悖", "COVER_HOLONOMY_TWISTED", None, False)

    if nk == "YuanPermitted":
        # `独 ⊭ 义`: normative wall [S3] is strictly orthogonal to physical verdict!
        norm_pred = str(node_or_id["norm_pred"])
        norms = ctx.get("yuan_permissions") or {}
        if norm_pred in norms:
            permitted = norms[norm_pred] is True
        else:
            target_slot = str(node_or_id.get("arg", ""))
            permitted = bool(
                target_slot in eff_args
                and (eff_args[target_slot].get("yuan_permissions") or {}).get(norm_pred) is True
            )
        return _PrecondEval("定", "", None, not permitted)

    if nk in ("All", "And"):
        children = node_or_id.get("children") or node_or_id.get("nodes") or node_or_id.get("args")
        if not isinstance(children, list):
            raise ValueError("PrecondNode::All requires children list")
        ordered = [c for c in children if _is_domain_sub_node(c, node_table)] + [
            c for c in children if not _is_domain_sub_node(c, node_table)
        ]
        evals: list[_PrecondEval] = []
        saw_domain_ortho = False
        for ch in ordered:
            if saw_domain_ortho:
                y_alert = _eval_yuan_only(ch, node_table, eff_args, ctx, visiting)
                evals.append(_PrecondEval("定", "", None, y_alert))
            else:
                ev_ch = _eval_precond_dag(ch, node_table, eff_args, ctx, visiting)
                evals.append(ev_ch)
                if ev_ch.verdict == "悖" and ev_ch.diagnostic == "ORTHOGONAL_DOMAIN_EMPTY":
                    saw_domain_ortho = True
        return _combine_precond_all(evals)

    if nk in ("Any", "Or"):
        children = node_or_id.get("children") or node_or_id.get("nodes") or node_or_id.get("args")
        if not isinstance(children, list) or not children:
            raise ValueError("PrecondNode::Any requires non-empty children list")
        return _combine_precond_any(
            [_eval_precond_dag(ch, node_table, eff_args, ctx, visiting) for ch in children]
        )

    if nk == "Refines":
        ev_coarse = _eval_precond_dag(node_or_id["coarse"], node_table, eff_args, ctx, visiting)
        if ev_coarse.verdict == "悖" and ev_coarse.diagnostic == "ORTHOGONAL_DOMAIN_EMPTY":
            added_yuan = _eval_yuan_only(node_or_id["added"], node_table, eff_args, ctx, visiting)
            return _PrecondEval("悖", ev_coarse.diagnostic, None, ev_coarse.yuan_alert or added_yuan)
        ev_added = _eval_precond_dag(node_or_id["added"], node_table, eff_args, ctx, visiting)
        return _combine_precond_all([ev_coarse, ev_added])

    raise ValueError(f"Unsupported PrecondNode kind: {nk!r}")


def _verify_single_precond_case(
    case: dict[str, Any],
    shared_nodes: dict[str, Any],
    shared_ctx: dict[str, Any],
) -> tuple[bool, str]:
    node_table = {**shared_nodes, **dict(case.get("nodes") or {})}
    root = case.get("fiber") if "fiber" in case else (case.get("precond") if "precond" in case else case.get("root"))
    if root is None:
        return (False, "missing PrecondFiber root/tree")

    # Optional anti-monotonic refinement chain structural check (`Dom(fine) <= Dom(coarse)`)
    if isinstance(case.get("refinement_chain"), list):
        chain = case["refinement_chain"]
        if len(chain) < 2:
            return (False, "refinement_chain requires at least 2 fibers")
        prev_sigs = _collect_leaf_signatures(chain[0], node_table, set())
        for step_fiber in chain[1:]:
            cur_sigs = _collect_leaf_signatures(step_fiber, node_table, set())
            if not prev_sigs.issubset(cur_sigs):
                return (False, "E-PRECOND-REFINE-WEAKEN: finer fiber dropped a coarse constraint")
            prev_sigs = cur_sigs

    raw_args = case.get("args")
    if not isinstance(raw_args, dict) or not raw_args:
        return (False, "precond_compat requires non-empty args dict")

    eff_args: dict[str, dict[str, Any]] = {}
    for slot, obj in raw_args.items():
        if not isinstance(obj, dict) or "domain" not in obj:
            return (False, f"argument {slot!r} must specify carrier 'domain'")
        eff_args[str(slot)] = {
            "domain": str(obj["domain"]),
            "attrs": dict(obj.get("attrs") or {}),
            "closures": dict(obj.get("closures") or {}),
            "isolated_channels": list(obj.get("isolated_channels") or []),
            "yuan_permissions": dict(obj.get("yuan_permissions") or {}),
        }

    # Explicit `映` bridge or `补介` mediator morphism validation
    bridge = case.get("bridge")
    cross_domain_bridged = False
    if bridge is not None:
        if not isinstance(bridge, dict):
            return (False, "bridge must be an object")
        b_slot = str(bridge.get("arg", ""))
        src_dom = str(bridge.get("src_domain", ""))
        dst_dom = str(bridge.get("dst_domain", ""))
        if b_slot not in eff_args or not src_dom or not dst_dom:
            return (False, "bridge missing valid arg, src_domain, or dst_domain")
        if eff_args[b_slot]["domain"] != src_dom:
            return (
                False,
                f"bridge src_domain {src_dom!r} != actual arg domain {eff_args[b_slot]['domain']!r}",
            )
        if src_dom != dst_dom:
            cross_domain_bridged = True
            if bridge.get("explicit_morphism", True) is not True:
                return (False, "cross-domain bridge must be an explicit 映 morphism")
            # Cross-domain projection merges fibers (`▼`) unless proven bijective isomorphism
            if not bridge.get("bijective", False):
                pol = bridge.get("info_polarity", case.get("delta_info_polarity", "▼"))
                if pol not in ("▼", "coarsen_forget"):
                    return (False, "non-bijective cross-domain 映 bridge must record fiber projection ▼")
        eff_args[b_slot] = {
            **eff_args[b_slot],
            "domain": dst_dom,
            "attrs": {**eff_args[b_slot]["attrs"], **dict(bridge.get("mapped_attrs") or {})},
            "closures": {**eff_args[b_slot]["closures"], **dict(bridge.get("mapped_closures") or {})},
        }

    ctx = {**shared_ctx, **{k: case[k] for k in ("domain_subtypes", "scale_env", "scale_kind", "isolated_channels", "atlases", "yuan_permissions") if k in case}}
    ev = _eval_precond_dag(root, node_table, eff_args, ctx, set())

    expected_verdict = str(case.get("expected_verdict") or case.get("verdict") or case.get("outcome") or "")
    if expected_verdict not in _PRECOND_SEVERITY:
        return (False, f"missing or invalid expected_verdict: {expected_verdict!r}")
    if ev.verdict != expected_verdict:
        return (False, f"precond verdict mismatch: computed {ev.verdict!r} != claimed {expected_verdict!r}")

    if "diagnostic_code" in case and case["diagnostic_code"]:
        if str(case["diagnostic_code"]) != ev.diagnostic:
            return (False, f"diagnostic_code mismatch: computed {ev.diagnostic!r} != claimed {case['diagnostic_code']!r}")

    # Scale excess `逾` requires exact negative `Fraction` deficit check
    if ev.verdict == "逾":
        if "deficit" not in case and "scale_deficit" not in case:
            return (False, "verdict '逾' requires explicit exact rational 'deficit'")
        claimed_def = _parse_rat(case["deficit"] if "deficit" in case else case["scale_deficit"])
        if ev.deficit is None or claimed_def >= 0 or claimed_def != ev.deficit:
            return (False, f"exact scale deficit mismatch: computed {ev.deficit} != claimed {claimed_def}")
    elif "deficit" in case and case["deficit"] is not None:
        return (False, f"non-逾 verdict {ev.verdict!r} must not carry a scale violation deficit")

    # Orthogonal normative wall `愿 [S3]` check (`独 ⊭ 义`)
    claimed_yuan = bool(case.get("yuan_alert", case.get("s3_alert", False)))
    if claimed_yuan != ev.yuan_alert:
        return (False, f"orthogonal 愿 [S3] alert mismatch: computed {ev.yuan_alert} != claimed {claimed_yuan}")

    if cross_domain_bridged and case.get("bridge_verified") is False:
        return (False, "inconsistent bridge_verified=False on bridged evaluation")

    # Optional constructive mediator restoration check for `缺` (`missingMediatorRestoresComp`)
    if ev.verdict == "缺" and isinstance(case.get("mediator_restoration"), dict):
        med = case["mediator_restoration"]
        restored_case = {
            **case,
            "bridge": med,
            "expected_verdict": "定",
            "diagnostic_code": "",
        }
        restored_case.pop("mediator_restoration", None)
        ok_med, reason_med = _verify_single_precond_case(restored_case, shared_nodes, shared_ctx)
        if not ok_med:
            return (False, f"claimed mediator_restoration did not lift 缺 to 定: {reason_med}")

    return (True, "ok")


def _verify_precond_compat(w: dict[str, Any]) -> ReplayResult:
    """Verify open refinable `PrecondFiber` four-verdict compatibility (`定/缺/逾/悖` + `愿` + `映`)."""
    shared_nodes = dict(w.get("nodes") or {})
    shared_ctx = {
        k: w[k]
        for k in ("domain_subtypes", "scale_env", "scale_kind", "isolated_channels", "atlases", "yuan_permissions")
        if k in w
    }
    cases = w.get("cases")
    if isinstance(cases, list):
        if not cases:
            return ReplayResult(False, "precond_compat", "cases list cannot be empty")
        for idx, c in enumerate(cases):
            if not isinstance(c, dict):
                return ReplayResult(False, "precond_compat", f"case[{idx}] must be an object")
            ok, reason = _verify_single_precond_case(c, shared_nodes, shared_ctx)
            if not ok:
                return ReplayResult(False, "precond_compat", f"case[{idx}] rejected: {reason}")
        return ReplayResult(True, "precond_compat", f"PrecondFiber compatibility verified across {len(cases)} case(s)")

    ok, reason = _verify_single_precond_case(w, shared_nodes, shared_ctx)
    if not ok:
        return ReplayResult(False, "precond_compat", reason)
    return ReplayResult(True, "precond_compat", "PrecondFiber compatibility & orthogonal S3 check verified")


_VALID_COMBINATOR_FOCUS_ACTIONS: frozenset[str] = frozenset({
    "push", "pop", "resolve_unique", "resolve_missing", "resolve_ambiguous",
})


def _validate_str_list(raw: Any, label: str) -> list[str]:
    if not isinstance(raw, list):
        raise ValueError(f"{label} must be a list of strings")
    out: list[str] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"{label}[{idx}] must be a non-empty string")
        out.append(item)
    return out


def _validate_yu_ledger_obj(raw: Any, label: str) -> dict[str, Any]:
    """Validate and normalize a `YuDualLedger` JSON object with exact `Fraction` slack."""
    if not isinstance(raw, dict):
        raise ValueError(f"{label} must be a JSON object")
    yu_name = raw.get("yu_name")
    src_dom = raw.get("source_domain")
    dst_dom = raw.get("target_domain")
    if not isinstance(yu_name, str) or not yu_name.strip():
        raise ValueError(f"{label}.yu_name must be a non-empty string")
    if not isinstance(src_dom, str) or not src_dom.strip():
        raise ValueError(f"{label}.source_domain must be a non-empty string")
    if not isinstance(dst_dom, str) or not dst_dom.strip():
        raise ValueError(f"{label}.target_domain must be a non-empty string")
    preserved_qi = _validate_str_list(raw.get("preserved_qi"), f"{label}.preserved_qi")
    discarded_lieyun = _validate_str_list(raw.get("discarded_lieyun"), f"{label}.discarded_lieyun")
    overlap = set(preserved_qi) & set(discarded_lieyun)
    if overlap:
        raise ValueError(f"{label}: preserved_qi and discarded_lieyun must be disjoint (overlap={sorted(overlap)!r})")
    raw_slack = raw.get("lax_slack")
    lax_slack: Fraction | None
    if raw_slack is None:
        lax_slack = None
    else:
        lax_slack = _parse_rat(raw_slack)
        if lax_slack < 0:
            raise ValueError(f"{label}.lax_slack must be non-negative, got {lax_slack}")
    raw_dim_map = raw.get("dim_map")
    dim_map: list[tuple[str, str]] = []
    if raw_dim_map is not None:
        if not isinstance(raw_dim_map, list):
            raise ValueError(f"{label}.dim_map must be a list of [src, dst] pairs")
        for idx, pair in enumerate(raw_dim_map):
            if (
                not isinstance(pair, (list, tuple))
                or len(pair) != 2
                or not isinstance(pair[0], str)
                or not pair[0].strip()
                or not isinstance(pair[1], str)
                or not pair[1].strip()
            ):
                raise ValueError(f"{label}.dim_map[{idx}] must be a [str, str] pair")
            dim_map.append((pair[0], pair[1]))
    return {
        "yu_name": yu_name,
        "source_domain": src_dom,
        "target_domain": dst_dom,
        "preserved_qi": preserved_qi,
        "discarded_lieyun": discarded_lieyun,
        "lax_slack": lax_slack,
        "dim_map": dim_map,
    }


def _validate_yu_boundary_violation_obj(raw: Any, label: str) -> dict[str, Any]:
    """Validate a `YuBoundaryViolation` (`喻逾其界` / `E-YU-BEYOND-BOUND`) object."""
    if not isinstance(raw, dict):
        raise ValueError(f"{label} must be a JSON object")
    if raw.get("error_code") != "E-YU-BEYOND-BOUND":
        raise ValueError(f"{label}.error_code must be 'E-YU-BEYOND-BOUND', got {raw.get('error_code')!r}")
    if raw.get("label") != "喻逾其界":
        raise ValueError(f"{label}.label must be '喻逾其界', got {raw.get('label')!r}")
    for key in ("yu_name", "target_entity", "offending_dim"):
        val = raw.get(key)
        if not isinstance(val, str) or not val.strip():
            raise ValueError(f"{label}.{key} must be a non-empty string")
    discarded = _validate_str_list(raw.get("discarded_lieyun"), f"{label}.discarded_lieyun")
    preserved = _validate_str_list(raw.get("preserved_qi"), f"{label}.preserved_qi")
    if set(discarded) & set(preserved):
        raise ValueError(f"{label}: discarded_lieyun and preserved_qi must be disjoint")
    offending = raw["offending_dim"]
    if offending not in discarded:
        raise ValueError(f"{label}: offending_dim {offending!r} not in discarded_lieyun")
    if offending in preserved:
        raise ValueError(f"{label}: offending_dim {offending!r} cannot be in preserved_qi")
    return {
        "error_code": "E-YU-BEYOND-BOUND",
        "label": "喻逾其界",
        "yu_name": raw["yu_name"],
        "target_entity": raw["target_entity"],
        "offending_dim": offending,
        "discarded_lieyun": discarded,
        "preserved_qi": preserved,
    }


def _validate_combinator_focus_events_list(
    raw: Any,
    verdict: str,
    error_code: str | None,
    label: str,
) -> list[dict[str, Any]]:
    """Validate `DeltaChangeAccount.combinator_focus_events` entries."""
    if not isinstance(raw, list):
        raise ValueError(f"{label} must be a list of focus event objects")
    out: list[dict[str, Any]] = []
    for idx, ev in enumerate(raw):
        ev_label = f"{label}[{idx}]"
        if not isinstance(ev, dict):
            raise ValueError(f"{ev_label} must be a JSON object")
        action = ev.get("action")
        if not isinstance(action, str) or action not in _VALID_COMBINATOR_FOCUS_ACTIONS:
            raise ValueError(f"{ev_label}.action invalid: {action!r}")
        origin = ev.get("origin")
        if not isinstance(origin, str) or not origin.strip():
            raise ValueError(f"{ev_label}.origin must be a non-empty string")
        candidates = _validate_str_list(ev.get("candidates"), f"{ev_label}.candidates")
        resolved = ev.get("resolved")
        if resolved is not None and (not isinstance(resolved, str) or not resolved.strip()):
            raise ValueError(f"{ev_label}.resolved must be a non-empty string or null")
        scope_depth = ev.get("scope_depth")
        weight = ev.get("weight")
        if isinstance(scope_depth, bool) or not isinstance(scope_depth, int) or scope_depth < 0:
            raise ValueError(f"{ev_label}.scope_depth must be a non-negative int")
        if isinstance(weight, bool) or not isinstance(weight, int) or weight < 0:
            raise ValueError(f"{ev_label}.weight must be a non-negative int")

        if action == "resolve_unique":
            if resolved is None:
                raise ValueError(f"{ev_label}: resolve_unique requires non-null resolved target")
            if len(candidates) != 1 or candidates[0] != resolved:
                raise ValueError(
                    f"{ev_label}: resolve_unique requires exactly 1 matching candidate (got {candidates!r}, resolved={resolved!r})"
                )
        elif action == "resolve_missing":
            if resolved is not None or candidates:
                raise ValueError(f"{ev_label}: resolve_missing requires empty candidates and null resolved")
            if verdict == "定":
                raise ValueError(f"{ev_label}: resolve_missing cannot coexist with verdict '定'")
        elif action == "resolve_ambiguous":
            if resolved is not None:
                raise ValueError(f"{ev_label}: resolve_ambiguous must not guess a resolved target")
            if len(candidates) < 2:
                raise ValueError(f"{ev_label}: resolve_ambiguous requires >= 2 tied candidates")
            if verdict == "定":
                raise ValueError(f"{ev_label}: resolve_ambiguous cannot coexist with verdict '定'")
            if error_code is not None and error_code != "E-WEN4-PRONOUN-AMBIG":
                raise ValueError(
                    f"{ev_label}: resolve_ambiguous inconsistent with error_code {error_code!r}"
                )
        out.append({
            "action": action,
            "origin": origin,
            "candidates": candidates,
            "resolved": resolved,
            "scope_depth": scope_depth,
            "weight": weight,
        })
    return out


def _validate_yu_and_combinator_frame(
    frame: dict[str, Any],
    d_phi: dict[str, Any],
    d_info: dict[str, Any],
    d_chg: dict[str, Any],
    pol: str | None,
    active_yu_ledgers: dict[str, dict[str, Any]],
    step_label: str,
) -> None:
    """Validate optional `yu_ledger`, `yu_boundary_violation`, and `combinator_focus_events` on a frame."""
    verdict = str(d_phi.get("verdict", frame.get("verdict", "")) or "")
    raw_err = d_info.get("error_code")
    err_code = str(raw_err) if raw_err is not None else None

    raw_ledger = d_info.get("yu_ledger")
    if raw_ledger is not None:
        led = _validate_yu_ledger_obj(raw_ledger, f"{step_label}.Δ信.yu_ledger")
        if (
            led["discarded_lieyun"]
            and d_info.get("yu_boundary_violation") is None
            and pol in ("≡", "conservative")
        ):
            raise ValueError(
                f"{step_label}: lossy yu_ledger ({led['yu_name']!r}) with non-empty discarded_lieyun cannot claim conservative polarity {pol!r}"
            )
        active_yu_ledgers[led["yu_name"]] = led

    raw_viol = d_info.get("yu_boundary_violation")
    if raw_viol is not None:
        viol = _validate_yu_boundary_violation_obj(raw_viol, f"{step_label}.Δ信.yu_boundary_violation")
        if verdict != "悖":
            raise ValueError(
                f"{step_label}: yu_boundary_violation requires verdict '悖', got {verdict!r}"
            )
        if pol is not None and pol not in ("⚡", "shock_conflict"):
            raise ValueError(
                f"{step_label}: yu_boundary_violation requires ShockConflict polarity '⚡', got {pol!r}"
            )
        if err_code is not None and err_code != "E-YU-BEYOND-BOUND":
            raise ValueError(
                f"{step_label}: yu_boundary_violation inconsistent with Δ信.error_code={err_code!r}"
            )
        if viol["yu_name"] in active_yu_ledgers:
            reg = active_yu_ledgers[viol["yu_name"]]
            if viol["offending_dim"] not in reg["discarded_lieyun"]:
                raise ValueError(
                    f"{step_label}: offending_dim {viol['offending_dim']!r} not in active ledger {viol['yu_name']!r} discarded_lieyun"
                )

    raw_focus_events = d_chg.get("combinator_focus_events")
    if raw_focus_events is not None:
        _validate_combinator_focus_events_list(
            raw_focus_events,
            verdict=verdict,
            error_code=err_code,
            label=f"{step_label}.Δ变.combinator_focus_events",
        )


def _verify_combinator_eval(w: dict[str, Any]) -> ReplayResult:
    """0-TCB verifier for deterministic combinator algebra & `临` FocusStack resolution."""
    kind = "combinator_eval"
    comb_op = w.get("comb_op")
    if not isinstance(comb_op, str) or not comb_op.strip():
        return ReplayResult(False, kind, "comb_op must be a non-empty string")

    raw_stack = w.get("focus_stack")
    if not isinstance(raw_stack, list):
        return ReplayResult(False, kind, "focus_stack must be a list of scope frames")

    domain_fields_raw = w.get("domain_fields")
    domain_fields: dict[str, set[str]] | None = None
    if domain_fields_raw is not None:
        if not isinstance(domain_fields_raw, dict):
            return ReplayResult(False, kind, "domain_fields must be a dict mapping domain -> field list")
        domain_fields = {}
        for dk, dv in domain_fields_raw.items():
            if not isinstance(dk, str) or not dk.strip():
                return ReplayResult(False, kind, "domain_fields keys must be non-empty strings")
            domain_fields[dk] = set(_validate_str_list(dv, f"domain_fields[{dk!r}]"))

    entries: list[dict[str, Any]] = []
    for f_idx, frame in enumerate(raw_stack):
        if not isinstance(frame, list):
            return ReplayResult(False, kind, f"focus_stack[{f_idx}] must be a list of focus entries")
        for e_idx, entry in enumerate(frame):
            if not isinstance(entry, dict):
                return ReplayResult(False, kind, f"focus_stack[{f_idx}][{e_idx}] must be an object")
            ename = entry.get("name")
            edom = entry.get("domain")
            eweight = entry.get("weight")
            esdepth = entry.get("scope_depth")
            if not isinstance(ename, str) or not ename.strip():
                return ReplayResult(False, kind, f"focus_stack[{f_idx}][{e_idx}].name must be a non-empty string")
            if not isinstance(edom, str) or not edom.strip():
                return ReplayResult(False, kind, f"focus_stack[{f_idx}][{e_idx}].domain must be a non-empty string")
            if isinstance(eweight, bool) or not isinstance(eweight, int) or eweight < 0:
                return ReplayResult(False, kind, f"focus_stack[{f_idx}][{e_idx}].weight must be a non-negative int")
            if isinstance(esdepth, bool) or not isinstance(esdepth, int) or esdepth < 0:
                return ReplayResult(False, kind, f"focus_stack[{f_idx}][{e_idx}].scope_depth must be a non-negative int")
            efields: set[str] | None = None
            if "fields" in entry and entry["fields"] is not None:
                efields = set(_validate_str_list(entry["fields"], f"focus_stack[{f_idx}][{e_idx}].fields"))
            entries.append({
                "name": ename,
                "domain": edom,
                "weight": eweight,
                "scope_depth": esdepth,
                "fields": efields,
            })

    query = w.get("query")
    if not isinstance(query, dict):
        return ReplayResult(False, kind, "query must be a JSON object")
    q_kind = query.get("kind")
    if q_kind not in ("qi", "ellipsis"):
        return ReplayResult(False, kind, f"query.kind must be 'qi' or 'ellipsis', got {q_kind!r}")
    dom_hint = query.get("domain_hint")
    field_hint = query.get("field_hint")
    if dom_hint is not None and (not isinstance(dom_hint, str) or not dom_hint.strip()):
        return ReplayResult(False, kind, "query.domain_hint must be a non-empty string or null")
    if field_hint is not None and (not isinstance(field_hint, str) or not field_hint.strip()):
        return ReplayResult(False, kind, "query.field_hint must be a non-empty string or null")

    # Validate write_footprint explicitly (no opaque u16 bitmasks, valid canonical StateRoots)
    fp = w.get("write_footprint")
    if not isinstance(fp, dict):
        return ReplayResult(False, kind, "write_footprint must be a JSON object")
    if "root_mask10" in fp and "allowed_roots" not in fp and "roots" not in fp:
        return ReplayResult(False, kind, "opaque bitmask write_footprint forbidden")
    raw_roots = fp.get("allowed_roots") if "allowed_roots" in fp else fp.get("roots")
    if not isinstance(raw_roots, list):
        return ReplayResult(False, kind, "write_footprint.allowed_roots must be a list")
    _ = [_canonical_root_name(r) for r in raw_roots]

    # Deterministic candidate filtering
    matched: list[dict[str, Any]] = []
    for entry in entries:
        if dom_hint is not None and entry["domain"] != dom_hint:
            continue
        if field_hint is not None:
            if entry["fields"] is not None:
                if field_hint not in entry["fields"]:
                    continue
            elif domain_fields is not None:
                if field_hint not in domain_fields.get(entry["domain"], set()):
                    continue
        matched.append(entry)

    # Deterministic max-(scope_depth, weight) tier selection — NEVER breaking equal-weight same-scope ties!
    if not matched:
        actual_verdict = "缺"
        actual_resolved: str | None = None
        actual_candidates: list[str] = []
    else:
        max_tier = max((e["scope_depth"], e["weight"]) for e in matched)
        top_names: list[str] = []
        seen_names: set[str] = set()
        for e in matched:
            if (e["scope_depth"], e["weight"]) == max_tier and e["name"] not in seen_names:
                seen_names.add(e["name"])
                top_names.append(e["name"])
        if len(top_names) == 1:
            actual_verdict = "定"
            actual_resolved = top_names[0]
            actual_candidates = top_names
        else:
            actual_verdict = "缺"
            actual_resolved = None
            actual_candidates = top_names

    expected_verdict = w.get("expected_verdict")
    if expected_verdict not in ("定", "缺"):
        return ReplayResult(False, kind, f"expected_verdict must be '定' or '缺', got {expected_verdict!r}")
    if expected_verdict != actual_verdict:
        return ReplayResult(
            False,
            kind,
            f"verdict mismatch: computed {actual_verdict!r} (candidates={actual_candidates!r}) != claimed {expected_verdict!r}",
        )

    expected_resolved = w.get("expected_resolved")
    if expected_resolved is not None and (not isinstance(expected_resolved, str) or not expected_resolved.strip()):
        return ReplayResult(False, kind, "expected_resolved must be a non-empty string or null")
    if expected_resolved != actual_resolved:
        return ReplayResult(
            False,
            kind,
            f"resolved target mismatch: computed {actual_resolved!r} != claimed {expected_resolved!r}",
        )

    expected_candidates = _validate_str_list(w.get("expected_candidates"), "expected_candidates")
    if len(expected_candidates) != len(actual_candidates) or sorted(expected_candidates) != sorted(actual_candidates):
        return ReplayResult(
            False,
            kind,
            f"candidate set mismatch: computed {actual_candidates!r} != claimed {expected_candidates!r}",
        )

    if "expected_error_code" in w:
        exp_ec = w["expected_error_code"]
        if actual_verdict == "定":
            if exp_ec is not None:
                return ReplayResult(False, kind, f"resolved '定' must have null expected_error_code, got {exp_ec!r}")
        else:
            allowed_ecs = (
                {"E-WEN4-PRONOUN-AMBIG"}
                if len(actual_candidates) >= 2 or q_kind == "qi"
                else {"E-WEN4-PRONOUN-AMBIG", "MISSING_ELLIPSIS_TARGET"}
            )
            if exp_ec not in allowed_ecs:
                return ReplayResult(
                    False,
                    kind,
                    f"unresolved '缺' requires error code in {sorted(allowed_ecs)!r}, got {exp_ec!r}",
                )

    return ReplayResult(
        True,
        kind,
        f"combinator_eval verified ({comb_op}, verdict={actual_verdict}, candidates={len(actual_candidates)})",
    )


def _compose_yu_ledgers(yu1: dict[str, Any], yu2: dict[str, Any]) -> dict[str, Any]:
    """Compute canonical lax functor composition `yu2 ∘ yu1` with exact `Fraction` slack."""
    if yu1["target_domain"] != yu2["source_domain"]:
        raise ValueError(
            f"non-composable YuDualLedgers: {yu1['yu_name']!r} targets {yu1['target_domain']!r} "
            f"!= {yu2['yu_name']!r} source {yu2['source_domain']!r}"
        )
    fwd1 = {src: dst for src, dst in yu1["dim_map"]}
    rev1: dict[str, list[str]] = {}
    for src, dst in yu1["dim_map"]:
        rev1.setdefault(dst, []).append(src)

    yu2_pres = set(yu2["preserved_qi"])
    yu2_disc = set(yu2["discarded_lieyun"])

    comp_disc: list[str] = []
    seen_disc: set[str] = set()
    for d in yu1["discarded_lieyun"]:
        if d not in seen_disc:
            seen_disc.add(d)
            comp_disc.append(d)
    for d2 in yu2["discarded_lieyun"]:
        preimages = rev1.get(d2, [d2])
        for d1 in preimages:
            if d1 not in seen_disc:
                seen_disc.add(d1)
                comp_disc.append(d1)

    comp_pres: list[str] = []
    seen_pres: set[str] = set()
    for inv in yu1["preserved_qi"]:
        mapped = fwd1.get(inv, inv)
        if mapped in yu2_pres and mapped not in yu2_disc and inv not in seen_disc:
            if inv not in seen_pres:
                seen_pres.add(inv)
                comp_pres.append(inv)

    s1 = yu1["lax_slack"]
    s2 = yu2["lax_slack"]
    if s1 is None and s2 is None:
        comp_slack: Fraction | None = None
    else:
        comp_slack = (s1 if s1 is not None else Fraction(0, 1)) + (s2 if s2 is not None else Fraction(0, 1))

    return {
        "yu_name": f"{yu2['yu_name']}∘{yu1['yu_name']}",
        "source_domain": yu1["source_domain"],
        "target_domain": yu2["target_domain"],
        "preserved_qi": comp_pres,
        "discarded_lieyun": comp_disc,
        "lax_slack": comp_slack,
        "dim_map": [],
    }


def _verify_yu_lax_functor(w: dict[str, Any]) -> ReplayResult:
    """0-TCB verifier for first-class `喻` lax functor dual ledgers, composition & `喻逾其界`."""
    kind = "yu_lax_functor"
    raw_ledgers = w.get("ledgers")
    if not isinstance(raw_ledgers, list) or not raw_ledgers:
        return ReplayResult(False, kind, "ledgers must be a non-empty list")

    ledger_map: dict[str, dict[str, Any]] = {}
    for idx, raw_led in enumerate(raw_ledgers):
        led = _validate_yu_ledger_obj(raw_led, f"ledgers[{idx}]")
        if led["yu_name"] in ledger_map:
            return ReplayResult(False, kind, f"duplicate yu_name in ledgers: {led['yu_name']!r}")
        if isinstance(raw_led, dict):
            claimed_pol = raw_led.get("info_polarity", raw_led.get("expected_polarity"))
            if claimed_pol is not None:
                expected_pols = ("▼", "coarsen_forget") if led["discarded_lieyun"] else ("≡", "conservative")
                if str(claimed_pol) not in expected_pols:
                    return ReplayResult(
                        False,
                        kind,
                        f"ledgers[{idx}] polarity {claimed_pol!r} violates lax functor polarity rule {expected_pols!r}",
                    )
        ledger_map[led["yu_name"]] = led

    checks_done = 0

    # Optional composition check (`compose_pair`: [yu1_name, yu2_name])
    compose_pair = w.get("compose_pair")
    if compose_pair is not None:
        if (
            not isinstance(compose_pair, (list, tuple))
            or len(compose_pair) != 2
            or not isinstance(compose_pair[0], str)
            or not isinstance(compose_pair[1], str)
        ):
            return ReplayResult(False, kind, "compose_pair must be a [yu1_name, yu2_name] pair or null")
        n1, n2 = compose_pair[0], compose_pair[1]
        if n1 not in ledger_map or n2 not in ledger_map:
            return ReplayResult(False, kind, f"compose_pair references unknown ledger(s): {compose_pair!r}")
        yu1 = ledger_map[n1]
        yu2 = ledger_map[n2]
        computed_comp = _compose_yu_ledgers(yu1, yu2)

        # Locate claimed composed ledger if supplied explicitly or as a third ledger in `ledgers`
        claimed_comp: dict[str, Any] | None = None
        if w.get("composed_ledger") is not None:
            claimed_comp = _validate_yu_ledger_obj(w["composed_ledger"], "composed_ledger")
        elif w.get("composed_name") is not None:
            cname = str(w["composed_name"])
            if cname not in ledger_map:
                return ReplayResult(False, kind, f"composed_name {cname!r} not found in ledgers")
            claimed_comp = ledger_map[cname]
        else:
            for lname, lobj in ledger_map.items():
                if (
                    lname not in (n1, n2)
                    and lobj["source_domain"] == yu1["source_domain"]
                    and lobj["target_domain"] == yu2["target_domain"]
                ):
                    claimed_comp = lobj
                    break

        if claimed_comp is not None:
            if (
                claimed_comp["source_domain"] != computed_comp["source_domain"]
                or claimed_comp["target_domain"] != computed_comp["target_domain"]
            ):
                return ReplayResult(False, kind, "composed ledger source/target domain mismatch")
            if not set(claimed_comp["preserved_qi"]).issubset(set(yu1["preserved_qi"])):
                return ReplayResult(False, kind, "composed preserved_qi failed shrinking law (not subset of yu1.preserved_qi)")
            if set(claimed_comp["preserved_qi"]) != set(computed_comp["preserved_qi"]):
                return ReplayResult(
                    False,
                    kind,
                    f"composed preserved_qi mismatch: {claimed_comp['preserved_qi']!r} != {computed_comp['preserved_qi']!r}",
                )
            if not set(computed_comp["discarded_lieyun"]).issubset(set(claimed_comp["discarded_lieyun"])):
                return ReplayResult(
                    False,
                    kind,
                    "composed discarded_lieyun violated monotonic union law (dropped discarded micro-fiber)",
                )
            if set(claimed_comp["discarded_lieyun"]) != set(computed_comp["discarded_lieyun"]):
                return ReplayResult(
                    False,
                    kind,
                    f"composed discarded_lieyun mismatch: {claimed_comp['discarded_lieyun']!r} != {computed_comp['discarded_lieyun']!r}",
                )
            if computed_comp["lax_slack"] is not None:
                if claimed_comp["lax_slack"] is None:
                    return ReplayResult(False, kind, "composed ledger omitted lax_slack while component ledgers carry slack")
                if claimed_comp["lax_slack"] > computed_comp["lax_slack"]:
                    return ReplayResult(
                        False,
                        kind,
                        f"composed lax_slack {claimed_comp['lax_slack']} violates subadditivity <= {computed_comp['lax_slack']}",
                    )
            ledger_map[claimed_comp["yu_name"]] = claimed_comp
        else:
            # Verify laws on computed composition and register under both canonical composition labels
            if not set(computed_comp["preserved_qi"]).issubset(set(yu1["preserved_qi"])):
                return ReplayResult(False, kind, "computed composition violated shrinking preserved_qi")
            if not set(yu1["discarded_lieyun"]).issubset(set(computed_comp["discarded_lieyun"])):
                return ReplayResult(False, kind, "computed composition violated monotonic discarded_lieyun")
            ledger_map[computed_comp["yu_name"]] = computed_comp
            ledger_map[f"{n1}∘{n2}"] = computed_comp

        checks_done += 1

    # Downstream queries check (`定` on preserved dims vs `悖` + `"E-YU-BEYOND-BOUND"` on discarded dims)
    raw_queries = w.get("downstream_queries")
    if raw_queries is None:
        raw_queries = []
    if not isinstance(raw_queries, list):
        return ReplayResult(False, kind, "downstream_queries must be a list")
    for q_idx, q in enumerate(raw_queries):
        q_label = f"downstream_queries[{q_idx}]"
        if not isinstance(q, dict):
            return ReplayResult(False, kind, f"{q_label} must be a JSON object")
        q_yu = q.get("yu_name")
        q_dim = q.get("dim")
        q_verdict = q.get("expected_verdict")
        q_err = q.get("expected_error_code")
        if not isinstance(q_yu, str) or q_yu not in ledger_map:
            return ReplayResult(False, kind, f"{q_label}.yu_name unknown: {q_yu!r}")
        if not isinstance(q_dim, str) or not q_dim.strip():
            return ReplayResult(False, kind, f"{q_label}.dim must be a non-empty string")
        if q_verdict not in ("定", "悖"):
            return ReplayResult(False, kind, f"{q_label}.expected_verdict must be '定' or '悖', got {q_verdict!r}")
        if q_err is not None and not isinstance(q_err, str):
            return ReplayResult(False, kind, f"{q_label}.expected_error_code must be a string or null")

        led = ledger_map[q_yu]
        if q_dim in led["discarded_lieyun"]:
            if q_verdict != "悖" or q_err != "E-YU-BEYOND-BOUND":
                return ReplayResult(
                    False,
                    kind,
                    f"{q_label}: discarded dim {q_dim!r} on {q_yu!r} MUST trigger 悖 + E-YU-BEYOND-BOUND",
                )
        elif q_dim in led["preserved_qi"]:
            if q_verdict != "定" or q_err is not None:
                return ReplayResult(
                    False,
                    kind,
                    f"{q_label}: preserved dim {q_dim!r} on {q_yu!r} MUST yield 定 with null error code",
                )
        else:
            return ReplayResult(
                False,
                kind,
                f"{q_label}: dim {q_dim!r} is neither in preserved_qi nor discarded_lieyun of {q_yu!r}",
            )
        checks_done += 1

    if checks_done == 0:
        return ReplayResult(False, kind, "yu_lax_functor witness must check compose_pair and/or downstream_queries")
    return ReplayResult(True, kind, f"yu_lax_functor verified ({checks_done} check(s))")


# ============================================================================
# 5b. `导` Differential Ring & `F7` Outward-Rounded Interval Verifiers (0-TCB)
# ============================================================================

def _parse_diff_expr(raw: Any) -> tuple[str, Any]:
    """Parse canonical `DiffExpr` JSON AST using exact `Fraction` constants only."""
    if isinstance(raw, (int, str, Fraction)) and not isinstance(raw, bool):
        try:
            return ("const", _parse_rat(raw))
        except ValueError:
            if isinstance(raw, str) and raw.strip():
                return ("var", raw.strip())
            raise
    if isinstance(raw, list) and len(raw) == 2:
        return ("const", _parse_rat(raw))
    if not isinstance(raw, dict):
        raise ValueError(f"DiffExpr must be dict/scalar/var, got {type(raw).__name__}")
    op = str(raw.get("op", ""))
    if op == "const":
        val = raw.get("val", raw.get("value"))
        return ("const", _parse_rat(val))
    if op == "var":
        name = str(raw.get("name", ""))
        if not name:
            raise ValueError("var DiffExpr missing 'name'")
        return ("var", name)
    if op in ("add", "sub", "mul"):
        args = raw.get("args")
        if isinstance(args, list) and len(args) == 2:
            l_raw, r_raw = args[0], args[1]
        else:
            l_raw, r_raw = raw["left"], raw["right"]
        return (op, (_parse_diff_expr(l_raw), _parse_diff_expr(r_raw)))
    if op in ("neg", "inv", "exp", "ln"):
        arg_raw = raw.get("arg", raw.get("x"))
        return (op, _parse_diff_expr(arg_raw))
    if op == "pow":
        arg_raw = raw.get("arg", raw.get("base"))
        exp_val = raw.get("exp")
        if isinstance(exp_val, bool) or not isinstance(exp_val, int) or exp_val < 0:
            raise ValueError(f"pow exp must be non-negative int, got {exp_val!r}")
        return ("pow", (_parse_diff_expr(arg_raw), exp_val))
    raise ValueError(f"Unsupported DiffExpr op: {op!r}")


def _eval_dual_rat(node: tuple[str, Any], target: str, env: dict[str, Fraction]) -> tuple[Fraction, Fraction]:
    """Evaluate pure algebraic `DiffExpr` in `Fraction[ε]/(ε²=0)` with domain guards."""
    tag, payload = node
    if tag == "const":
        return (payload, Fraction(0, 1))
    if tag == "var":
        if payload not in env:
            raise ValueError(f"Unbound variable {payload!r} in DiffExpr")
        return (env[payload], Fraction(1, 1) if payload == target else Fraction(0, 1))
    if tag == "neg":
        v, dv = _eval_dual_rat(payload, target, env)
        return (-v, -dv)
    if tag in ("add", "sub", "mul"):
        a, b = payload
        va, da = _eval_dual_rat(a, target, env)
        vb, db = _eval_dual_rat(b, target, env)
        if tag == "add":
            return (va + vb, da + db)
        if tag == "sub":
            return (va - vb, da - db)
        return (va * vb, da * vb + va * db)
    if tag == "pow":
        base, k = payload
        vb, db = _eval_dual_rat(base, target, env)
        if k == 0:
            return (Fraction(1, 1), Fraction(0, 1))
        return (vb ** k, Fraction(k, 1) * (vb ** (k - 1)) * db)
    if tag == "inv":
        va, da = _eval_dual_rat(payload, target, env)
        if va == 0:
            raise ValueError("DOMAIN_GUARD_ZERO_INV")
        return (Fraction(1, 1) / va, -da / (va * va))
    if tag == "ln":
        va, _ = _eval_dual_rat(payload, target, env)
        if va <= 0:
            raise ValueError("DOMAIN_GUARD_NONPOS_LN")
        raise ValueError("TRANSCENDENTAL_REQUIRES_F7")
    raise ValueError("TRANSCENDENTAL_REQUIRES_F7")


def _sym_deriv_ast(node: tuple[str, Any], target: str) -> tuple[str, Any]:
    """Symbolic derivation AST matching `symDerivRing` / `sym_deriv`."""
    tag, payload = node
    if tag == "const":
        return ("const", Fraction(0, 1))
    if tag == "var":
        return ("const", Fraction(1, 1) if payload == target else Fraction(0, 1))
    if tag == "neg":
        return ("neg", _sym_deriv_ast(payload, target))
    if tag in ("add", "sub"):
        a, b = payload
        return (tag, (_sym_deriv_ast(a, target), _sym_deriv_ast(b, target)))
    if tag == "mul":
        a, b = payload
        return ("add", (("mul", (_sym_deriv_ast(a, target), b)), ("mul", (a, _sym_deriv_ast(b, target)))))
    if tag == "pow":
        a, k = payload
        if k == 0:
            return ("const", Fraction(0, 1))
        return ("mul", (("mul", (("const", Fraction(k, 1)), ("pow", (a, k - 1)))), _sym_deriv_ast(a, target)))
    if tag == "inv":
        if payload[0] == "const" and payload[1] == 0:
            raise ValueError("DOMAIN_GUARD_ZERO_INV")
        return ("neg", ("mul", (_sym_deriv_ast(payload, target), ("inv", ("mul", (payload, payload))))))
    if tag == "ln":
        if payload[0] == "const" and payload[1] <= 0:
            raise ValueError("DOMAIN_GUARD_NONPOS_LN")
        return ("mul", (_sym_deriv_ast(payload, target), ("inv", payload)))
    raise ValueError("TRANSCENDENTAL_REQUIRES_F7")


def _verify_diff_ring_identity(w: dict[str, Any]) -> ReplayResult:
    """0-TCB verifier for `symDerivEqDualEval` (`P-DIFF-EQUIV`) & `diffDomainGuardBlocksZeroLn` (`P-DOMAIN-GUARD`)."""
    target = str(w.get("target") or w.get("target_var") or "x")
    ast_node = _parse_diff_expr(w["expr"])
    raw_env = w.get("env") or {}
    if not isinstance(raw_env, dict):
        return ReplayResult(False, "diff_ring_identity", "env must be a JSON object")
    env = {str(k): _parse_rat(v) for k, v in raw_env.items()}
    expect_blocked = w.get("expect_domain_guard")
    try:
        dual_val, dual_eps = _eval_dual_rat(ast_node, target, env)
        deriv_ast = _sym_deriv_ast(ast_node, target)
        sym_val, _ = _eval_dual_rat(ast_node, target, env)
        sym_deriv_val, _ = _eval_dual_rat(deriv_ast, target, env)
    except ValueError as exc:
        code = str(exc)
        if expect_blocked and code == str(expect_blocked):
            return ReplayResult(True, "diff_ring_identity", f"domain guard verified: {code}")
        return ReplayResult(False, "diff_ring_identity", f"evaluation rejected: {code}")

    if expect_blocked:
        return ReplayResult(False, "diff_ring_identity", f"expected domain guard {expect_blocked!r} did not trigger")
    if dual_val != sym_val or dual_eps != sym_deriv_val:
        return ReplayResult(False, "diff_ring_identity", "internal symbolic vs dual mismatch")
    if w.get("eq_verified") is not True:
        return ReplayResult(False, "diff_ring_identity", "eq_verified must be True")
    claimed_val = _parse_rat(w["symbolic_val"])
    claimed_eps = _parse_rat(w["symbolic_deriv_val"])
    if claimed_val != sym_val or claimed_eps != sym_deriv_val:
        return ReplayResult(
            False,
            "diff_ring_identity",
            f"claimed ({claimed_val}, {claimed_eps}) != recomputed ({sym_val}, {sym_deriv_val})",
        )
    if isinstance(w.get("dual"), dict):
        dv = _parse_rat(w["dual"]["val"])
        de = _parse_rat(w["dual"]["eps"])
        if dv != sym_val or de != sym_deriv_val:
            return ReplayResult(False, "diff_ring_identity", "dual object mismatches recomputed tangent")
    return ReplayResult(True, "diff_ring_identity", f"symDeriv == evalDual verified: ({sym_val}, {sym_deriv_val})")


def _frac_interval_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def _frac_interval_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def _frac_interval_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    corners = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(corners), max(corners))


def _frac_interval_pow_nonneg(a: tuple[Fraction, Fraction], k: int) -> tuple[Fraction, Fraction]:
    if a[0] < 0:
        raise ValueError("expected non-negative lower endpoint")
    return (a[0] ** k, a[1] ** k)


def _frac_exp_pt(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Exact `Fraction` bracket matching `Dao.Analysis.Probability.RationalInterval.ratExpPt`."""
    if x == 0:
        return (Fraction(1, 1), Fraction(1, 1))
    n = max(1, min(64, int(terms)))
    k = abs(x.numerator) + 1
    u = x / Fraction(k, 1)
    poly = Fraction(0, 1)
    u_pow = Fraction(1, 1)
    fact = 1
    for m in range(n):
        if m > 0:
            fact *= m
            u_pow *= u
        poly += u_pow / Fraction(fact, 1)
    rem_fact = fact * n if n > 0 else 1
    if n > 0 and len(range(n)) == n:
        rem_fact = math.factorial(n)
    err = (abs(u) ** n) * Fraction(n + 1, rem_fact * n)
    lo_u = max(Fraction(0, 1), poly - err)
    hi_u = poly + err
    return _frac_interval_pow_nonneg((lo_u, hi_u), k)


def _frac_log_pt_direct(y: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Exact `Fraction` bracket matching `Dao.Analysis.Probability.RationalInterval.ratLogPt`."""
    if y <= 0:
        raise ValueError("DOMAIN_GUARD_NONPOS_LN")
    if y == 1:
        return (Fraction(0, 1), Fraction(0, 1))
    n = max(1, min(64, int(terms)))
    u = (y - 1) / (y + 1)
    center = Fraction(0, 1)
    for i in range(n):
        idx = i + 1
        center += (u ** idx - ((-u) ** idx)) / Fraction(idx, 1)
    rad = Fraction(2, 1) * ((abs(u) ** (n + 1)) / (Fraction(1, 1) - abs(u)))
    return (center - rad, center + rad)


def _frac_log_pt(y: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    if y <= 0:
        raise ValueError("DOMAIN_GUARD_NONPOS_LN")
    if y == 1:
        return (Fraction(0, 1), Fraction(0, 1))
    y_red = y
    m = 0
    three_halves = Fraction(3, 2)
    three_quarters = Fraction(3, 4)
    while y_red > three_halves:
        y_red /= 2
        m += 1
    while y_red < three_quarters:
        y_red *= 2
        m -= 1
    iv = _frac_log_pt_direct(y_red, terms)
    if m == 0:
        return iv
    ln2 = _frac_interval_add(
        _frac_log_pt_direct(Fraction(4, 3), terms + 4),
        _frac_log_pt_direct(three_halves, terms + 4),
    )
    m_iv = (Fraction(m, 1) * ln2[0], Fraction(m, 1) * ln2[1])
    if m < 0:
        m_iv = (m_iv[1], m_iv[0])
    return _frac_interval_add(m_iv, iv)


def _parse_rat_interval(raw: Any) -> tuple[Fraction, Fraction]:
    if not isinstance(raw, dict):
        q = _parse_rat(raw)
        return (q, q)
    lo = _parse_rat(raw["lo"])
    hi = _parse_rat(raw["hi"])
    if lo > hi:
        raise ValueError(f"invalid interval [{lo}, {hi}]")
    return (lo, hi)


def _intervals_overlap(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> bool:
    return a[0] <= b[1] and b[0] <= a[1]


def _verify_interval_bracket(w: dict[str, Any]) -> ReplayResult:
    """0-TCB verifier for `F7` outward-rounded brackets (`exp`/`log`/`eta_star`/`kl_div`/`compare`)."""
    subkind = str(w.get("subkind") or w.get("mode") or "")
    terms = int(w.get("terms", 16))
    ref_terms = max(terms + 4, 24)
    if subkind == "exp":
        x_lo, x_hi = _parse_rat_interval(w["x"])
        c_lo, c_hi = _parse_rat_interval(w["interval"])
        r_lo, _ = _frac_exp_pt(x_lo, ref_terms)
        _, r_hi = _frac_exp_pt(x_hi, ref_terms)
        if not (c_lo <= r_hi and r_lo <= c_hi and c_lo <= _frac_exp_pt(x_lo, ref_terms)[1] and _frac_exp_pt(x_hi, ref_terms)[0] <= c_hi):
            return ReplayResult(False, "interval_bracket", f"exp bracket [{c_lo}, {c_hi}] misses reference [{r_lo}, {r_hi}]")
        return ReplayResult(True, "interval_bracket", "exp bracket intersection verified")

    if subkind == "log":
        x_lo, x_hi = _parse_rat_interval(w["x"])
        if x_lo <= 0:
            if w.get("expect_domain_guard") == "DOMAIN_GUARD_NONPOS_LN":
                return ReplayResult(True, "interval_bracket", "log <= 0 domain guard verified")
            return ReplayResult(False, "interval_bracket", "log requires strictly positive interval")
        c_lo, c_hi = _parse_rat_interval(w["interval"])
        r_lo, _ = _frac_log_pt(x_lo, ref_terms)
        _, r_hi = _frac_log_pt(x_hi, ref_terms)
        if not _intervals_overlap((c_lo, c_hi), (r_lo, r_hi)):
            return ReplayResult(False, "interval_bracket", f"log bracket [{c_lo}, {c_hi}] disjoint from reference [{r_lo}, {r_hi}]")
        return ReplayResult(True, "interval_bracket", "log bracket soundness verified")

    if subkind == "eta_star":
        mu_lo, mu_hi = _parse_rat_interval(w["mu"])
        c_lo, c_hi = _parse_rat_interval(w["interval"])
        e_lo, _ = _frac_exp_pt(mu_lo, ref_terms)
        _, e_hi = _frac_exp_pt(mu_hi, ref_terms)
        ref = (e_lo - Fraction(1, 1), e_hi - Fraction(1, 1))
        if not _intervals_overlap((c_lo, c_hi), ref):
            return ReplayResult(False, "interval_bracket", f"eta* bracket [{c_lo}, {c_hi}] disjoint from reference {ref}")
        return ReplayResult(True, "interval_bracket", "eta* bracket soundness verified")

    if subkind == "kl_div":
        p_raw = [_parse_rat(x) for x in w["p"]]
        q_raw = [_parse_rat(x) for x in w["q"]]
        if len(p_raw) != len(q_raw) or sum(p_raw, Fraction(0, 1)) != 1 or sum(q_raw, Fraction(0, 1)) != 1:
            return ReplayResult(False, "interval_bracket", "kl_div inputs must be valid simplex weights")
        ref = (Fraction(0, 1), Fraction(0, 1))
        for pi, qi in zip(p_raw, q_raw):
            if pi < 0 or qi < 0:
                return ReplayResult(False, "interval_bracket", "negative weight in kl_div")
            if pi == 0:
                continue
            if qi == 0:
                return ReplayResult(False, "interval_bracket", "DOMAIN_GUARD_NONPOS_LN in kl_div")
            lp = _frac_log_pt(pi, ref_terms)
            lq = _frac_log_pt(qi, ref_terms)
            ref = _frac_interval_add(ref, _frac_interval_mul((pi, pi), _frac_interval_sub(lp, lq)))
        c_lo, c_hi = _parse_rat_interval(w["interval"])
        if not _intervals_overlap((c_lo, c_hi), ref):
            return ReplayResult(False, "interval_bracket", f"kl_div bracket [{c_lo}, {c_hi}] disjoint from reference {ref}")
        return ReplayResult(True, "interval_bracket", "kl_div bracket soundness verified")

    if subkind in ("compare", "compare_eta_star", "compare_kl"):
        rep = w.get("report") if isinstance(w.get("report"), dict) else w
        lhs = _parse_rat_interval(rep["lhs"])
        rhs = _parse_rat_interval(rep["rhs"])
        rel = str(rep.get("relation", "lt"))
        verdict = str(rep["verdict"])
        if rel == "lt":
            if verdict == "定" and not (lhs[1] < rhs[0]):
                return ReplayResult(False, "interval_bracket", f"false 定: lhs.hi {lhs[1]} >= rhs.lo {rhs[0]}")
            if verdict == "逾" and not (rhs[1] <= lhs[0]):
                return ReplayResult(False, "interval_bracket", f"false 逾: rhs.hi {rhs[1]} > lhs.lo {lhs[0]}")
            if verdict == "缺" and ((lhs[1] < rhs[0]) or (rhs[1] <= lhs[0])):
                return ReplayResult(False, "interval_bracket", "false 缺 when intervals already separated")
        elif rel == "le":
            if verdict == "定" and not (lhs[1] <= rhs[0]):
                return ReplayResult(False, "interval_bracket", "false 定 for le")
            if verdict == "逾" and not (rhs[1] < lhs[0]):
                return ReplayResult(False, "interval_bracket", "false 逾 for le")
            if verdict == "缺" and ((lhs[1] <= rhs[0]) or (rhs[1] < lhs[0])):
                return ReplayResult(False, "interval_bracket", "false 缺 for already separated le")
        if subkind == "compare_eta_star" and "mu" in w:
            mu_lo, mu_hi = _parse_rat_interval(w["mu"])
            e_lo, _ = _frac_exp_pt(mu_lo, ref_terms)
            _, e_hi = _frac_exp_pt(mu_hi, ref_terms)
            if not _intervals_overlap(rhs, (e_lo - Fraction(1, 1), e_hi - Fraction(1, 1))):
                return ReplayResult(False, "interval_bracket", "compare_eta_star rhs bracket misses true e^mu - 1")
        return ReplayResult(True, "interval_bracket", f"{subkind} separation verdict {verdict!r} verified")

    return ReplayResult(False, "interval_bracket", f"unsupported interval_bracket subkind: {subkind!r}")


# ============================================================================
# 6. Wen 4.0 (`05`) `FullGlyphDelta` Trajectory & Frame Verifier
# ============================================================================

def _canonical_root_name(raw: Any) -> str:
    if isinstance(raw, int) and not isinstance(raw, bool) and 0 <= raw < len(CANONICAL_STATE_ROOTS_10):
        return CANONICAL_STATE_ROOTS_10[raw]
    s = str(raw)
    if s in _ROOT_ALIAS_MAP:
        return _ROOT_ALIAS_MAP[s]
    raise ValueError(f"Unknown StateRoot channel: {raw!r}")


def _normalize_trace_state(raw: Any) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise ValueError("Trace state must be an object")
    if any(k in raw for k in _FORBIDDEN_BITMAP_KEYS):
        raise ValueError("Fixed-bit W4TR bitmap forbidden in FullGlyphDelta state")

    raw_roots = raw.get("roots") if isinstance(raw.get("roots"), dict) else raw
    roots: dict[str, Any] = {}
    for idx, rname in enumerate(CANONICAL_STATE_ROOTS_10):
        if rname in raw_roots:
            roots[rname] = copy.deepcopy(raw_roots[rname])
        else:
            found = False
            for alias, target in _ROOT_ALIAS_MAP.items():
                if target == rname and alias in raw_roots:
                    roots[rname] = copy.deepcopy(raw_roots[alias])
                    found = True
                    break
            if not found and str(idx) in raw_roots:
                roots[rname] = copy.deepcopy(raw_roots[str(idx)])
                found = True
            if not found:
                raise ValueError(f"State missing required canonical root {rname!r}")

    raw_zi = raw.get("zi_channels") or {}
    if not isinstance(raw_zi, dict):
        raise ValueError("zi_channels must be a dict")
    zi_channels: dict[str, Any] = {}
    for k, v in raw_zi.items():
        if isinstance(v, dict) and ":" not in str(k):
            for ch_name, ch_val in v.items():
                zi_channels[f"{k}:{ch_name}"] = copy.deepcopy(ch_val)
        else:
            sk = str(k)
            if ":" not in sk:
                raise ValueError(f"zi_channels key {sk!r} must be 'zi:chan' or nested dict")
            zi_channels[sk] = copy.deepcopy(v)

    raw_stack = raw.get("lin_stack") or []
    if not isinstance(raw_stack, list):
        raise ValueError("lin_stack must be a list")
    lin_stack = [_normalize_trace_state(frame) for frame in raw_stack]

    return {
        "roots": roots,
        "zi_channels": zi_channels,
        "lin_stack": lin_stack,
    }


def compute_state_sha256(state: dict[str, Any]) -> str:
    """Compute canonical deterministic SHA-256 digest of a normalized 10-root state."""
    norm = _normalize_trace_state(state)
    canonical_bytes = json.dumps(norm, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(canonical_bytes).hexdigest()


def _extract_four_accounts(delta: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any]]:
    if any(k in delta for k in _FORBIDDEN_BITMAP_KEYS):
        raise ValueError("Fixed-bit W4TR bitmap compression forbidden in FullGlyphDelta")
    acc = delta.get("accounts") if isinstance(delta.get("accounts"), dict) else delta
    d_phi = acc.get("ΔΦ") if "ΔΦ" in acc else delta.get("delta_phi")
    d_info = (
        acc.get("Δ信")
        if "Δ信" in acc
        else (delta.get("delta_info") if "delta_info" in delta else delta.get("delta_xin"))
    )
    d_chg = (
        acc.get("Δ变")
        if "Δ变" in acc
        else (delta.get("delta_change") if "delta_change" in delta else delta.get("delta_bian"))
    )
    d_zi = acc.get("Δ子") if "Δ子" in acc else delta.get("delta_zi")
    if not all(isinstance(x, dict) for x in (d_phi, d_info, d_chg, d_zi)):
        raise ValueError("FullGlyphDelta must carry all four structured accounts: ΔΦ, Δ信, Δ变, Δ子")
    if any(any(k in x for k in _FORBIDDEN_BITMAP_KEYS) for x in (d_phi, d_info, d_chg, d_zi)):
        raise ValueError("Fixed-bit bitmap compression forbidden inside FullGlyphDelta accounts")
    return d_phi, d_info, d_chg, d_zi


def _extract_polarity_str(delta: dict[str, Any]) -> str | None:
    if "polarity_symbol" in delta and delta["polarity_symbol"] is not None:
        return str(delta["polarity_symbol"])
    pol = delta.get("info_polarity", delta.get("polarity"))
    if isinstance(pol, dict):
        sym = pol.get("symbol", pol.get("name"))
        return str(sym) if sym is not None else None
    return str(pol) if pol is not None else None


def _parse_footprint(delta: dict[str, Any]) -> tuple[set[str], set[str], set[str]]:
    fp = delta.get("footprint") if "footprint" in delta else delta.get("write_footprint")
    if not isinstance(fp, dict):
        raise ValueError("FullGlyphDelta requires explicit structured 'footprint' object")
    if "root_mask10" in fp and "roots" not in fp and "allowed_roots" not in fp:
        raise ValueError("Opaque bitmask footprint without structured 'roots' list is forbidden")

    raw_roots = fp.get("roots") if "roots" in fp else fp.get("allowed_roots", [])
    if not isinstance(raw_roots, list):
        raise ValueError("footprint.roots must be a list of StateRoot names")
    allowed_roots = {_canonical_root_name(r) for r in raw_roots}

    raw_zis = fp.get("zi_writes") if "zi_writes" in fp else fp.get("allowed_zi", [])
    if not isinstance(raw_zis, list):
        raise ValueError("footprint.zi_writes must be a list")
    allowed_zis = {str(z) for z in raw_zis}

    raw_chans = fp.get("chan_writes") if "chan_writes" in fp else fp.get("allowed_channels", [])
    if not isinstance(raw_chans, list):
        raise ValueError("footprint.chan_writes must be a list")
    allowed_chans: set[str] = set()
    for item in raw_chans:
        if isinstance(item, (list, tuple)) and len(item) == 2:
            zi_id, ch_id = str(item[0]), str(item[1])
        elif isinstance(item, dict) and ("zi" in item or "zi_id" in item) and ("chan" in item or "channel" in item):
            zi_id = str(item["zi"] if "zi" in item else item["zi_id"])
            ch_id = str(item["chan"] if "chan" in item else item["channel"])
        elif isinstance(item, str) and ":" in item:
            zi_id, ch_id = item.split(":", 1)
        else:
            raise ValueError(f"Invalid chan_writes entry: {item!r}")
        allowed_chans.add(f"{zi_id}:{ch_id}")
        allowed_zis.add(zi_id)

    return allowed_roots, allowed_zis, allowed_chans


def compute_roots_fnv1a64(roots_obj: dict[str, Any]) -> str:
    """Recompute exact 64-bit FNV-1a hex digest over the 10 `u32` `StateRoots` NodeIds."""
    h = 0xCBF29CE484222325
    for rname in CANONICAL_STATE_ROOTS_10:
        val = roots_obj.get(rname)
        if isinstance(val, bool) or not isinstance(val, int) or val < 0 or val > 0xFFFFFFFF:
            raise ValueError(f"StateRoots.{rname} must be a u32 NodeId, got {val!r}")
        for b in val.to_bytes(4, "little"):
            h ^= b
            h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return f"{h:016x}"


def _check_taint_dict(t: Any) -> dict[str, bool]:
    if not isinstance(t, dict):
        raise ValueError("wall_taint must be a structured boolean dict (not bit-packed int)")
    out: dict[str, bool] = {}
    for key in ("has_s2", "has_s3", "has_u", "has_eff"):
        val = t.get(key, False)
        if not isinstance(val, bool):
            raise ValueError(f"wall_taint.{key} must be a bool")
        out[key] = val
    return out


def _commit_single_full_delta(
    pre_state: dict[str, Any],
    delta: dict[str, Any],
    digest_registry: dict[Any, str],
    step_label: str,
    active_yu_ledgers: dict[str, dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], tuple[set[str], set[str], set[str]], bool]:
    """Execute one pure `commit(I, Delta_g)` step with strict pre/post Frame verification."""
    if not isinstance(delta, dict):
        raise ValueError(f"{step_label}: FullGlyphDelta must be an object")
    if active_yu_ledgers is None:
        active_yu_ledgers = {}

    d_phi, d_info, d_chg, d_zi = _extract_four_accounts(delta)
    pol = _extract_polarity_str(delta)
    if pol is not None and pol not in _VALID_POLARITIES:
        raise ValueError(f"{step_label}: invalid info_polarity {pol!r}")

    _validate_yu_and_combinator_frame(
        delta,
        d_phi,
        d_info,
        d_chg,
        pol,
        active_yu_ledgers,
        step_label,
    )

    # Pre-state hash verification
    pre_sha = compute_state_sha256(pre_state)
    if "pre_hash" in delta or "pre_sha256" in delta:
        claimed_pre = str(delta.get("pre_hash") or delta.get("pre_sha256"))
        if claimed_pre != pre_sha:
            raise ValueError(f"{step_label}: pre_hash mismatch ({claimed_pre} != {pre_sha})")
    if "pre_digest64" in delta:
        d64 = delta["pre_digest64"]
        if d64 in digest_registry and digest_registry[d64] != pre_sha:
            raise ValueError(f"{step_label}: pre_digest64 collision/tamper detected")
        digest_registry[d64] = pre_sha

    allowed_roots, allowed_zis, allowed_chans = _parse_footprint(delta)

    # Check Wall-4 stratification (`v < n`) if quote_seam is active
    quote_seam = d_info.get("quote_seam")
    if isinstance(quote_seam, dict):
        v = quote_seam.get("quoted_stratum", quote_seam.get("target_stratum"))
        n = quote_seam.get("ambient_stratum", quote_seam.get("meta_stratum"))
        if isinstance(v, bool) or isinstance(n, bool) or not isinstance(v, int) or not isinstance(n, int):
            raise ValueError(f"{step_label}: quote_seam strata must be integers")
        verdict = str(d_phi.get("verdict", delta.get("verdict", "")))
        if v >= n and verdict != "悖" and d_info.get("wall4_fault") is not True:
            raise ValueError(f"{step_label}: E-WALL4-STRATA violation (v={v} >= n={n} without 悖 fault)")

    # Non-classical measurement back-action rule: if measurement_back_action is true, footprint cannot be empty!
    if d_info.get("measurement_back_action") is True and not allowed_roots and not allowed_chans:
        raise ValueError(f"{step_label}: measurement_back_action requires explicit write footprint")

    stack_op = str(d_chg.get("lin_op", delta.get("stack_op", "unchanged")))
    next_state = copy.deepcopy(pre_state)
    is_rollback = False

    if stack_op in ("pop_restore", "lin_rollback", "退临"):
        if not next_state["lin_stack"]:
            raise ValueError(f"{step_label}: lin_rollback on empty lin_stack")
        restored = next_state["lin_stack"].pop()
        next_state = copy.deepcopy(restored)
        is_rollback = True
    else:
        if stack_op in ("push", "lin_enter", "临"):
            if "GoalRoot" not in allowed_roots:
                raise ValueError(f"{step_label}: FrameViolation: lin_enter requires GoalRoot in footprint")
            snapshot = copy.deepcopy(pre_state)
            next_state["lin_stack"].append(snapshot)

        # Gather proposed root updates & Zi channel updates
        raw_root_updates = delta.get("root_updates")
        if raw_root_updates is None and isinstance(d_chg.get("root_updates"), dict):
            raw_root_updates = d_chg["root_updates"]
        if raw_root_updates is None:
            raw_root_updates = {}
        if not isinstance(raw_root_updates, dict):
            raise ValueError(f"{step_label}: root_updates must be a dict")

        # Pre-commit WriteFootprint gate on 10 StateRoots
        for rk, rval in raw_root_updates.items():
            cname = _canonical_root_name(rk)
            if cname not in allowed_roots:
                raise ValueError(f"{step_label}: FrameViolation: undeclared root write to {cname!r}")
            next_state["roots"][cname] = copy.deepcopy(rval)

        # Pre-commit WriteFootprint gate on (ZiId, ChanId)
        raw_chan_updates = delta.get("zi_channel_updates")
        if raw_chan_updates is None and isinstance(d_chg.get("zi_channel_updates"), dict):
            raw_chan_updates = d_chg["zi_channel_updates"]
        if raw_chan_updates is None:
            raw_chan_updates = {}
        if not isinstance(raw_chan_updates, dict):
            raise ValueError(f"{step_label}: zi_channel_updates must be a dict")
        for ck, cval in raw_chan_updates.items():
            sck = str(ck)
            if ":" not in sck:
                raise ValueError(f"{step_label}: zi_channel_updates key {sck!r} must be 'zi:chan'")
            zi_id, _ = sck.split(":", 1)
            if zi_id not in allowed_zis or sck not in allowed_chans:
                raise ValueError(f"{step_label}: FrameViolation: undeclared channel write to {sck!r}")
            next_state["zi_channels"][sck] = copy.deepcopy(cval)

        # Active-path 4-wall taint monotonicity check (`taintMonotoneOnActivePath`)
        pre_t = pre_state["roots"].get("TaintRoot")
        post_t = next_state["roots"].get("TaintRoot")
        if isinstance(pre_t, dict) and "wall_taint" in pre_t and isinstance(post_t, dict) and "wall_taint" in post_t:
            t0 = _check_taint_dict(pre_t["wall_taint"])
            t1 = _check_taint_dict(post_t["wall_taint"])
            rank_discharged = bool(d_chg.get("rank_proof_verified") is True)
            for axis in ("has_s2", "has_s3", "has_u", "has_eff"):
                if t0[axis] and not t1[axis]:
                    if not (axis == "has_eff" and rank_discharged):
                        raise ValueError(f"{step_label}: E-FW2-TAINT-DROP on {axis}")

        # `退` append-only chronicle check (`retireWitnessNoFalseContradiction`)
        if delta.get("glyph") == "退" or d_chg.get("op") == "retire":
            verdict = str(d_phi.get("verdict", delta.get("verdict", "")))
            if verdict == "悖":
                raise ValueError(f"{step_label}: retire step ('退') must never set verdict to '悖'")
            pre_led = pre_state["roots"].get("LedgerRoot")
            post_led = next_state["roots"].get("LedgerRoot")
            if isinstance(pre_led, list) and isinstance(post_led, list):
                if len(post_led) < len(pre_led) or not _strict_eq(post_led[: len(pre_led)], pre_led):
                    raise ValueError(f"{step_label}: LedgerRoot is append-only; prior chronicle mutated")

    # Compare against embedded post_state / post_roots if present (catches silent out-of-band mutations!)
    if "post_state" in delta or "post_roots" in delta:
        embedded_raw = (
            delta["post_state"]
            if "post_state" in delta
            else {
                "roots": delta["post_roots"],
                "zi_channels": delta.get("post_zi_channels", next_state["zi_channels"]),
                "lin_stack": next_state["lin_stack"],
            }
        )
        embedded_norm = _normalize_trace_state(embedded_raw)
        if not _strict_eq(embedded_norm, next_state):
            raise ValueError(f"{step_label}: FrameViolation: embedded post_state diverges from committed delta")

    # Post-commit bitwise Frame Assertion across all 10 StateRoots & Zi channels
    if not is_rollback:
        for rname in CANONICAL_STATE_ROOTS_10:
            if rname not in allowed_roots and not _strict_eq(next_state["roots"][rname], pre_state["roots"][rname]):
                raise ValueError(f"{step_label}: FrameViolation: post-commit change outside footprint at {rname}")
        all_chan_keys = set(pre_state["zi_channels"].keys()) | set(next_state["zi_channels"].keys())
        for ck in all_chan_keys:
            if ck not in allowed_chans:
                if ck not in pre_state["zi_channels"] or ck not in next_state["zi_channels"] or not _strict_eq(next_state["zi_channels"][ck], pre_state["zi_channels"][ck]):
                    raise ValueError(f"{step_label}: FrameViolation: channel {ck!r} changed outside footprint")

    # `Δ子` (`ZiRippleReport`) write-isolation & vertical shielding checks
    shielded_peers = d_zi.get("shielded_peers", [])
    if not isinstance(shielded_peers, list):
        raise ValueError(f"{step_label}: Δ子.shielded_peers must be a list")
    for peer in shielded_peers:
        p_prefix = f"{peer}:"
        for ck in set(pre_state["zi_channels"].keys()) | set(next_state["zi_channels"].keys()):
            if ck.startswith(p_prefix) and not _strict_eq(pre_state["zi_channels"].get(ck), next_state["zi_channels"].get(ck)):
                raise ValueError(f"{step_label}: FrameViolation: shielded_peer {peer!r} mutated at {ck!r}")

    vertical_chain = d_zi.get("vertical_chain", [])
    if isinstance(vertical_chain, list):
        saw_green_shield = False
        for entry in vertical_chain:
            tag = entry[1] if isinstance(entry, (list, tuple)) and len(entry) >= 2 else (entry.get("tag") if isinstance(entry, dict) else "")
            if saw_green_shield and tag in ("INTRA_YUN_LEAKAGE", "INTER_YUN_AGGREGATION_LEAKAGE"):
                raise ValueError(f"{step_label}: Δ子 vertical leakage cannot appear above DYNAMIC_OSCILLATION_SHIELDED")
            if tag == "DYNAMIC_OSCILLATION_SHIELDED":
                saw_green_shield = True

    # Iron Law 4: Compositional `ZoomClosure` verification (`L1 -> L0` subtape)
    subtape = delta.get("subtape")
    if subtape is not None:
        if not isinstance(subtape, list) or not subtape:
            raise ValueError(f"{step_label}: subtape, when present, must be a non-empty list of L0 micro-frames")
        sub_state = copy.deepcopy(pre_state)
        union_sub_roots: set[str] = set()
        union_sub_chans: set[str] = set()
        has_sub_rollback = False
        for m_idx, micro in enumerate(subtape):
            sub_state, (sr, _, sc), sub_rb = _commit_single_full_delta(
                sub_state,
                micro,
                digest_registry,
                f"{step_label}.subtape[{m_idx}]",
                active_yu_ledgers=active_yu_ledgers,
            )
            union_sub_roots |= sr
            union_sub_chans |= sc
            has_sub_rollback = has_sub_rollback or sub_rb
        if not _strict_eq(sub_state, next_state):
            raise ValueError(f"{step_label}: ZoomClosure violated: subtape commitList != macro commit")
        if not is_rollback and not has_sub_rollback:
            if not union_sub_roots.issubset(allowed_roots) or not union_sub_chans.issubset(allowed_chans):
                raise ValueError(f"{step_label}: ZoomClosure violated: micro-frame exceeded macro WriteFootprint")

    # Post-state hash verification
    post_sha = compute_state_sha256(next_state)
    if "post_hash" in delta or "post_sha256" in delta:
        claimed_post = str(delta.get("post_hash") or delta.get("post_sha256"))
        if claimed_post != post_sha:
            raise ValueError(f"{step_label}: post_hash mismatch ({claimed_post} != {post_sha})")
    if "post_digest64" in delta:
        d64 = delta["post_digest64"]
        if d64 in digest_registry and digest_registry[d64] != post_sha:
            raise ValueError(f"{step_label}: post_digest64 collision/tamper detected")
        digest_registry[d64] = post_sha

    return next_state, (allowed_roots, allowed_zis, allowed_chans), is_rollback


def _verify_slab_roots_dict(roots_obj: Any, label: str) -> dict[str, Any]:
    if not isinstance(roots_obj, dict):
        raise ValueError(f"{label}: StateRoots must be an object")
    expected_d64 = compute_roots_fnv1a64(roots_obj)
    claimed_d64 = roots_obj.get("state_digest64")
    if claimed_d64 is not None and str(claimed_d64).lower() != expected_d64:
        raise ValueError(f"{label}: state_digest64 mismatch ({claimed_d64!r} != {expected_d64!r})")
    out = {r: int(roots_obj[r]) for r in CANONICAL_STATE_ROOTS_10}
    out["state_digest64"] = expected_d64
    return out


def _replay_slab_frame_stream(
    frames: list[Any],
    expected_final_roots: dict[str, Any] | None,
    expected_final_digest64: str | None,
    label_prefix: str = "frame",
    active_yu_ledgers: dict[str, dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], set[str]]:
    """Replay live `SessionSlab` `FullGlyphDelta` frames (`Op 10`/`Op 11`) with 0-TCB FNV-1a & Frame checks."""
    lin_stack: list[dict[str, Any]] = []
    cur_roots: dict[str, Any] | None = None
    union_roots: set[str] = set()
    if active_yu_ledgers is None:
        active_yu_ledgers = {}

    for idx, frame in enumerate(frames):
        step_label = f"{label_prefix}[{idx}]"
        if not isinstance(frame, dict):
            raise ValueError(f"{step_label}: frame must be an object")
        d_phi, d_info, d_chg, d_zi = _extract_four_accounts(frame)
        pol = _extract_polarity_str(frame)
        if pol is not None and pol not in _VALID_POLARITIES:
            raise ValueError(f"{step_label}: invalid polarity {pol!r}")

        _validate_yu_and_combinator_frame(
            frame,
            d_phi,
            d_info,
            d_chg,
            pol,
            active_yu_ledgers,
            step_label,
        )

        pre_r = _verify_slab_roots_dict(frame.get("pre_roots"), f"{step_label}.pre_roots")
        post_r = _verify_slab_roots_dict(frame.get("post_roots"), f"{step_label}.post_roots")
        if cur_roots is not None and pre_r != cur_roots:
            raise ValueError(f"{step_label}: pre_roots discontinuity ({pre_r['state_digest64']} != {cur_roots['state_digest64']})")

        allowed_roots, _, _ = _parse_footprint(frame)
        union_roots |= allowed_roots

        fp_raw = frame.get("footprint") or {}
        if fp_raw.get("includes_measurement_backaction") is True and not allowed_roots:
            raise ValueError(f"{step_label}: includes_measurement_backaction requires non-empty footprint")

        mutations = frame.get("mutations")
        if not isinstance(mutations, list):
            raise ValueError(f"{step_label}: missing structured mutations list")
        has_push_lin = False
        has_pop_lin = False
        has_retire = False
        has_discharge_eff = False
        for m_idx, mut in enumerate(mutations):
            if not isinstance(mut, dict) or "root" not in mut or "kind" not in mut:
                raise ValueError(f"{step_label}: malformed mutation[{m_idx}]")
            target_r = _canonical_root_name(mut["root"])
            if target_r not in allowed_roots:
                raise ValueError(f"{step_label}: FrameViolation: undeclared mutation root {target_r!r}")
            mk = str(mut["kind"])
            if mk == "PushLinSandbox":
                has_push_lin = True
            elif mk == "PopLinSandbox":
                has_pop_lin = True
            elif mk == "RetireWitness":
                has_retire = True

        # Post-commit bitwise Frame Assertion across all 10 StateRoots
        actual_changed = [r for r in CANONICAL_STATE_ROOTS_10 if pre_r[r] != post_r[r]]
        for ch_r in actual_changed:
            if ch_r not in allowed_roots:
                raise ValueError(f"{step_label}: FrameViolation: slot {ch_r!r} mutated outside footprint")
        if "changed_roots" in frame:
            claimed_changed = [_canonical_root_name(r) for r in frame["changed_roots"]]
            if claimed_changed != actual_changed:
                raise ValueError(f"{step_label}: changed_roots mismatch ({claimed_changed!r} != {actual_changed!r})")

        # `临 / 退临` snapshot stack verification (`linRollbackRestoresSnapshot`)
        if has_push_lin:
            lin_stack.append(dict(pre_r))
        if has_pop_lin:
            if not lin_stack:
                raise ValueError(f"{step_label}: PopLinSandbox on empty lin_stack")
            snap_r = lin_stack.pop()
            if post_r != snap_r:
                raise ValueError(f"{step_label}: linRollbackRestoresSnapshot violated on PopLinSandbox")

        # Four-wall taint monotonicity & Wall-4 `v < n` stratification checks
        wb = d_info.get("wall_before")
        wa = d_info.get("wall_after")
        if isinstance(wb, dict) and isinstance(wa, dict) and not has_pop_lin:
            tb = _check_taint_dict(wb)
            ta = _check_taint_dict(wa)
            notes = d_chg.get("notes") or d_phi.get("notes") or []
            has_discharge_eff = any("用" in str(n) or "Rank" in str(n) or "discharge" in str(n) for n in notes) or (
                tb["has_eff"] and not ta["has_eff"] and str(frame.get("glyph")) == "用"
            )
            for axis in ("has_s2", "has_s3", "has_u", "has_eff"):
                if tb[axis] and not ta[axis]:
                    if not (axis == "has_eff" and (has_discharge_eff or str(frame.get("verdict")) == "定")):
                        raise ValueError(f"{step_label}: E-FW2-TAINT-DROP on {axis}")

        w4 = d_info.get("wall4_quote_check")
        if isinstance(w4, dict):
            qv = w4.get("quoted_stratum")
            mn = w4.get("meta_stratum")
            if isinstance(qv, int) and isinstance(mn, int) and not isinstance(qv, bool) and not isinstance(mn, bool):
                if qv >= mn and (w4.get("strict_lt_ok") is True or str(frame.get("verdict")) == "定"):
                    raise ValueError(f"{step_label}: E-WALL4-STRATA violation (v={qv} >= n={mn})")

        if has_retire and str(frame.get("verdict")) == "悖":
            raise ValueError(f"{step_label}: RetireWitness ('退') must never set verdict to '悖'")

        stage_morph = d_chg.get("stage_morph")
        if isinstance(stage_morph, dict):
            sm_glue = str(stage_morph.get("gluing_status", ""))
            sm_prom = stage_morph.get("promoted_s1")
            if sm_prom is True:
                if sm_glue != "环贯":
                    raise ValueError(f"{step_label}: stage_morph promoted_s1=true requires 环贯")
                if isinstance(wa, dict) and any(wa.get(k) for k in ("has_s2", "has_s3", "has_u", "has_eff")):
                    raise ValueError(f"{step_label}: stage_morph promoted_s1=true requires pure S1 wall")

        # Vertical `Δ子` shielding sanity check
        v_chain = d_zi.get("vertical_chain", [])
        if isinstance(v_chain, list):
            saw_green = False
            for entry in v_chain:
                tag = entry.get("tag", "") if isinstance(entry, dict) else (entry[1] if isinstance(entry, (list, tuple)) and len(entry) >= 2 else "")
                if saw_green and tag in ("INTRA_YUN_LEAKAGE", "INTER_YUN_AGGREGATION_LEAKAGE"):
                    raise ValueError(f"{step_label}: vertical leakage cannot appear above green shield")
                if tag == "DYNAMIC_OSCILLATION_SHIELDED":
                    saw_green = True

        # Recursive `ZoomClosure` verification on `zoom_span.micro_frames` / `sub_deltas`
        zspan = frame.get("zoom_span")
        micro_list = (
            zspan.get("micro_frames")
            if isinstance(zspan, dict) and isinstance(zspan.get("micro_frames"), list) and zspan["micro_frames"]
            else (frame.get("sub_deltas") if isinstance(frame.get("sub_deltas"), list) and frame["sub_deltas"] else None)
        )
        if micro_list is not None:
            first_micro_pre = _verify_slab_roots_dict(micro_list[0].get("pre_roots"), f"{step_label}.micro[0].pre_roots")
            if first_micro_pre != pre_r:
                raise ValueError(f"{step_label}: ZoomClosure micro[0].pre_roots != macro pre_roots")
            micro_final, micro_union = _replay_slab_frame_stream(
                micro_list,
                expected_final_roots=post_r,
                expected_final_digest64=post_r["state_digest64"],
                label_prefix=f"{step_label}.micro",
                active_yu_ledgers=active_yu_ledgers,
            )
            if micro_final != post_r:
                raise ValueError(f"{step_label}: ZoomClosure micro final_roots != macro post_roots")
            if not micro_union.issubset(allowed_roots):
                raise ValueError(f"{step_label}: ZoomClosure micro footprint exceeded macro footprint")

        cur_roots = post_r

    if cur_roots is None:
        if expected_final_roots is not None:
            cur_roots = _verify_slab_roots_dict(expected_final_roots, f"{label_prefix}.final_roots")
        else:
            raise ValueError("empty frame stream without state_roots")

    if expected_final_roots is not None:
        exp_r = _verify_slab_roots_dict(expected_final_roots, f"{label_prefix}.state_roots")
        if cur_roots != exp_r:
            raise ValueError(f"{label_prefix}: final post_roots != claimed state_roots")
    if expected_final_digest64 is not None:
        if cur_roots["state_digest64"] != str(expected_final_digest64).lower():
            raise ValueError(
                f"{label_prefix}: final state_digest64 mismatch ({cur_roots['state_digest64']} != {expected_final_digest64})"
            )
    return cur_roots, union_roots


def replay_full_glyph_deltas(trace_payload: dict[str, Any] | str | bytes) -> ReplayResult:
    """Independently replay a sequence of structured `FullGlyphDelta` commits (`0`-TCB).

    Supports both:
    - Explicit 10-root state traces (`initial_state` + `deltas` + `final_state`/`final_hash` SHA-256), and
    - Live `daoli_seed_wasm.wasm` `Op 10` `SessionSlab` traces (`frames` + `state_roots` + 64-bit FNV-1a).
    """
    kind = "full_glyph_deltas"
    try:
        if isinstance(trace_payload, (bytes, bytearray)):
            trace_payload = trace_payload.decode("utf-8")
        if isinstance(trace_payload, str):
            trace_payload = json.loads(
                trace_payload,
                parse_float=_reject_scalar,
                parse_constant=_reject_scalar,
            )
        if not isinstance(trace_payload, dict):
            return ReplayResult(False, kind, "trace payload must be a JSON object")
        _reject_floats_deep(trace_payload)
        w = trace_payload.get("witness") if isinstance(trace_payload.get("witness"), dict) else trace_payload
        if "kind" in w and str(w["kind"]) in ("full_glyph_deltas", "full_glyph_delta_trace", "replay_full_glyph_deltas"):
            kind = str(w["kind"])
        if any(k in w for k in _FORBIDDEN_BITMAP_KEYS):
            return ReplayResult(False, kind, "fixed-bit W4TR bitmap trace forbidden")

        # Mode B: Native `daoli_seed_wasm.wasm` Op 10 / SessionSlab `frames` stream
        if "initial_state" not in w and isinstance(w.get("frames"), list):
            frames = w["frames"]
            if not frames and not w.get("allow_empty", False):
                return ReplayResult(False, kind, "frames list cannot be empty")
            if "state_roots" not in w and "state_digest64" not in w:
                return ReplayResult(False, kind, "slab frames trace requires final state_roots or state_digest64")
            _replay_slab_frame_stream(
                frames,
                expected_final_roots=w.get("state_roots") if isinstance(w.get("state_roots"), dict) else None,
                expected_final_digest64=str(w["state_digest64"]) if "state_digest64" in w else None,
            )
            return ReplayResult(
                True,
                kind,
                f"replayed {len(frames)} SessionSlab FullGlyphDelta frame(s); FNV-1a and Frame invariants verified",
            )

        if "initial_state" not in w:
            return ReplayResult(False, kind, "missing initial_state")
        deltas = w.get("deltas") if "deltas" in w else w.get("full_glyph_deltas")
        if not isinstance(deltas, list) or (not deltas and not w.get("allow_empty", False)):
            return ReplayResult(False, kind, "deltas must be a non-empty list of FullGlyphDelta objects")
        if "final_state" not in w and "final_hash" not in w and "final_sha256" not in w:
            return ReplayResult(False, kind, "missing final_state or final_hash")

        cur_state = _normalize_trace_state(w["initial_state"])
        digest_registry: dict[Any, str] = {}
        init_sha = compute_state_sha256(cur_state)
        if "initial_hash" in w or "initial_sha256" in w:
            claimed_init = str(w.get("initial_hash") or w.get("initial_sha256"))
            if claimed_init != init_sha:
                return ReplayResult(False, kind, f"initial_hash mismatch: {claimed_init} != {init_sha}")

        active_yu_ledgers: dict[str, dict[str, Any]] = {}
        for idx, delta in enumerate(deltas):
            cur_state, _, _ = _commit_single_full_delta(
                cur_state,
                delta,
                digest_registry,
                f"step[{idx}]",
                active_yu_ledgers=active_yu_ledgers,
            )

        if "final_state" in w:
            expected_final = _normalize_trace_state(w["final_state"])
            if not _strict_eq(cur_state, expected_final):
                return ReplayResult(False, kind, "replayed final_state diverges from claimed final_state")

        final_sha = compute_state_sha256(cur_state)
        if "final_hash" in w or "final_sha256" in w:
            claimed_final_hash = str(w.get("final_hash") or w.get("final_sha256"))
            if claimed_final_hash != final_sha:
                return ReplayResult(False, kind, f"final_hash mismatch: {claimed_final_hash} != {final_sha}")

        return ReplayResult(
            True,
            kind,
            f"replayed {len(deltas)} FullGlyphDelta step(s); final SHA-256 and Frame invariants verified",
        )
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        return ReplayResult(False, kind, f"FullGlyphDelta replay rejected: {exc}")


# ============================================================================
# 6b. Wave 1 Causal Poset (`先/隔`) + Cyclic Feedback (`互饲`) + Wave 2 Exact `Q(√2, i)` (`F6`)
# ============================================================================

def _qr2i_parse(raw: Any) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Parse exact `a + b*sqrt(2) + c*i + d*sqrt(2)*i` over `Fraction` (zero float)."""
    if isinstance(raw, (int, str, Fraction)) and not isinstance(raw, bool):
        return (_parse_rat(raw), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    if isinstance(raw, list):
        vals = [_parse_rat(x) for x in raw[:4]]
        while len(vals) < 4:
            vals.append(Fraction(0, 1))
        return (vals[0], vals[1], vals[2], vals[3])
    if isinstance(raw, dict):
        return (
            _parse_rat(raw.get("a", "0")),
            _parse_rat(raw.get("b", "0")),
            _parse_rat(raw.get("c", "0")),
            _parse_rat(raw.get("d", "0")),
        )
    raise ValueError(f"Invalid QRoot2I scalar: {raw!r}")


def _qr2i_add(
    x: tuple[Fraction, Fraction, Fraction, Fraction],
    y: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def _qr2i_sub(
    x: tuple[Fraction, Fraction, Fraction, Fraction],
    y: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def _qr2i_conj(
    x: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (x[0], x[1], -x[2], -x[3])


def _qr2i_mul(
    x: tuple[Fraction, Fraction, Fraction, Fraction],
    y: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (
        a1 * a2 + 2 * b1 * b2 - c1 * c2 - 2 * d1 * d2,
        a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2,
        a1 * c2 + c1 * a2 + 2 * b1 * d2 + 2 * d1 * b2,
        a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2,
    )


def _qmat_parse(raw: Any) -> list[list[tuple[Fraction, Fraction, Fraction, Fraction]]]:
    rows = raw.get("rows") if isinstance(raw, dict) else raw
    if not isinstance(rows, list) or not rows:
        raise ValueError("QMat must have non-empty rows")
    dim = len(rows)
    out = []
    for r in rows:
        if not isinstance(r, list) or len(r) != dim:
            raise ValueError("QMat must be square")
        out.append([_qr2i_parse(c) for c in r])
    return out


def _qmat_mul(A: list[list[Any]], B: list[list[Any]]) -> list[list[Any]]:
    n = len(A)
    if len(B) != n:
        raise ValueError("QMat dimension mismatch")
    zero = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    out = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = zero
            for k in range(n):
                acc = _qr2i_add(acc, _qr2i_mul(A[i][k], B[k][j]))
            out[i][j] = acc
    return out


def _qmat_sub(A: list[list[Any]], B: list[list[Any]]) -> list[list[Any]]:
    n = len(A)
    if len(B) != n:
        raise ValueError("QMat dimension mismatch")
    return [[_qr2i_sub(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def _qmat_add(A: list[list[Any]], B: list[list[Any]]) -> list[list[Any]]:
    n = len(A)
    if len(B) != n:
        raise ValueError("QMat dimension mismatch")
    return [[_qr2i_add(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def _qmat_dagger(A: list[list[Any]]) -> list[list[Any]]:
    n = len(A)
    return [[_qr2i_conj(A[j][i]) for j in range(n)] for i in range(n)]


def _qmat_trace(A: list[list[Any]]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    acc = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    for i in range(len(A)):
        acc = _qr2i_add(acc, A[i][i])
    return acc


def _qmat_is_zero(A: list[list[Any]]) -> bool:
    zero = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    return all(cell == zero for row in A for cell in row)


def _qmat_partial_trace_env_2x2(rho4: list[list[Any]]) -> list[list[Any]]:
    if len(rho4) != 4:
        raise ValueError("partial trace requires 4x4 matrix")
    return [
        [
            _qr2i_add(rho4[2 * i][2 * j], rho4[2 * i + 1][2 * j + 1])
            for j in range(2)
        ]
        for i in range(2)
    ]


def _qmat_embed_local_a(A: list[list[Any]]) -> list[list[Any]]:
    zero = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    out = [[zero for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i % 2 == j % 2:
                out[i][j] = A[i // 2][j // 2]
    return out


def _verify_causal_poset(w: dict[str, Any]) -> ReplayResult:
    mode = str(w.get("mode") or "")
    edges_raw = w.get("edges")
    adj: dict[str, set[str]] = {}
    if isinstance(edges_raw, list):
        for item in edges_raw:
            if isinstance(item, (list, tuple)) and len(item) >= 2:
                u, v = str(item[0]), str(item[1])
                adj.setdefault(u, set()).add(v)
                adj.setdefault(v, set())

    def _has_path(src: str, dst: str) -> bool:
        if src == dst:
            return False
        seen = {src}
        stack = [src]
        while stack:
            cur = stack.pop()
            for nxt in adj.get(cur, ()):
                if nxt == dst:
                    return True
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return False

    if mode == "spacelike_claim":
        a, b = str(w["a"]), str(w["b"])
        claimed_sp = bool(w["is_spacelike"])
        verdict = str(w["verdict"])
        ref_path = [str(x) for x in (w.get("refuting_path") or [])]
        if claimed_sp:
            if verdict != "定":
                return ReplayResult(False, "causal_poset", f"spacelike claim verdict must be 定, got {verdict}")
            if a == b:
                return ReplayResult(False, "causal_poset", "identical event cannot be spacelike")
            if ref_path:
                return ReplayResult(False, "causal_poset", "spacelike claim cannot carry refuting_path")
            if edges_raw is not None and (_has_path(a, b) or _has_path(b, a)):
                return ReplayResult(False, "causal_poset", "edges contain causal path refuting spacelike claim")
            return ReplayResult(True, "causal_poset", f"spacelike {a} ⊥ {b} verified")
        else:
            if verdict != "悖":
                return ReplayResult(False, "causal_poset", f"refuted spacelike verdict must be 悖, got {verdict}")
            if a != b and len(ref_path) < 2:
                return ReplayResult(False, "causal_poset", "refuted spacelike must include causal path >= 2 nodes")
            if edges_raw is not None and len(ref_path) >= 2:
                for u, v in zip(ref_path, ref_path[1:]):
                    if v not in adj.get(u, ()):
                        return ReplayResult(False, "causal_poset", f"refuting_path edge {u}->{v} missing in edges")
            return ReplayResult(True, "causal_poset", f"refuted spacelike via path {' -> '.join(ref_path)}")

    if mode == "spacelike_footprints":
        commutes = bool(w["commutes"])
        sp = bool(w["spacelike_events"])
        disj = bool(w["disjoint_footprints"])
        verdict = str(w["verdict"])
        conflicts = w.get("conflicting_slots") or []
        if commutes != (sp and disj):
            return ReplayResult(False, "causal_poset", "commutes != (spacelike_events and disjoint_footprints)")
        if commutes and (verdict != "定" or conflicts):
            return ReplayResult(False, "causal_poset", "commuting footprints must have verdict 定 and no conflicts")
        if not commutes and verdict != "悖":
            return ReplayResult(False, "causal_poset", "non-commuting footprints must have verdict 悖")
        if not disj and not conflicts:
            return ReplayResult(False, "causal_poset", "footprint conflict requires non-empty conflicting_slots")
        return ReplayResult(True, "causal_poset", f"spacelike footprints check verified (commutes={commutes})")

    if mode == "proper_time":
        tau_ab = int(w["tau_ab"])
        tau_bc = int(w["tau_bc"])
        tau_ac = int(w["tau_ac"])
        holds = bool(w["reverse_triangle_holds"])
        if holds != (tau_ab + tau_bc <= tau_ac):
            return ReplayResult(False, "causal_poset", "reverse_triangle_holds mismatch")
        return ReplayResult(True, "causal_poset", f"proper_time {tau_ab}+{tau_bc} <= {tau_ac} verified")

    if mode == "precedence":
        if int(w.get("proper_time", 0)) < 1:
            return ReplayResult(False, "causal_poset", "strict causal precedence must have proper_time >= 1")
        return ReplayResult(True, "causal_poset", "causal precedence verified")

    return ReplayResult(False, "causal_poset", f"unsupported causal_poset mode {mode!r}")


def _verify_cyclic_feedback(w: dict[str, Any]) -> ReplayResult:
    g_raw = w["gain_matrix"]
    b_raw = w["drive"]
    n = len(g_raw)
    if n == 0 or len(b_raw) != n:
        return ReplayResult(False, "cyclic_feedback", "invalid gain_matrix/drive dimensions")
    G = [[_parse_rat(c) for c in row] for row in g_raw]
    if any(len(row) != n for row in G):
        return ReplayResult(False, "cyclic_feedback", "non-square gain_matrix")
    for row in G:
        for entry in row:
            if entry < 0:
                return ReplayResult(False, "cyclic_feedback", "negative gain forbidden")
    b = [_parse_rat(c) for c in b_raw]
    stable = bool(w["stable"])
    verdict = str(w["verdict"])

    if "loop_gain_product" in w and w["loop_gain_product"] is not None:
        claimed_prod = _parse_rat(w["loop_gain_product"])
        if n == 2 and G[0][0] == 0 and G[1][1] == 0:
            actual_prod = G[0][1] * G[1][0]
            if actual_prod != claimed_prod:
                return ReplayResult(
                    False,
                    "cyclic_feedback",
                    f"loop_gain_product mismatch: {claimed_prod} != {actual_prod}",
                )

    if stable:
        if verdict != "定":
            return ReplayResult(False, "cyclic_feedback", f"contractive feedback verdict must be 定, got {verdict}")
        fp_raw = w.get("fixed_point")
        if not isinstance(fp_raw, list) or len(fp_raw) != n:
            return ReplayResult(False, "cyclic_feedback", "contractive feedback missing fixed_point")
        x = [_parse_rat(v) for v in fp_raw]
        if any(xi < 0 for xi in x):
            return ReplayResult(False, "cyclic_feedback", "contractive fixed_point must be >= 0")
        for i in range(n):
            lhs = x[i] - sum((G[i][j] * x[j] for j in range(n)), Fraction(0, 1))
            if lhs != b[i]:
                return ReplayResult(
                    False,
                    "cyclic_feedback",
                    f"(I-G)x* != b at row {i}: {lhs} != {b[i]}",
                )
        return ReplayResult(True, "cyclic_feedback", "exact Fraction (I-G)x* = b fixed point verified")

    if verdict != "逾":
        return ReplayResult(False, "cyclic_feedback", f"runaway feedback verdict must be 逾, got {verdict}")
    trace = w.get("rollout_trace")
    if not isinstance(trace, list) or len(trace) < 2:
        return ReplayResult(False, "cyclic_feedback", "runaway feedback requires rollout_trace")
    steps = [[_parse_rat(v) for v in st] for st in trace]
    for k in range(len(steps) - 1):
        expected_nxt = [
            b[i] + sum((G[i][j] * steps[k][j] for j in range(n)), Fraction(0, 1))
            for i in range(n)
        ]
        if steps[k + 1] != expected_nxt:
            return ReplayResult(False, "cyclic_feedback", f"rollout_trace tampered at step {k + 1}")
    # Independently confirm instability via Gaussian elimination of (I - G)
    M = [
        [(Fraction(1, 1) if i == j else Fraction(0, 1)) - G[i][j] for j in range(n)]
        for i in range(n)
    ]
    all_pos = True
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            all_pos = False
            break
        for i in range(k + 1, n):
            fac = M[i][k] / piv
            for j in range(k, n):
                M[i][j] -= fac * M[k][j]
    if all_pos:
        return ReplayResult(False, "cyclic_feedback", "claimed runaway but (I-G) is M-matrix stable")
    return ReplayResult(True, "cyclic_feedback", "runaway feedback instability + rollout verified")


def _verify_quantum_f6(w: dict[str, Any]) -> ReplayResult:
    mode = str(w.get("mode") or "")

    if mode == "commute":
        A = _qmat_parse(w["a"])
        B = _qmat_parse(w["b"])
        claimed_comm = _qmat_parse(w["commutator"])
        actual_comm = _qmat_sub(_qmat_mul(A, B), _qmat_mul(B, A))
        if actual_comm != claimed_comm:
            return ReplayResult(False, "quantum_f6", "commutator [A, B] mismatch")
        actual_zero = _qmat_is_zero(actual_comm)
        if bool(w["commutes"]) != actual_zero:
            return ReplayResult(False, "quantum_f6", "commutes flag contradicts [A, B]")
        expected_v = "定" if actual_zero else "缺"
        if str(w["verdict"]) != expected_v:
            return ReplayResult(False, "quantum_f6", f"verdict must be {expected_v}")
        return ReplayResult(True, "quantum_f6", f"exact Q(sqrt(2),i) commutator verified (commutes={actual_zero})")

    if mode == "luders_measure":
        rho0 = _qmat_parse(w["rho_before"])
        rho1 = _qmat_parse(w["rho_after"])
        claimed_dist = _qmat_parse(w["disturbance"])
        actual_dist = _qmat_sub(rho1, rho0)
        if actual_dist != claimed_dist:
            return ReplayResult(False, "quantum_f6", "Lüders disturbance rho_after - rho_before mismatch")
        actual_disturbed = not _qmat_is_zero(actual_dist)
        if bool(w["disturbed"]) != actual_disturbed:
            return ReplayResult(False, "quantum_f6", "disturbed flag contradicts disturbance matrix")
        if bool(w["includes_measurement_backaction"]) != actual_disturbed:
            return ReplayResult(
                False,
                "quantum_f6",
                "back-action invariant violated: includes_measurement_backaction != disturbed",
            )
        if actual_disturbed:
            if str(w["verdict"]) != "缺" or w.get("que_subkind") != "NONCOMMUTING_NO_JOINT_POVM":
                return ReplayResult(False, "quantum_f6", "disturbed measurement must emit 缺 + NONCOMMUTING_NO_JOINT_POVM")
        elif str(w["verdict"]) != "定":
            return ReplayResult(False, "quantum_f6", "undisturbed measurement must emit 定")
        return ReplayResult(True, "quantum_f6", f"Lüders back-action verified (disturbed={actual_disturbed})")

    if mode == "commutant_boundary":
        local_op = _qmat_parse(w["local_op"])
        kraus = [_qmat_parse(k) for k in w["kraus"]]
        rho_before = _qmat_parse(w["rho_before"])
        rho_after = _qmat_parse(w["rho_after"])
        a_emb = _qmat_embed_local_a(local_op)
        all_comm = all(_qmat_is_zero(_qmat_sub(_qmat_mul(a_emb, k), _qmat_mul(k, a_emb))) for k in kraus)
        if bool(w["all_kraus_commute_with_local"]) != all_comm:
            return ReplayResult(False, "quantum_f6", "all_kraus_commute_with_local mismatch")
        re_after = [[(Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) for _ in range(4)] for _ in range(4)]
        for k in kraus:
            re_after = _qmat_add(re_after, _qmat_mul(_qmat_mul(k, rho_before), _qmat_dagger(k)))
        if re_after != rho_after:
            return ReplayResult(False, "quantum_f6", "Kraus post-state mismatch")
        tr0 = _qmat_partial_trace_env_2x2(rho_before)
        tr1 = _qmat_partial_trace_env_2x2(rho_after)
        if tr0 != _qmat_parse(w["tr_env_before"]) or tr1 != _qmat_parse(w["tr_env_after"]):
            return ReplayResult(False, "quantum_f6", "partial trace Tr_B mismatch")
        inv_ok = (tr0 == tr1)
        chg_ok = (rho_before != rho_after)
        if bool(w["local_reduced_invariant"]) != inv_ok or bool(w["global_state_changed"]) != chg_ok:
            return ReplayResult(False, "quantum_f6", "commutant invariance / global change flag mismatch")
        return ReplayResult(True, "quantum_f6", "Type I commutant partial-trace blindness verified")

    if mode == "bell_chsh":
        exp = _qr2i_parse(w["expectation"])
        sq = _parse_rat(w["expectation_squared"])
        cls_sq = _parse_rat(w["classical_bound_squared"])
        if exp != (Fraction(0, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1)):
            return ReplayResult(False, "quantum_f6", f"CHSH expectation must be exact 2*sqrt(2), got {exp}")
        if 2 * exp[1] * exp[1] != sq or sq != Fraction(8, 1) or cls_sq != Fraction(4, 1):
            return ReplayResult(False, "quantum_f6", "CHSH squared comparison mismatch (8 > 4)")
        if not bool(w["exceeds_classical_bound"]):
            return ReplayResult(False, "quantum_f6", "CHSH must flag exceeds_classical_bound=True")
        return ReplayResult(True, "quantum_f6", "exact Q(sqrt(2),i) Bell CHSH 2*sqrt(2) (8 > 4) verified")

    if mode == "seq_prod":
        g = _qmat_parse(w["sqrt_g"])
        traj = [_qmat_parse(m) for m in w["trajectory"]]
        if len(traj) < 2:
            return ReplayResult(False, "quantum_f6", "seq_prod trajectory too short")
        fixed = (traj[-1] == traj[-2])
        if bool(w["fixed_face_holds"]) != fixed:
            return ReplayResult(False, "quantum_f6", "fixed_face_holds mismatch")
        exp = _qmat_trace(_qmat_mul(g, traj[-1]))
        if exp != _qr2i_parse(w["face_expectation"]):
            return ReplayResult(False, "quantum_f6", "seq_prod face_expectation trace mismatch")
        return ReplayResult(True, "quantum_f6", "sequential-product fixed face verified")

    if mode == "petz_recovery":
        rho = _qmat_parse(w["input_state"])
        rec = _qmat_parse(w["recovered_state"])
        res = _qmat_parse(w["residual"])
        if _qmat_sub(rec, rho) != res:
            return ReplayResult(False, "quantum_f6", "Petz residual != recovered - input")
        if bool(w["classical_pinsker_refused"]):
            if str(w["verdict"]) != "悖" or w.get("error_code") != "E-QUANTUM-NO-CLASSICAL-PINSKER":
                return ReplayResult(False, "quantum_f6", "classical Pinsker refusal must emit 悖 + E-QUANTUM-NO-CLASSICAL-PINSKER")
            return ReplayResult(True, "quantum_f6", "Petz classical Pinsker-KL hard refusal verified")
        exact_fixed = _qmat_is_zero(res)
        if bool(w["exact_prior_fixed"]) != exact_fixed:
            return ReplayResult(False, "quantum_f6", "exact_prior_fixed contradicts residual")
        return ReplayResult(True, "quantum_f6", "exact Z-dephasing Petz recovery check verified")

    return ReplayResult(False, "quantum_f6", f"unsupported quantum_f6 mode {mode!r}")


# ============================================================================
# 7. Top-Level Unified Entrypoint (`verify_witness`) & CLI
# ============================================================================

def _verify_stage_open(w: dict[str, Any]) -> ReplayResult:
    """Exact 0-TCB verifier for cross-stage `开维` (`stage_open`) three-ticket certificates."""
    kind = "stage_open"
    from_states = w.get("from_states")
    embed_map = w.get("embed_map")
    proj_map = w.get("proj_map")
    old_obs = w.get("old_obs")
    new_obs = w.get("new_obs")
    live = w.get("live")
    if (
        not isinstance(from_states, list)
        or not from_states
        or not isinstance(embed_map, dict)
        or not isinstance(proj_map, dict)
        or not isinstance(old_obs, dict)
        or not isinstance(new_obs, dict)
        or not isinstance(live, dict)
    ):
        return ReplayResult(False, kind, "stage_open requires non-empty from_states, embed_map, proj_map, old_obs, new_obs, live")

    # Ticket 1: Conservative embedding & section `proj(embed(s)) == s`
    for s in from_states:
        s_key = str(s)
        if s_key not in embed_map:
            return ReplayResult(False, kind, f"missing embed_map[{s_key!r}]")
        emb = str(embed_map[s_key])
        if emb not in proj_map:
            return ReplayResult(False, kind, f"missing proj_map[{emb!r}]")
        if str(proj_map[emb]) != s_key:
            return ReplayResult(
                False,
                kind,
                f"section violated at {s_key!r}: proj(embed(s))={proj_map[emb]!r} != {s_key!r}",
            )

    # Optional dependent Sigma branch check (`disabled_branches` map to uniform unit coordinate)
    branch_coords = w.get("branch_coords")
    disabled_states = w.get("disabled_states")
    if isinstance(branch_coords, dict) and isinstance(disabled_states, list):
        for ds in disabled_states:
            ds_key = str(ds)
            emb = str(embed_map.get(ds_key, ""))
            if branch_coords.get(emb) != w.get("unit_coord", "unit"):
                return ReplayResult(
                    False,
                    kind,
                    f"disabled branch state {ds_key!r} failed dependent unit coordinate check",
                )

    # Ticket 2: Non-vacuous `gapNew` blindspot break pair
    gap_pair = w.get("gap_pair")
    if not isinstance(gap_pair, dict) or "a" not in gap_pair or "b" not in gap_pair:
        return ReplayResult(False, kind, "missing gap_pair {a, b}")
    pa = str(gap_pair["a"])
    pb = str(gap_pair["b"])
    if pa not in proj_map or pb not in proj_map:
        return ReplayResult(False, kind, "gap_pair endpoints missing in proj_map")
    old_a = str(proj_map[pa])
    old_b = str(proj_map[pb])
    if old_a not in old_obs or old_b not in old_obs:
        return ReplayResult(False, kind, "projected gap_pair endpoints missing in old_obs")
    if old_obs[old_a] != old_obs[old_b]:
        return ReplayResult(False, kind, "gap_pair does not share old observation fiber")
    if pa not in new_obs or pb not in new_obs or pa not in live or pb not in live:
        return ReplayResult(False, kind, "gap_pair endpoints missing in new_obs or live")
    if new_obs[pa] == new_obs[pb]:
        return ReplayResult(False, kind, "gap_pair failed to separate new_obs")
    if bool(live[pa]) == bool(live[pb]):
        return ReplayResult(False, kind, "gap_pair failed to separate live viability")

    # Ticket 3: P3 CoverSite gluing + S1/S2 promotion gate
    cover_site = w.get("cover_site")
    if not isinstance(cover_site, dict):
        return ReplayResult(False, kind, "missing cover_site")
    cover_res = _verify_cover_gluing(cover_site)
    if not cover_res.ok:
        return ReplayResult(False, kind, f"cover_site rejected: {cover_res.reason}")

    gluing_outcome = str(cover_site.get("outcome") or cover_site.get("verdict") or "")
    wall = str(w.get("wall") or "理")
    promoted_s1 = w.get("promoted_s1")
    if not isinstance(promoted_s1, bool):
        return ReplayResult(False, kind, "promoted_s1 must be a boolean")

    if gluing_outcome == "环贯":
        expected_promoted = wall in ("理", "S1")
        if promoted_s1 != expected_promoted:
            return ReplayResult(
                False,
                kind,
                f"promoted_s1={promoted_s1} inconsistent with wall={wall!r} and outcome=环贯",
            )
    elif gluing_outcome == "环戾":
        if wall in ("理", "S1"):
            return ReplayResult(False, kind, "E-STAGE-GLUING-OBSTRUCTION: S1 cannot promote 环戾")
        if promoted_s1:
            return ReplayResult(False, kind, "obstructed 环戾 cannot set promoted_s1=True")
        if wall not in ("验", "S2"):
            return ReplayResult(False, kind, f"obstructed expansion must park in 验/S2, got {wall!r}")
    else:
        return ReplayResult(False, kind, f"unsupported stage_open gluing outcome {gluing_outcome!r}")

    return ReplayResult(
        True,
        kind,
        f"stage_open 3 tickets verified (gluing={gluing_outcome}, wall={wall}, promoted_s1={promoted_s1})",
    )


def verify_witness(payload: dict[str, Any] | str | bytes) -> ReplayResult:
    """Independently verify any `daoli_seed_wasm.wasm` (`04c` or `05`) witness or trace."""
    try:
        if isinstance(payload, (bytes, bytearray)):
            payload = payload.decode("utf-8")
        if isinstance(payload, str):
            payload = json.loads(payload, parse_float=_reject_scalar, parse_constant=_reject_scalar)
        if not isinstance(payload, dict):
            return ReplayResult(False, "unknown", "payload must be a JSON object")
        _reject_floats_deep(payload)
    except (TypeError, UnicodeDecodeError, ValueError) as exc:
        return ReplayResult(False, "unknown", f"replay rejected: {exc}")

    w = payload.get("witness") if isinstance(payload.get("witness"), dict) else payload
    kind = str(w.get("kind") or payload.get("witness_kind") or "")
    try:
        if kind in ("full_glyph_deltas", "full_glyph_delta_trace", "replay_full_glyph_deltas"):
            return replay_full_glyph_deltas(w)
        if kind in ("coproduct_branch", "coprod_branch"):
            return _verify_coproduct_branch(w, kind=kind)
        if kind == "stage_open":
            return _verify_stage_open(w)
        dispatch = {
            "finite_countermodel": _verify_finite_countermodel,
            "yun_split_pair": _verify_yun_split_pair,
            "farkas_rat": _verify_farkas_rat,
            "holonomy_cycle": _verify_holonomy_cycle,
            "cover_gluing": _verify_cover_gluing,
            "stoch_simplex": _verify_stoch_simplex,
            "precond_compat": _verify_precond_compat,
            "causal_poset": _verify_causal_poset,
            "cyclic_feedback": _verify_cyclic_feedback,
            "quantum_f6": _verify_quantum_f6,
            "diff_ring_identity": _verify_diff_ring_identity,
            "interval_bracket": _verify_interval_bracket,
            "combinator_eval": _verify_combinator_eval,
            "yu_lax_functor": _verify_yu_lax_functor,
        }
        fn = dispatch.get(kind)
        if fn is not None:
            return fn(w)
        if kind == "horizon_shift":
            shifted = bool(w.get("simulate_shift")) or (w.get("old_horizon") != w.get("new_horizon"))
            invalidated = (w.get("guard_preserved") is False) or bool(w.get("invalidated"))
            ok = shifted and invalidated
            return ReplayResult(ok, kind, "S2 guard invalidated" if ok else "shift did not invalidate S2 guard")
        if kind == "ambient_sidechannel":
            drains = [_parse_rat(x) for x in (w.get("drains") or [])]
            inflows = [_parse_rat(x) for x in (w.get("inflows") or [])]
            ok = bool(drains) and sum(drains, Fraction(0, 1)) > sum(inflows, Fraction(0, 1))
            return ReplayResult(ok, kind, "drain > inflow" if ok else "drain <= inflow")
        return ReplayResult(False, kind or "unknown", f"unsupported witness kind: {kind!r}")
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        return ReplayResult(False, kind or "unknown", f"replay rejected: {exc}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raw_in = sys.stdin.read()
    else:
        with open(sys.argv[1], "r", encoding="utf-8") as fh:
            raw_in = fh.read()
    res = verify_witness(raw_in)
    print(json.dumps({"ok": res.ok, "kind": res.kind, "reason": res.reason}, ensure_ascii=False))
    sys.exit(0 if res.ok else 1)
