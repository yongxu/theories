"""Independent 0-TCB witness replayer for `daoli_seed_wasm.wasm` outputs.

Pure Python 3.11+ stdlib ONLY (`-B -O`-safe: ZERO bare ``assert``, ZERO
``float`` literals, ZERO local home paths, ZERO solver heuristics).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
import operator
import sys
from typing import Any

_BIN = {"add": operator.add, "sub": operator.sub, "mul": operator.mul, "le": operator.le, "lt": operator.lt, "ge": operator.ge, "gt": operator.gt}


@dataclass(frozen=True, slots=True)
class ReplayResult:
    """Verification outcome of an independent 0-TCB witness replay."""
    ok: bool
    kind: str
    reason: str
def _reject_scalar(raw: Any) -> Any:
    raise ValueError(f"Forbidden scalar: {raw!r}")

def _parse_rat(raw: Any) -> Fraction:
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, (bool, float)):
        raise ValueError(f"Forbidden scalar: {type(raw).__name__}")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, str):
        s = raw.strip()
        if any(c in s for c in ".eE"):
            raise ValueError(f"Float string forbidden: {raw!r}")
        if "/" in s:
            n, d = (int(p) for p in s.split("/", 1))
            return Fraction(n, d) if d > 0 else _reject_scalar(raw)
        return Fraction(int(s), 1)
    pair = (raw["num"], raw["den"]) if isinstance(raw, dict) and "num" in raw and "den" in raw else raw
    if isinstance(pair, (list, tuple)) and len(pair) == 2 and not any(isinstance(x, (bool, float)) for x in pair):
        n, d = int(pair[0]), int(pair[1])
        return Fraction(n, d) if d > 0 else _reject_scalar(raw)
    raise ValueError(f"Invalid RatWire: {raw!r}")

def _lookup(tbl: Any, key: Any, default: Any = None) -> Any:
    if not isinstance(tbl, dict):
        return default
    return tbl[key] if key in tbl else tbl.get(",".join(str(x) for x in key) if isinstance(key, tuple) else str(key), default)

def _eval(node: Any, env: dict[str, Any], model: dict[str, Any]) -> Any:
    if not isinstance(node, dict):
        return _reject_scalar(node) if isinstance(node, float) else (env[node] if isinstance(node, str) and node in env else node)
    op = node.get("op") or node.get("kind")
    if op == "var":
        return env[node["name"]]
    if op in ("bool", "lit", "int", "rat"):
        v = node["value"]
        return bool(v) if op == "bool" else (_parse_rat(v) if op == "rat" or isinstance(v, (list, dict)) else v)
    if op in ("app", "fn", "pred", "call"):
        args = tuple(_eval(a, env, model) for a in node.get("args", ()))
        key = args[0] if len(args) == 1 else args
        if op in ("app", "fn"):
            res = _lookup(model.get("functions", {}).get(node["name"], {}), key)
            return res if res is not None else _reject_scalar(f"missing fn {node['name']}")
        tbl = model.get("predicates", {}).get(node["name"], {})
        return ((args[0] if len(args) == 1 else list(args)) in tbl or list(args) in tbl) if isinstance(tbl, list) else bool(_lookup(tbl, key, False))
    if op in _BIN:
        return _BIN[op](_parse_rat(_eval(node["left"], env, model)), _parse_rat(_eval(node["right"], env, model)))
    if op in ("eq", "neq", "iff"):
        return (_eval(node["left"], env, model) == _eval(node["right"], env, model)) != (op == "neq")
    if op in ("pair", "fst", "snd"):
        return (_eval(node["left"], env, model), _eval(node["right"], env, model)) if op == "pair" else _eval(node["arg"], env, model)[0 if op == "fst" else 1]
    if op == "not":
        return not _eval(node["arg"], env, model)
    if op == "implies":
        return (not _eval(node.get("left", node.get("ante")), env, model)) or bool(_eval(node.get("right", node.get("cons")), env, model))
    if op in ("and", "or"):
        vals = [bool(_eval(it, env, model)) for it in (node.get("args") or [node["left"], node["right"]])]
        return all(vals) if op == "and" else any(vals)
    if op in ("forall", "exists"):
        dom, guard, body, var = node.get("domain", model.get("domain", [])), node.get("guard"), node["body"], node["var"]
        for item in dom:
            sub = {**env, var: item}
            if (guard is None or _eval(guard, sub, model)) and bool(_eval(body, sub, model)) == (op == "exists"):
                return op == "exists"
        return op == "forall"
    raise ValueError(f"Unsupported AST op: {op!r}")


def _verify_finite_countermodel(w: dict[str, Any]) -> ReplayResult:
    model = dict(w.get("model") or w)
    if (not isinstance(model.get("domain"), list) or not model["domain"]) and isinstance(model.get("domain_size"), int) and model["domain_size"] > 0:
        model["domain"] = list(range(model["domain_size"]))
    dom = model.get("domain")
    premises, claim = w.get("premises"), w.get("claim") or w.get("conclusion")
    if not isinstance(dom, list) or not dom or not isinstance(premises, list) or claim is None:
        return ReplayResult(False, "finite_countermodel", "missing domain, premises, or claim")
    fns = model.get("functions")
    if fns is not None:
        dom_has_bool = any(isinstance(d, bool) for d in dom)
        if not isinstance(fns, dict) or not all(isinstance(t, dict) and all(v in dom and not (isinstance(v, bool) and not dom_has_bool) for v in t.values()) for t in fns.values()):
            return ReplayResult(False, "finite_countermodel", "function image outside domain")
    env = dict(model.get("assignment") or model.get("vars") or {})
    for idx, prem in enumerate(premises):
        if not _eval(prem, env, model):
            return ReplayResult(False, "finite_countermodel", f"premise[{idx}] evaluated False")
    return ReplayResult(False, "finite_countermodel", "claim evaluated True") if _eval(claim, env, model) else ReplayResult(True, "finite_countermodel", "all premises True and claim False")
def _verify_yun_split_pair(w: dict[str, Any]) -> ReplayResult:
    pair = w.get("pair")
    u1, u2 = (pair[0], pair[1]) if isinstance(pair, list) and len(pair) == 2 else (w.get("u1"), w.get("u2"))
    if u1 is None or u2 is None:
        return ReplayResult(False, "yun_split_pair", "missing witness pair")
    def attr(f: str) -> tuple[Any, Any]:
        if f"{f}_map" in w:
            return _lookup(w[f"{f}_map"], u1), _lookup(w[f"{f}_map"], u2)
        if f"{f}_u1" in w and f"{f}_u2" in w:
            return w[f"{f}_u1"], w[f"{f}_u2"]
        if isinstance(u1, dict) and isinstance(u2, dict) and f in u1 and f in u2:
            return u1[f], u2[f]
        return (True, True) if f == "proj" and w.get("view_agree") is True else (None, None)
    p1, p2 = attr("proj")
    v1, v2 = attr("prop")
    if p1 is None or p2 is None or p1 != p2:
        return ReplayResult(False, "yun_split_pair", "proj(u1) != proj(u2)")
    return ReplayResult(True, "yun_split_pair", "proj(u1) == proj(u2) and prop(u1) != prop(u2)") if (v1 is not None and v2 is not None and v1 != v2) else ReplayResult(False, "yun_split_pair", "prop(u1) == prop(u2)")


def _verify_farkas_rat(w: dict[str, Any]) -> ReplayResult:
    lam_r, a_r, b_r = w.get("lambda") or w.get("multipliers"), w.get("A") or w.get("matrix"), w.get("b") or w.get("rhs")
    if not isinstance(lam_r, list) or not isinstance(a_r, list) or not isinstance(b_r, list) or not lam_r:
        return ReplayResult(False, "farkas_rat", "missing lambda, A, or b")
    lam, b, a = [_parse_rat(x) for x in lam_r], [_parse_rat(x) for x in b_r], [[_parse_rat(c) for c in r] for r in a_r]
    ncols = len(a[0]) if a else 0
    if len(lam) != len(a) or len(lam) != len(b) or any(len(r) != ncols for r in a) or any(li < 0 for li in lam):
        return ReplayResult(False, "farkas_rat", "invalid dimensions or negative multiplier")
    form, lam_a = w.get("form", "eq"), [sum(lam[i] * a[i][j] for i in range(len(lam))) for j in range(ncols)]
    if (form == "eq" and any(v != 0 for v in lam_a)) or (form == "le" and any(v > 0 for v in lam_a)) or (form == "ge" and any(v < 0 for v in lam_a)) or sum(lam[i] * b[i] for i in range(len(lam))) >= 0:
        return ReplayResult(False, "farkas_rat", "Farkas sign condition failed")
    if w.get("scale_kind") == "Nat" and all(k in w for k in ("r0", "floor", "delta", "t_star")):
        r0, floor, delta, t_star = _parse_rat(w["r0"]), _parse_rat(w["floor"]), _parse_rat(w["delta"]), w["t_star"]
        if any(x.denominator != 1 for x in (r0, floor, delta)) or delta <= 0 or not isinstance(t_star, int) or isinstance(t_star, bool) or t_star <= 0 or (r0 - t_star * delta >= floor):
            return ReplayResult(False, "farkas_rat", "Nat integrality or exhaustion T* failed")
    return ReplayResult(True, "farkas_rat", "exact Farkas certificate verified")
def _verify_holonomy_cycle(w: dict[str, Any]) -> ReplayResult:
    edges = w.get("edges") or w.get("transitions")
    if not isinstance(edges, list) or not edges:
        return ReplayResult(False, "holonomy_cycle", "missing cycle edges")
    if all(isinstance(e, dict) and "src" in e and "dst" in e for e in edges) and any(edges[i]["dst"] != edges[(i + 1) % len(edges)]["src"] for i in range(len(edges))):
        return ReplayResult(False, "holonomy_cycle", "edges do not form a closed cycle")
    perms = [e.get("perm", e.get("map")) if isinstance(e, dict) else e for e in edges]
    if all(isinstance(p, list) for p in perms):
        n = len(perms[0])
        if n == 0 or any(len(p) != n or sorted(p) != list(range(n)) for p in perms):
            return ReplayResult(False, "holonomy_cycle", "invalid edge bijection")
        cur = list(range(n))
        for p in perms:
            cur = [p[x] for x in cur]
        return ReplayResult(cur != list(range(n)), "holonomy_cycle", "holonomy != identity" if cur != list(range(n)) else "holonomy equals identity")
    if w.get("group") == "Z2" or all(isinstance(p, int) and not isinstance(p, bool) for p in perms):
        total = sum(int(p) for p in perms) % int(w.get("modulus", 2))
        return ReplayResult(total != 0, "holonomy_cycle", f"modular holonomy defect={total}")
    return ReplayResult(False, "holonomy_cycle", "unsupported edge representation")

def verify_witness(payload: dict[str, Any] | str | bytes) -> ReplayResult:
    """Independently verify any `daoli_seed_wasm.wasm` counterexample or witness."""
    if isinstance(payload, (bytes, bytearray)):
        payload = payload.decode("utf-8")
    if isinstance(payload, str):
        payload = json.loads(payload, parse_float=_reject_scalar, parse_constant=_reject_scalar)
    if not isinstance(payload, dict):
        return ReplayResult(False, "unknown", "payload must be a JSON object")
    w = payload.get("witness") if isinstance(payload.get("witness"), dict) else payload
    kind = str(w.get("kind") or payload.get("witness_kind") or "")
    try:
        fn = {"finite_countermodel": _verify_finite_countermodel, "yun_split_pair": _verify_yun_split_pair, "farkas_rat": _verify_farkas_rat, "holonomy_cycle": _verify_holonomy_cycle}.get(kind)
        if fn is not None:
            return fn(w)
        if kind == "horizon_shift":
            ok = (bool(w.get("simulate_shift")) or w.get("old_horizon") != w.get("new_horizon")) and (w.get("guard_preserved") is False or bool(w.get("invalidated")))
            return ReplayResult(ok, kind, "S2 guard invalidated" if ok else "shift did not invalidate S2 guard")
        if kind == "ambient_sidechannel":
            drains, inflows = [_parse_rat(x) for x in (w.get("drains") or [])], [_parse_rat(x) for x in (w.get("inflows") or [])]
            ok = bool(drains) and sum(drains) > sum(inflows)
            return ReplayResult(ok, kind, "drain > inflow" if ok else "drain <= inflow")
        return ReplayResult(False, kind or "unknown", f"unsupported witness kind: {kind!r}")
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        return ReplayResult(False, kind or "unknown", f"replay rejected: {exc}")
if __name__ == "__main__":
    raw_in = sys.stdin.read() if len(sys.argv) < 2 else open(sys.argv[1], "r", encoding="utf-8").read()
    res = verify_witness(raw_in)
    print(json.dumps({"ok": res.ok, "kind": res.kind, "reason": res.reason}, ensure_ascii=False))
    sys.exit(0 if res.ok else 1)
