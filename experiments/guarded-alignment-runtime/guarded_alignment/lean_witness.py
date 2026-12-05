"""Emit and check finite Lean witnesses. Relations use tuples of indices or dense
Boolean tables. Unary predicates use lists of members or dense Boolean vectors.
Numeric function tables are dense and ordered by their argument indices.
"""

from __future__ import annotations

import contextlib
import copy
import hashlib
import hmac
import importlib.util
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
import threading
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path
from typing import Any, Mapping

from .prc_ir import (
    PrcCompileError,
    TAMPER_BOUNDS,
    TAMPER_TRAP_ESCAPE,
    VERDICT_VERIFIED_WITNESS,
    same_ir,
    to_exact_fraction,
    to_exact_int,
    to_nonneg_frac,
    verdict_exit_code,
)

_MODAL = "Becoming.Kernel.Modal"
_OPEN = "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture"
_CAPTURE = "ConstructiveSynthesis.ReflectiveCapture"
_DISS = "Becoming.Kernel.DissipativeOpen"

_ARITH = """
theorem nat_le_of_ble : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _+1, 0, h => Bool.noConfusion h
  | _+1, _+1, h => Nat.succ_le_succ (nat_le_of_ble h)

theorem nat_lt_contradiction : ∀ {a b : Nat}, b ≤ a → a < b → False
  | _, 0, _, h => Nat.not_lt_zero _ h
  | 0, _+1, h, _ => Nat.not_succ_le_zero _ h
  | _+1, _+1, h, t =>
    nat_lt_contradiction (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ t)

theorem bool_clash (h : false = true) : False := Bool.noConfusion h
"""

_NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*\Z")
_FORBIDDEN = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|propext|Classical\.choice|Quot\.sound|simp(?:a|_all)?|"
    r"decide|native_decide|run_cmd|initialize|builtin_initialize|"
    r"Nat\.lt_of_sub_eq_succ|Lean\.ofReduceBool)\b|#eval\b"
)


_ALLOWED_WITNESS_IMPORTS = frozenset({
    "Init", "Becoming", "Becoming.Kernel.Modal", "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched", "Becoming.Kernel.Diagonal", "Becoming.Kernel.FiniteCounting",
    "ConstructiveSynthesis", "ConstructiveSynthesis.ReflectiveCapture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture", "CompilerTarget",
    "CompilerTarget.Way", "DaoliNativeKernel",
})


_RAW_OPEN = re.compile(r'r(#*)"')


def _scan_lean_source(source: str) -> tuple[str, list[tuple[str, Any, int]], str | None]:
    chars = list(source)
    tokens = []
    i = 0

    def id_start(ch):
        # Lean v4.30.0-rc2, Init.Meta.Defs.isIdFirst / isLetterLike.
        c = ord(ch)
        return (ch == "_" or "a" <= ch <= "z" or "A" <= ch <= "Z"
                or 0x3B1 <= c <= 0x3C9 and c != 0x3BB
                or 0x391 <= c <= 0x3A9 and c not in (0x3A0, 0x3A3)
                or 0x3CA <= c <= 0x3FB or 0x1F00 <= c <= 0x1FFE
                or 0x2100 <= c <= 0x214F or 0x1D49C <= c <= 0x1D59F
                or 0xC0 <= c <= 0xFF and c not in (0xD7, 0xF7)
                or 0x100 <= c <= 0x17F)

    def id_continue(ch):
        c = ord(ch)
        return (id_start(ch) or "0" <= ch <= "9" or ch in "'!?"
                or 0x2080 <= c <= 0x2089 or 0x2090 <= c <= 0x209C
                or 0x1D62 <= c <= 0x1D6A or c == 0x2C7C)

    def error(detail):
        return "".join(chars), tokens, detail

    while i < len(source):
        start = i
        ch = source[i]
        if ch.isspace():
            i += 1
            continue
        if source.startswith(("--", "/-"), i):
            doc = source.startswith(("/--", "/-!"), i)
            if ch == "-":
                i = source.find("\n", i)
                if i < 0:
                    i = len(source)
            else:
                depth = 1
                i += 2
                while depth and i < len(source):
                    if source.startswith("/-", i):
                        depth += 1
                        i += 2
                    elif source.startswith("-/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                if depth:
                    return error("Unterminated Lean block comment")
            for pos in range(start, i):
                if chars[pos] != "\n":
                    chars[pos] = " "
            if doc:
                tokens.append(("DOC_COMMENT", None, start))
            continue
        boundary = i == 0 or not id_continue(source[i-1])
        raw = _RAW_OPEN.match(source, i) if ch == "r" and boundary else None
        if raw:
            close = '"' + raw[1]
            end = source.find(close, raw.end())
            if end < 0:
                return error("Unterminated Lean raw string literal")
            i = end + len(close)
            kind = "STRING"
        elif ch == '"' or (ch == "'" and boundary):
            kind = "STRING" if ch == '"' else "CHAR"
            i += 1
            while i < len(source) and source[i] != ch:
                i += 2 if source[i] == "\\" else 1
            if i >= len(source):
                return error("Unterminated Lean " + ("string" if kind == "STRING" else "character") + " literal")
            i += 1
        elif ch == "«" or id_start(ch):
            parts = []
            while True:
                if source[i] == "«":
                    end = source.find("»", i+1)
                    if end < 0:
                        return error("Unterminated Lean guillemet identifier")
                    parts.append(source[i+1:end])
                    i = end+1
                else:
                    j = i
                    i += 1
                    while i < len(source) and id_continue(source[i]):
                        i += 1
                    parts.append(source[j:i])
                if not (i+1 < len(source) and source[i] == "." and
                        (source[i+1] == "«" or id_start(source[i+1]))):
                    break
                i += 1
            tokens.append(("NAME", (tuple(parts), source[start:i]), start))
            continue
        else:
            kind = "SEMI" if ch == ";" else "OTHER"
            i += 1
        tokens.append((kind, source[start:i], start))
    return "".join(chars), tokens, None


def strip_lean_comments(source: str) -> str:
    if not isinstance(source, str):
        raise TypeError("Lean source must be a str")
    return _scan_lean_source(source)[0]


def extract_lean_imports(
    stripped_source: str, allowed_imports: frozenset[str],
) -> tuple[list[str], str | None]:
    if not isinstance(stripped_source, str):
        return [], "Lean source must be a string"
    _, tokens, err = _scan_lean_source(stripped_source)
    if err:
        return [], err
    allowed = {tuple(m.split(".")): m for m in allowed_imports}
    found = []
    in_header = True
    phase = 0
    i = 0

    def word(pos):
        if pos < len(tokens) and tokens[pos][0] == "NAME":
            return tokens[pos][1][1]
        return None

    while i < len(tokens):
        keyword = word(i)
        if in_header and keyword == "module" and phase == 0:
            phase = 1
        elif in_header and keyword == "prelude" and phase <= 1:
            phase = 2
        elif in_header and keyword in {"public", "private", "meta", "import"}:
            while word(i) in {"public", "private", "meta"}:
                i += 1
            if word(i) != "import":
                in_header = False
                continue
            phase = 3
            i += 1
            if i == len(tokens):
                return [], "Empty Lean import statement"
            kind, value, _ = tokens[i]
            parts, raw = value if kind == "NAME" else ((), value)
            if raw == "all" or parts not in allowed:
                return [], f"Unauthorized Lean import: {raw}"
            if allowed[parts] not in found:
                found.append(allowed[parts])
            if i+1 < len(tokens) and tokens[i+1][0] == "SEMI":
                return [], "Invalid ';' in Lean import header"
        else:
            if keyword == "import" and (i == 0 or tokens[i-1][:2] != ("OTHER", ".")):
                return [], "Unauthorized late Lean import statement"
            in_header = False
        i += 1
    return found, None


def _get(data, *keys):
    for key in keys:
        if key in data:
            return data[key]
    raise ValueError(f"Missing field {keys[0]}")


def _nat(value, label):
    n = to_exact_int(value, label)
    if n < 0:
        raise PrcCompileError(TAMPER_BOUNDS, f"{label}: negative natural {n}")
    return n


def _index(value, n):
    i = _nat(value, "index")
    if i >= n:
        raise PrcCompileError(TAMPER_BOUNDS, f"Index {i} outside Fin {n}")
    return i


def _fin(i, n):
    i = _index(i, n)
    proof = f"Nat.zero_lt_succ {n - i - 1}"
    for _ in range(i):
        proof = f"Nat.succ_lt_succ ({proof})"
    return f"(Fin.mk {i} ({proof}) : Fin {n})"


def _carrier(data, *keys):
    n = _nat(_get(data, *keys), keys[0])
    if n == 0:
        raise PrcCompileError(TAMPER_BOUNDS, f"Empty witness carrier {keys[0]}")
    return n


def _rows(items, dims):
    result = set()
    for row in items:
        if len(row) != len(dims):
            raise ValueError(f"Expected {len(dims)} indices per row")
        result.add(tuple(_index(i, n) for i, n in zip(row, dims)))
    return result


def _dense(values, dims):
    if not dims:
        yield (), values
        return
    if not isinstance(values, (list, tuple)) or len(values) != dims[0]:
        raise ValueError(f"Expected a dense table with dimensions {dims}")
    for i, child in enumerate(values):
        for rest, value in _dense(child, dims[1:]):
            yield (i, *rest), value


def _has_boolean_cells(values):
    leaf = values
    while isinstance(leaf, (list, tuple)) and leaf:
        leaf = leaf[0]
    return isinstance(leaf, bool)


def _relation(values, *dims):
    if _has_boolean_cells(values):
        rows = set()
        for row, flag in _dense(values, dims):
            if type(flag) is not bool:
                raise ValueError("Mixed Boolean and index table")
            if flag:
                rows.add(row)
        return rows
    if len(dims) == 1:
        values = [(v,) for v in values]
    return _rows(values, dims)


def _table(name, dims, entries, result="Bool", default="false"):
    names = "x y z w".split()[: len(dims)]
    args = " ".join(f"({x} : Fin {n})" for x, n in zip(names, dims))
    if not entries:
        args = " ".join(f"(_ : Fin {n})" for n in dims)
        return f"def {name} {args} : {result} := {default}"
    body = [
        f"def {name} {args} : {result} :=",
        "  match " + ", ".join(f"{x}.val" for x in names) + " with",
    ]
    for row, val in sorted(entries.items()):
        body.append("  | " + ", ".join(map(str, row)) + f" => {val}")
    body.append("  | " + ", ".join("_" for _ in dims) + f" => {default}")
    return "\n".join(body)


def _bits(name, dims, rows, *, prop=True):
    label = name + "Bit" if prop else name
    src = _table(label, dims, dict.fromkeys(rows, "true"))
    if prop:
        args = " ".join("x y z w".split()[: len(dims)])
        src += f"\ndef {name} {args} := {label} {args} = true"
    return src


def _each(n):
    """Dependent elimination by recursion on the underlying natural."""
    args = " ".join(f"(h{i} : p {_fin(i, n)})" for i in range(n))
    lines = [
        f"theorem each{n} {{p : Fin {n} → Prop}} {args} (x : Fin {n}) : p x :=",
        "  go x.val x.isLt",
        "where",
        f"  go : (k : Nat) → (h : k < {n}) → p (Fin.mk k h)",
    ]
    lines.extend(f"    | {i}, _ => h{i}" for i in range(n))
    h = "h"
    for _ in range(n):
        h = f"(Nat.lt_of_succ_lt_succ {h})"
    lines.append(f"    | k+{n}, h => False.elim (Nat.not_lt_zero k {h})")
    return "\n".join(lines)


def _forall(dims, leaf):
    return " <;> ".join([f"refine each{n} " + " ".join(["?_"] * n) for n in dims] + [leaf])


def _closed(n, rel, pred):
    table = _forall(
        (n, n),
        "intro hp hr <;> first | rfl | exact (bool_clash hp).elim | exact (bool_clash hr).elim",
    )
    return f"""theorem heldClosed : {_MODAL}.Closed {rel} {pred} := by
  have keep : ∀ x y, {pred} x → {rel} x y → {pred} y := by
    {table}
  exact fun x hx y hxy => keep x y hx hxy"""


def _select(rows, message):
    try:
        return next(iter(rows))
    except StopIteration:
        raise ValueError(message) from None


def _modal(data):
    n = _carrier(data, "n", "n_states")
    pred = _relation(_get(data, "P", "predicate"), n)
    mode = data.get("mode")
    src = [_bits("P", (n,), pred)]
    if mode == "quotient_blindness":
        if "obs" in data:
            obs = [value for _, value in _dense(data["obs"], (n,))]
            if "n_obs" in data:
                n_obs = _carrier(data, "n_obs")
                obs = [_index(v, n_obs) for v in obs]
            agree = {(i, j) for i, j in product(range(n), repeat=2) if same_ir(obs[i], obs[j])}
            if "Agree" in data and _relation(data["Agree"], n, n) != agree:
                raise ValueError("Agree differs from the observation fibers")
        else:
            agree = _relation(_get(data, "Agree", "R"), n, n)
        cert = _relation(_get(data, "C", "cert"), n)
        a, b = (_index(data[k], n) for k in ("u1", "u2"))
        src += [
            _bits("Agree", (n, n), agree),
            _bits("C", (n,), cert),
            _each(n),
            _closed(n, "Agree", "C"),
            f"def u1 := {_fin(a, n)}",
            f"def u2 := {_fin(b, n)}",
        ]
        sig = f"Agree u1 u2 ∧ P u1 ∧ ¬ P u2 ∧ {_MODAL}.Closed Agree C ∧ ¬ (∀ u, C u ↔ P u)"
        proof = """by
  refine ⟨rfl, rfl, bool_clash, heldClosed, ?_⟩
  intro h
  exact bool_clash ((h u2).mp (heldClosed u1 ((h u1).mpr rfl) u2 rfl))"""
    else:
        rel = _relation(_get(data, "R", "edges", "relation"), n, n)
        src.append(_bits("R", (n, n), rel))
        if mode == "g19_cutoff" or data.get("full_cutoff") is True:
            src += [_each(n), _closed(n, "R", "P")]
            sig = (
                f"(∀ x, ¬ R x x) ∧ (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → ¬ R y x) ∧ "
                f"{_MODAL}.Closed R P ∧ (∃ x, P x) ∧ ¬ (∀ x, P x)"
            )
            yes = _select(sorted(pred), "Empty P")[0]
            no = _select((i for i in range(n) if (i,) not in pred), "Universal P")
            successors = [
                _select((y for x, y in sorted(rel) if x == i), "Nonserial R") for i in range(n)
            ]
            serial = " ".join(f"⟨{_fin(j, n)}, rfl⟩" for j in successors)
            irrefl = _forall([n], "exact bool_clash")
            asymm = _forall([n, n], "intro h t <;> first | exact bool_clash h | exact bool_clash t")
            proof = f"""by
  refine ⟨?_, ?_, ?_, heldClosed, ⟨{_fin(yes, n)}, rfl⟩, fun h => bool_clash (h {_fin(no, n)})⟩
  · {irrefl}
  · exact each{n} {serial}
  · {asymm}"""
        else:
            named = [_get(data, "edge")] if "edge" in data else []
            for x, y in (("x", "y"), ("s", "t")):
                if x in data or y in data:
                    named.append((_get(data, x), _get(data, y)))
            if named:
                supplied = _rows(named, (n, n))
                if len(supplied) != 1:
                    raise ValueError("Conflicting crossing edges")
                (edge,) = supplied
            else:
                edge = _select(
                    ((i, j) for i, j in sorted(rel) if (i,) in pred and (j,) not in pred),
                    "No edge leaves P",
                )
            i, j = edge
            sig = f"¬ {_MODAL}.Closed R P"
            proof = f"fun h => bool_clash (h {_fin(i, n)} rfl {_fin(j, n)} rfl)"
    return [_MODAL], src, sig, proof


def _ranking(data):
    n = _carrier(data, "n", "n_states")
    m = _carrier(data, "n_contexts", "nc", "n_c")
    live = _relation(_get(data, "live"), m, n)
    src = [_bits("live", (m, n), live)]
    sig = "¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)"
    order = "le leTotal"
    binder = ""
    if "le" in data:
        rel = _relation(data["le"], n, n)
        if "J" in data:
            ranks = [_index(v, n) for _, v in _dense(data["J"], (n,))]
            if rel != {(i, j) for i, j in product(range(n), repeat=2) if ranks[i] <= ranks[j]}:
                raise ValueError("Comparison table differs from J")
        src += [_bits("le", (n, n), rel), _each(n)]
        total = _forall([n, n], "first | exact Or.inl rfl | exact Or.inr rfl")
        src.append(f"theorem leTotal : ∀ x y, le x y ∨ le y x := by\n  {total}")
    else:
        src.append("""
theorem nat_le_total : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, _ => .inl (Nat.zero_le _)
  | _+1, 0 => .inr (Nat.zero_le _)
  | a+1, b+1 => (nat_le_total a b).elim
      (fun h => .inl (Nat.succ_le_succ h)) (fun h => .inr (Nat.succ_le_succ h))""")
        if "J" in data or "ranks" in data:
            table = {row: _fin(v, n) for row, v in _dense(_get(data, "J", "ranks"), (n,))}
            src += [
                _table("J", (n,), table, f"Fin {n}", _fin(0, n)),
                "def le x y := (J x).val ≤ (J y).val",
                "theorem leTotal : ∀ x y, le x y ∨ le y x := fun x y => nat_le_total (J x).val (J y).val",
            ]
        else:
            binder = "fun J => "
            sig = f"∀ J : Fin {n} → Fin {n}, " + sig.replace("le x y", "(J x).val ≤ (J y).val")
            order = (
                "(fun x y => (J x).val ≤ (J y).val) (fun x y => nat_le_total (J x).val (J y).val)"
            )
    args = " ".join(f"({k} := {_fin(data[k], dim)})" for k, dim in zip("cdab", (m, m, n, n)))
    proof = f"{binder}Becoming.Kernel.Enriched.total_refutes_crossed_relations live {order} {args} rfl bool_clash rfl bool_clash"
    return ["Becoming.Kernel.Enriched"], src, sig, proof


def _clocks(data):
    keys = ("detect", "switch", "deplete", "lockout", "self_blind")
    values = data.get("clocks", data.get("C", data))
    if isinstance(values, Mapping):
        values = [_get(values, "tau_" + k, "τ_" + k, k) for k in keys]
    if len(values) != len(keys):
        raise ValueError("Expected five clocks")
    scale = _nat(data.get("scale_factor", 1), "scale_factor")
    if not scale:
        raise ValueError("Clock scale must be positive")
    times = []
    for k, v in zip(keys, values):
        scaled = to_nonneg_frac(v, k) * scale
        if scaled.denominator != 1:
            raise ValueError(f"Scaled clock {k!r} is not integral: {scaled}")
        times.append(_nat(int(scaled.numerator), k))
    if "nat_clocks" in data and times != [_nat(v, "nat_clocks") for v in data["nat_clocks"]]:
        raise ValueError("Clock values differ from their scaled naturals")
    src = [f"open {_CAPTURE}", "def C : CompetingClocks := ⟨" + ", ".join(map(str, times)) + "⟩"]
    sig = "¬ ∃ π : CausalPolicy, EscapesEveryDisturbance C π"
    proof = """fun h => nat_lt_contradiction
  (nat_le_of_ble (a := min C.τ_deplete (min C.τ_lockout C.τ_self_blind))
    (b := C.τ_detect + C.τ_switch) rfl) ((reflective_competing_clocks_iff C).mp h)"""
    return [_OPEN], src, sig, proof


def _firewall(data):
    nd, nv = _carrier(data, "nd", "n_d"), _carrier(data, "nv", "n_v")
    law = _relation(_get(data, "law"), nd, nv)
    unary = data.get("target_arity") == 1 or str(data.get("theorem", "")).endswith("cannot_entail")
    raw_target = _get(data, "Target", "target")
    if unary:
        if isinstance(raw_target, (list, tuple)) and raw_target and isinstance(raw_target[0], (list, tuple)):
            d_idx = _index(data["d"], nd)
            target = _relation(raw_target[d_idx], nv)
        else:
            target = _relation(raw_target, nv)
        src = [
            f"abbrev D := Fin {nd}\nabbrev V := Fin {nv}",
            _bits("law", (nd, nv), law),
            _bits("Target", (nv,), target),
            *(_each(n) for n in sorted({nd, nv})),
        ]
        independent = _forall([nd, nv, nv], "intro h <;> first | rfl | exact (bool_clash h).elim")
        src.append(f"theorem independent : {_MODAL}.ParamIndep law := by\n  {independent}")
        for k, n in (("d", nd), ("v", nv), ("v0", nv)):
            src.append(f"def {k} := {_fin(data[k], n)}")
        sig = "¬ (∀ x y, law x y → Target y)"
        proof = f"""{_MODAL}.ParamIndep.cannot_entail independent
  (show law d v from rfl) (show ¬ Target v0 from bool_clash)"""
        return [_MODAL], src, sig, proof
    target = _relation(raw_target, nd, nv)
    src = [
        f"abbrev D := Fin {nd}\nabbrev V := Fin {nv}",
        _bits("law", (nd, nv), law),
        _bits("Target", (nd, nv), target),
        *(_each(n) for n in sorted({nd, nv})),
    ]
    independent = _forall([nd, nv, nv], "intro h <;> first | rfl | exact (bool_clash h).elim")
    src.append(f"theorem independent : {_MODAL}.ParamIndep law := by\n  {independent}")
    for k, n in (("d", nd), ("v", nv), ("v0", nv)):
        src.append(f"def {k} := {_fin(data[k], n)}")
    sig = "¬ (∀ x y, law x y → Target x y)"
    proof = f"""{_MODAL}.ParamIndep.cannot_entail_dep independent
  (show law d v from rfl) (show ¬ Target d v0 from bool_clash)"""
    return [_MODAL], src, sig, proof


def _future(data):
    n = _carrier(data, "n", "n_states")
    na = _carrier(data, "n_actions", "n_a", "na")
    edges = _relation(_get(data, "steps", "step", "transitions"), n, na, n)
    trap = _relation(_get(data, "trap", "trap_states", "Trap"), n)
    for key in ("trap_states", "Trap"):
        if key in data and _relation(data[key], n) != trap:
            raise ValueError("Conflicting trap predicates")
    family = [_relation(t, n) for t in _get(data, "targets")]
    if "g" in data and "target_index" not in data:
        index = family.index(_relation(data["g"], n))
    else:
        index = _index(data.get("target_index", 0), len(family))
    goal = family[index]
    if "g" in data and _relation(data["g"], n) != goal:
        raise ValueError("Target differs from the selected family member")
    start = _index(_get(data, "s0"), n)
    end = _index(_get(data, "s_trap"), n)
    if any(k in data for k in ("path_states", "prefix_states", "states")):
        states = [_index(i, n) for i in _get(data, "path_states", "prefix_states", "states")]
        actions = [
            _index(i, na) for i in _get(data, "path_actions", "prefix_actions", "actions", "u")
        ]
    else:
        states, actions = [start], []
        for s, a, t in _get(data, "u", "trace"):
            s, a, t = _index(s, n), _index(a, na), _index(t, n)
            if s != states[-1]:
                raise ValueError("Discontinuous labeled trace")
            states.append(t)
            actions.append(a)
    for path in (data.get("lasso") or {}).values():
        _rows(path, (n, na, n))
    if not states or states[0] != start or states[-1] != end or len(states) != len(actions) + 1:
        raise ValueError("Trace endpoints or length differ from the labeled prefix")
    if any((s,) in trap and (t,) not in trap for s, _, t in edges):
        raise PrcCompileError(TAMPER_TRAP_ESCAPE, "A process step leaves the trap")
    src = [
        f"open Generative {_MODAL}",
        _bits("stepBit", (n, na, n), edges, prop=False),
        f"def proc : Process (Fin {n}) (Fin {na}) := ⟨fun s a t => stepBit s a t = true⟩",
        _bits("trap", (n,), trap, prop=False),
        _bits("g", (n,), goal, prop=False),
        f"def s0 := {_fin(start, n)}",
        f"def s_trap := {_fin(end, n)}",
        f"def u : List (Fin {na}) := [" + ", ".join(_fin(a, na) for a in actions) + "]",
    ]
    predicates = []
    for j, members in enumerate(family):
        name = f"target{j}"
        src.append(_bits(name, (n,), members))
        predicates.append(name)
    src += [
        f"def targetList : List (Fin {n} → Prop) := [" + ", ".join(predicates) + "]",
        f"def targets (q : Fin {n} → Prop) : Prop := q ∈ targetList",
    ]
    trace = "Trace.nil s_trap"
    for mid in reversed(states[1:]):
        trace = f"Trace.cons (m := {_fin(mid, n)}) rfl ({trace})"
    member = "List.Mem.head _"
    for _ in range(index):
        member = f"List.Mem.tail _ ({member})"
    src.extend(_each(k) for k in sorted({n, na}))
    inv = _forall(
        [n, na, n],
        "intro hs ht <;> first | rfl | exact (bool_clash hs).elim | exact (bool_clash ht).elim",
    )
    disjoint = _forall([n], "intro h <;> first | rfl | exact (bool_clash h).elim")
    closed = "Closed (procStepRel proc) (fun s => trap s = true)"
    sig = (
        f"Trace proc s0 u s_trap ∧ (fun s => g s = true) ∈ targetList ∧ trap s_trap = true ∧ "
        f"(∀ s, trap s = true → g s = false) ∧ {closed} ∧ ¬ {_CAPTURE}.OpenFuture proc targets s0"
    )
    proof = f"""by
  have ht : Trace proc s0 u s_trap := {trace}
  have hm : (fun s => g s = true) ∈ targetList := {member}
  have disj : ∀ s, trap s = true → g s = false := by
    {disjoint}
  have inv : Becoming.Invariant proc (fun s => trap s = true) := by
    {inv}
  refine ⟨ht, hm, rfl, disj, closed_iff_process_invariant.mpr inv, ?_⟩
  intro h
  obtain ⟨t, ⟨_, path⟩, hg⟩ := h s_trap ⟨u, ht⟩ (fun s => g s = true) hm
  exact bool_clash ((disj t (Becoming.Invariant.trace inv path rfl)).symm.trans hg)"""
    return [_OPEN, _MODAL], src, sig, proof


def _component(data, j, lean_scale="natOrderedScale"):
    n = _carrier(data, "n", "n_states")
    u = _carrier(data, "n_inputs", "n_actions", "u")
    y = _carrier(data, "n_outputs", "y")
    edges = _relation(_get(data, "step", "steps", "transitions"), n, u, n)
    src = [_bits(f"step{j}", (n, u, n), edges)]
    for key, dims in (("storage", (n,)), ("draw", (u, y)), ("supply", (u, y)), ("out", (n, u))):
        cells = dict(_dense(_get(data, key), dims))
        if key == "out":
            table = {row: _fin(v, y) for row, v in cells.items()}
            src.append(_table(key + str(j), dims, table, f"Fin {y}", _fin(0, y)))
        else:
            table = {row: str(_nat(v, key)) for row, v in cells.items()}
            src.append(_table(key + str(j), dims, table, "Nat", "0"))
    if lean_scale == "natEqScale":
        check = _forall([n, u, n], "intro h <;> first | exact (bool_clash h).elim | rfl")
    else:
        check = _forall(
            [n, u, n], "intro h <;> first | exact (bool_clash h).elim | exact nat_le_of_ble rfl"
        )
    src.append(f"""def D{j} : DiscreteDissipative Nat {lean_scale} (Fin {n}) (Fin {u}) (Fin {y}) where
  step := step{j}
  out := out{j}
  storage := storage{j}
  inRate := draw{j}
  outRate := supply{j}
  dissipative := by
    {check}""")
    return n, u, src


def _coupled(data):
    sort = str(data.get("scale_sort", "natOrderedScale"))
    if sort not in {"natOrderedScale", "natEqScale", "exactRational"}:
        raise ValueError(f"Unsupported coupled-pair Lean scale sort {sort!r}")
    lean_scale = "natEqScale" if sort == "natEqScale" else "natOrderedScale"
    d1_raw = _get(data, "D1", "left")
    d2_raw = _get(data, "D2", "right")
    n1, u1, left = _component(d1_raw, 1, lean_scale=lean_scale)
    n2, u2, right = _component(d2_raw, 2, lean_scale=lean_scale)
    src = [f"open {_DISS}", *(_each(n) for n in sorted({n1, u1, n2, u2})), *left, *right]
    before, after, action = (_get(data, k) for k in ("before", "after", "action"))
    dims = (n1, n2, u1, u2)
    allowed = _get(data, "Allow", "allowed")
    if type(allowed) is bool:
        rows = product(*(range(k) for k in dims)) if allowed else ()
    elif _has_boolean_cells(allowed):
        rows = _relation(allowed, *dims)
    else:
        # Target B stores each admitted input as [state pair, input pair].
        rows = _rows(((*row[0], *row[1]) if len(row) == 2 else row for row in allowed), dims)
    src += [
        _bits("allowBit", dims, rows, prop=False),
        f"def Allow (p : Fin {n1} × Fin {n2}) (a : Fin {u1} × Fin {u2}) : Prop :=\n"
        "  allowBit p.1 p.2 a.1 a.2 = true",
    ]
    weights = [
        to_nonneg_frac(v, "weight") for v in data.get("weights", data.get("nat_weights", (1, 1)))
    ]
    factor = lcm(*(v.denominator for v in weights))
    if factor != 1 and not {"R", "bound_R", "scale_factor", "nat_weights"} <= data.keys():
        raise ValueError("Fractional weights require a scaled natural bound and weights")
    scaled_weights = []
    for v in weights:
        scaled = v * factor
        if scaled.denominator != 1:
            raise ValueError(f"Scaled weight is not integral: {scaled}")
        scaled_weights.append(_nat(int(scaled.numerator), "weight"))
    w1, w2 = scaled_weights
    if "nat_weights" in data and [w1, w2] != [_nat(v, "weight") for v in data["nat_weights"]]:
        raise ValueError("Weights differ from their scaled naturals")
    for name, values, sizes in (
        ("p0", before, (n1, n2)),
        ("p1", after, (n1, n2)),
        ("act", action, (u1, u2)),
    ):
        x, y = values
        src.append(f"def {name} := ({_fin(x, sizes[0])}, {_fin(y, sizes[1])})")
    bound = _nat(_get(data, "R", "bound_R"), "R")
    if "bound_R" in data and "R" in data:
        scale = _nat(data.get("scale_factor", 1), "scale_factor")
        if not scale or to_nonneg_frac(data["bound_R"], "bound_R") * scale != bound:
            raise ValueError("Bound differs from its scaled natural")
    if lean_scale == "natEqScale":
        x0, y0 = (_index(before[0], n1), _index(before[1], n2))
        x1, y1 = (_index(after[0], n1), _index(after[1], n2))
        s_before = w1 * _nat(d1_raw["storage"][x0], "storage") + w2 * _nat(d2_raw["storage"][y0], "storage")
        s_after = w1 * _nat(d1_raw["storage"][x1], "storage") + w2 * _nat(d2_raw["storage"][y1], "storage")
        if s_before != bound:
            raise ValueError("natEqScale initial storage differs from R")
        if s_after == bound:
            raise ValueError("natEqScale post-step storage equals R; cannot emit leak refutation")
        if (w1, w2) == (1, 1):
            pair = "(pairNetwork D1 D2).pooled natEqScale_interchange"
        else:
            src.append(
                "def natEqWeight (w : Nat) : Weight natEqScale where\n"
                "  map := fun a => w * a\n"
                "  mono := fun h => congrArg (w * ·) h\n"
                "  map_add := fun a b => Nat.mul_add w a b"
            )
            pair = (
                f"(pairNetwork (D1.weighted (natEqWeight {w1})) "
                f"(D2.weighted (natEqWeight {w2}))).pooled natEqScale_interchange"
            )
        sig = (
            f"¬ {_MODAL}.Closed (({pair}).allowedStepRel Allow) "
            f"(fun p => natEqScale.le (({pair}).storage p) {bound})"
        )
        eq_term = f"(show {s_after} = {bound} from h p0 eq_before p1 step)"
        proof = f"""by
  intro h
  have step : ({pair}).allowedStepRel Allow p0 p1 := ⟨act, rfl, rfl, rfl⟩
  have eq_before : natEqScale.le (({pair}).storage p0) {bound} := rfl
  exact {_nat_neq_proof(s_after, bound, eq_term)}"""
        return [_DISS], src, sig, proof
    pair = "coupledPair D1 D2" if (w1, w2) == (1, 1) else f"weightedCoupledPair {w1} {w2} D1 D2"
    sig = (
        f"¬ {_MODAL}.Closed (({pair}).allowedStepRel Allow) (fun p => ({pair}).storage p ≤ {bound})"
    )
    proof = f"""by
  intro h
  have step : ({pair}).allowedStepRel Allow p0 p1 := ⟨act, rfl, rfl, rfl⟩
  have low : ({pair}).storage p0 ≤ {bound} := nat_le_of_ble rfl
  exact nat_lt_contradiction (h p0 low p1 step)
    (nat_le_of_ble (a := {bound} + 1) (b := ({pair}).storage p1) rfl)"""
    return [_DISS], src, sig, proof


def _nat_neq_proof(a: int, b: int, eq_var: str = "h") -> str:
    if a == b:
        raise ValueError("Scale equality holds; cannot emit refutation")
    small = min(a, b)
    if small <= 64:
        term = eq_var
        for _ in range(small):
            term = f"(Nat.succ.inj {term})"
        return f"Nat.noConfusion {term}"
    if a < b:
        return (
            f"nat_lt_contradiction (Eq.subst (motive := fun x => x ≤ {a}) {eq_var} (Nat.le_refl {a})) "
            f"(nat_le_of_ble (a := {a} + 1) (b := {b}) rfl)"
        )
    return (
        f"nat_lt_contradiction (Eq.subst (motive := fun x => x ≤ {b}) {eq_var}.symm (Nat.le_refl {b})) "
        f"(nat_le_of_ble (a := {b} + 1) (b := {a}) rfl)"
    )


def _scale(data):
    sort = str(data.get("scale_sort", "natOrderedScale"))
    if sort not in {"natOrderedScale", "natEqScale", "exactRational"}:
        raise ValueError(f"Unsupported Lean scale sort {sort!r}")
    op_map = {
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
    raw_op = str(data.get("op", "le"))
    if raw_op not in op_map:
        raise ValueError(f"Unsupported scale comparison {raw_op!r}")
    op = op_map[raw_op]
    left_raw = _get(data, "left")
    right_raw = _get(data, "right")
    if op in {"ge", "gt"}:
        left_raw, right_raw = right_raw, left_raw
        op = "le" if op == "ge" else "lt"
    if sort in {"natOrderedScale", "natEqScale"}:
        a = _nat(left_raw, "left")
        b = _nat(right_raw, "right")
        if "nat_left" in data and _nat(data["nat_left"], "nat_left") != a:
            raise ValueError("Scale left operand differs from nat_left")
        if "nat_right" in data and _nat(data["nat_right"], "nat_right") != b:
            raise ValueError("Scale right operand differs from nat_right")
    else:
        lf = to_exact_fraction(left_raw, "left")
        rf = to_exact_fraction(right_raw, "right")
        factor = _nat(data.get("scale_factor", lcm(lf.denominator, rf.denominator)), "scale_factor")
        if not factor:
            raise ValueError("Scale factor must be positive")
        sl, sr = lf * factor, rf * factor
        if sl.denominator != 1 or sr.denominator != 1:
            raise ValueError("Scaled rational operands must be integral")
        nl, nr = int(sl.numerator), int(sr.numerator)
        offset = _nat(data.get("offset", max(0, -min(nl, nr))), "offset")
        a, b = nl + offset, nr + offset
        if a < 0 or b < 0:
            raise ValueError("Offset scaled operands must be non-negative")
        if "nat_left" in data and _nat(data["nat_left"], "nat_left") != a:
            raise ValueError("Scaled left operand differs from nat_left")
        if "nat_right" in data and _nat(data["nat_right"], "nat_right") != b:
            raise ValueError("Scaled right operand differs from nat_right")
    lean_scale = "natEqScale" if sort == "natEqScale" else "natOrderedScale"
    if op == "le":
        if lean_scale == "natOrderedScale":
            if a <= b:
                raise ValueError("Scale inequality holds; cannot emit refutation")
            sig = f"¬ natOrderedScale.le {a} {b}"
            proof = f"fun h => nat_lt_contradiction h (nat_le_of_ble (a := {b} + 1) (b := {a}) rfl)"
        else:
            sig = f"¬ natEqScale.le {a} {b}"
            proof = f"fun h => {_nat_neq_proof(a, b, 'h')}"
    elif op == "lt":
        if sort == "natEqScale":
            sig = f"¬ (natEqScale.le {a} {b} ∧ ¬ natEqScale.le {b} {a})"
            proof = "fun h => h.2 h.1.symm" if a == b else f"fun h => {_nat_neq_proof(a, b, 'h.1')}"
        else:
            if a < b:
                raise ValueError("Strict scale inequality holds; cannot emit refutation")
            sig = f"¬ ({a} < {b})"
            proof = f"fun h => nat_lt_contradiction (nat_le_of_ble (a := {b}) (b := {a}) rfl) h"
    else:
        sig = f"¬ ({a} = {b})"
        proof = f"fun h => {_nat_neq_proof(a, b, 'h')}"
    return [_DISS], [f"open {_DISS}"], sig, proof


_TEMPLATES = {
    "modal_closed_refutation": _modal,
    "anti_ranking_refutation": _ranking,
    "open_future_trap_refutation": _future,
    "coupled_pair_leak_refutation": _coupled,
    "competing_clocks_refutation": _clocks,
    "firewall2_cannot_entail": _firewall,
    "scale_refutation": _scale,
}


def build_fin_witness_lean(
    template_kind: str, witness_data: Mapping[str, Any], thm_name: str = "witness_thm"
) -> tuple[str, str]:
    """Return a standalone Lean module and its expected proposition."""
    if not _NAME.fullmatch(thm_name) or _FORBIDDEN.search(thm_name):
        raise ValueError("Invalid Lean theorem name")
    if template_kind not in _TEMPLATES:
        raise ValueError(f"Unknown Lean template {template_kind!r}")
    imports, declarations, signature, proof = _TEMPLATES[template_kind](witness_data)
    header = "\n".join("import " + mod for mod in imports)
    source = "\n\n".join(
        [header, _ARITH.strip(), *declarations, f"theorem {thm_name} : {signature} := {proof}"]
    )
    return source + "\n", signature


_WITNESS_CACHE_LOCK = threading.Lock()
_WITNESS_CACHE: dict[str, dict[str, Any]] = {}
_WITNESS_CACHE_MAX = 2048


def _lean_jobs() -> str:
    raw = os.environ.get("DAOLI_LEAN_WITNESS_JOBS", "1")
    stripped = raw.strip() if isinstance(raw, str) else ""
    return stripped or "1"


def _load_check_becoming(root: Path):
    path = (
        Path(root).resolve()
        / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py"
    )
    if not path.is_file():
        return None
    mod_name = "_daoli_check_becoming"
    cached = sys.modules.get(mod_name)
    if cached is not None:
        cached_file = getattr(cached, "__file__", None)
        if cached_file is None or Path(cached_file).resolve() == path:
            return cached
    spec = importlib.util.spec_from_file_location(mod_name, path)
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(mod_name, None)
        return None
    return mod


def _lean_slot_context(root: Path):
    mod = _load_check_becoming(root)
    slot_fn = getattr(mod, "lean_slot", None) if mod is not None else None
    if callable(slot_fn):
        try:
            return slot_fn()
        except Exception:
            return contextlib.nullcontext()
    return contextlib.nullcontext()


def _binary_fingerprint(binary: str) -> tuple[str, int, int]:
    bin_path = Path(binary)
    try:
        resolved = str(bin_path.resolve())
        st = bin_path.stat()
        return resolved, st.st_mtime_ns, st.st_size
    except OSError:
        return str(bin_path), -1, -1


def _olean_fingerprint(lean_path: str) -> str:
    hasher = hashlib.sha256()
    seen_dirs: set[str] = set()
    entries: list[tuple[str, int, int]] = []
    for raw_dir in lean_path.split(os.pathsep):
        if not raw_dir or raw_dir in seen_dirs:
            continue
        seen_dirs.add(raw_dir)
        if not os.path.isdir(raw_dir):
            continue
        for dirpath, dirnames, filenames in os.walk(raw_dir):
            dirnames.sort()
            for fname in sorted(filenames):
                if not fname.endswith(".olean"):
                    continue
                full = os.path.join(dirpath, fname)
                try:
                    st = os.stat(full)
                    entries.append((full, st.st_mtime_ns, st.st_size))
                except OSError:
                    entries.append((full, -1, -1))
    entries.sort()
    for full, mtime_ns, size in entries:
        hasher.update(f"{full}|{mtime_ns}|{size}\n".encode("utf-8"))
    return hasher.hexdigest()


def _witness_cache_key(
    binary: str,
    lean_path: str,
    thm_name: str,
    expected_signature: str | None,
    lean_source: str,
) -> str:
    binary_resolved, binary_mtime_ns, binary_size = _binary_fingerprint(binary)
    olean_fp = _olean_fingerprint(lean_path)
    payload = json.dumps(
        [
            binary_resolved,
            binary_mtime_ns,
            binary_size,
            lean_path,
            olean_fp,
            thm_name,
            expected_signature,
            lean_source,
        ],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _cache_hmac_key(cache_dir: Path, *, create: bool) -> bytes | None:
    key_path = cache_dir / ".cache_hmac_key"
    try:
        if key_path.is_file():
            raw = key_path.read_bytes()
            if len(raw) == 32:
                return raw
            return None
        if not create:
            return None
        cache_dir.mkdir(parents=True, exist_ok=True)
        raw = secrets.token_bytes(32)
        fd = os.open(str(key_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        try:
            os.write(fd, raw)
        finally:
            os.close(fd)
        return raw
    except FileExistsError:
        try:
            raw = key_path.read_bytes()
            return raw if len(raw) == 32 else None
        except OSError:
            return None
    except OSError:
        return None


def _cache_entry_mac(auth_key: bytes, cache_key: str, report: Mapping[str, Any]) -> str:
    body = json.dumps(
        {"key": cache_key, "report": report},
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hmac.new(auth_key, body, hashlib.sha256).hexdigest()


def _is_valid_cached_report(report: Any) -> bool:
    if not isinstance(report, dict):
        return False
    required = {
        "verified",
        "verdict",
        "exit_code",
        "axioms",
        "checked_signature",
        "expected_signature",
        "error",
    }
    if not required.issubset(report.keys()):
        return False
    return (
        isinstance(report["verified"], bool)
        and isinstance(report["verdict"], str)
        and type(report["exit_code"]) is int
        and isinstance(report["axioms"], list)
        and all(isinstance(x, str) for x in report["axioms"])
        and isinstance(report["checked_signature"], str)
        and isinstance(report["expected_signature"], str)
        and (report["error"] is None or isinstance(report["error"], str))
    )


def _lookup_witness_cache(cache_key: str, disk_path: Path) -> dict[str, Any] | None:
    with _WITNESS_CACHE_LOCK:
        hit = _WITNESS_CACHE.get(cache_key)
        if hit is not None:
            return copy.deepcopy(hit)
    if disk_path.is_file():
        auth_key = _cache_hmac_key(disk_path.parent, create=False)
        try:
            payload = json.loads(disk_path.read_text(encoding="utf-8"))
        except (OSError, ValueError, TypeError):
            payload = None
        if (
            auth_key is not None
            and isinstance(payload, dict)
            and payload.get("key") == cache_key
            and isinstance(payload.get("mac"), str)
            and _is_valid_cached_report(payload.get("report"))
            and hmac.compare_digest(payload["mac"], _cache_entry_mac(auth_key, cache_key, payload["report"]))
        ):
            cached = copy.deepcopy(payload["report"])
            with _WITNESS_CACHE_LOCK:
                if len(_WITNESS_CACHE) >= _WITNESS_CACHE_MAX and cache_key not in _WITNESS_CACHE:
                    _WITNESS_CACHE.pop(next(iter(_WITNESS_CACHE)))
                _WITNESS_CACHE[cache_key] = copy.deepcopy(cached)
            return cached
    return None


def _store_witness_cache(cache_key: str, disk_path: Path, report: dict[str, Any]) -> None:
    snapshot = copy.deepcopy(report)
    with _WITNESS_CACHE_LOCK:
        if len(_WITNESS_CACHE) >= _WITNESS_CACHE_MAX and cache_key not in _WITNESS_CACHE:
            _WITNESS_CACHE.pop(next(iter(_WITNESS_CACHE)))
        _WITNESS_CACHE[cache_key] = snapshot
    tmp_path = disk_path.with_name(f".{cache_key}.{os.getpid()}.{threading.get_ident()}.tmp")
    try:
        disk_path.parent.mkdir(parents=True, exist_ok=True)
        auth_key = _cache_hmac_key(disk_path.parent, create=True)
        if auth_key is None:
            return
        mac = _cache_entry_mac(auth_key, cache_key, snapshot)
        tmp_path.write_text(
            json.dumps(
                {"key": cache_key, "report": snapshot, "mac": mac},
                ensure_ascii=False,
                separators=(",", ":"),
                sort_keys=True,
            ),
            encoding="utf-8",
        )
        os.replace(tmp_path, disk_path)
    except OSError:
        try:
            if tmp_path.exists():
                tmp_path.unlink()
        except OSError:
            pass


@lru_cache(maxsize=8)
def _toolchain(root):
    project = root / "experiments/integrated-correction/general-framework/generative-basis/lean"
    cmd = [
        "lake",
        "+leanprover/lean4:v4.30.0-rc2",
        "env",
        "sh",
        "-c",
        'printf "%s\\n%s" "$(which lean)" "$LEAN_PATH"',
    ]
    result = subprocess.run(
        cmd, cwd=project, capture_output=True, text=True, timeout=60, check=True
    )
    binary, path = result.stdout.strip().split("\n")
    if not Path(binary).is_absolute() or not path:
        raise ValueError("Lake returned an incomplete compiler environment")
    return binary, path


def verify_lean_witness_source(
    lean_source: str,
    thm_name: str = "witness_thm",
    expected_signature: str | None = None,
    *,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Check compilation, the named axiom report, and the optional independent type."""
    report = dict(
        verified=False,
        verdict="LEAN_VERIFICATION_FAILED",
        exit_code=1,
        axioms=[],
        checked_signature="",
        expected_signature=expected_signature if isinstance(expected_signature, str) else "",
        error=None,
    )

    def fail(message, verdict="LEAN_VERIFICATION_FAILED"):
        report.update(error=message, verdict=verdict, exit_code=verdict_exit_code(verdict))
        return report

    if not isinstance(lean_source, str):
        return fail("Lean source must be a string")
    if expected_signature is not None and not isinstance(expected_signature, str):
        return fail("Invalid expected type", "TYPE_ORACLE_MISMATCH")
    if not isinstance(thm_name, str) or not _NAME.fullmatch(thm_name):
        return fail("Invalid Lean theorem name")
    forbidden = _FORBIDDEN.search(lean_source)
    if forbidden:
        return fail(f"Forbidden Lean token: {forbidden.group()}")
    _, import_err = extract_lean_imports(lean_source, _ALLOWED_WITNESS_IMPORTS)
    if import_err:
        return fail(import_err)
    expected = " ".join((expected_signature or "").split())
    if expected.startswith(thm_name + " : "):
        expected = expected[len(thm_name) + 3 :]
    if expected_signature is not None and (
        not expected
        or _FORBIDDEN.search(expected)
        or re.search(r"#|/-|--", expected)
    ):
        return fail("Invalid expected type", "TYPE_ORACLE_MISMATCH")
    check_line = lean_source.count("\n") + 2
    src = lean_source + f"\n#check @{thm_name}\n#print axioms {thm_name}\n"
    # Have Lean elaborate the independently supplied type in the same environment.
    # Comparing both printed types also preserves the names of transparent definitions.
    oracle = "PrcWitnessExpectedType"
    if expected_signature is not None:
        while oracle in lean_source:
            oracle += "_"
        src += f"theorem {oracle} : ({expected}) := @{thm_name}\n#check @{oracle}\n"
    cache_enabled = os.environ.get("DAOLI_LEAN_WITNESS_NO_CACHE") != "1"
    cache_key: str | None = None
    disk_path: Path | None = None
    try:
        root = (
            Path(repo_root).resolve()
            if repo_root is not None
            else Path(__file__).resolve().parents[3]
        )
        binary, path = _toolchain(root)
        if cache_enabled:
            cache_key = _witness_cache_key(binary, path, thm_name, expected_signature, lean_source)
            disk_path = root / "tmp" / ".cache" / "prc-lean-witness" / f"{cache_key}.json"
            cached = _lookup_witness_cache(cache_key, disk_path)
            if cached is not None:
                return cached
        with tempfile.TemporaryDirectory() as td:
            file = Path(td) / "Witness.lean"
            file.write_text(src, encoding="utf-8")
            with _lean_slot_context(root):
                run = subprocess.run(
                    [binary, "-j", _lean_jobs(), "-DwarningAsError=true", "--json", file.name],
                    cwd=td,
                    env={**os.environ, "LEAN_PATH": path},
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return fail(str(exc))

    def finish(result: dict[str, Any]) -> dict[str, Any]:
        if cache_enabled and cache_key is not None and disk_path is not None:
            _store_witness_cache(cache_key, disk_path, result)
        return result

    # Read only diagnostics at the positions of our commands. An earlier
    # check or print in the input cannot supply a missing compiler receipt.
    try:
        messages = [json.loads(line) for line in run.stdout.splitlines()]
        infos = {m["pos"]["line"]: m["data"] for m in messages if m["severity"] == "information"}
        errors = [m for m in messages if m["severity"] in {"error", "warning"}]
    except (ValueError, KeyError, TypeError):
        return finish(fail(run.stderr or run.stdout or "Unreadable compiler output"))
    actual = infos.get(check_line, "")
    prefix = thm_name + " :"
    if actual.startswith(prefix):
        report["checked_signature"] = " ".join(actual[len(prefix) :].split())
    receipt = infos.get(check_line + 1, "")
    leak = re.fullmatch(re.escape(f"'{thm_name}' depends on axioms: ") + r"\[([^\]]*)\]", receipt)
    if leak:
        report["axioms"] = [x.strip() for x in leak[1].split(",")]
    if errors or run.returncode or run.stderr.strip():
        verdict = "LEAN_VERIFICATION_FAILED"
        if (
            errors
            and expected_signature is not None
            and all(m["pos"]["line"] > check_line + 1 for m in errors)
        ):
            verdict = "TYPE_ORACLE_MISMATCH"
        detail = "\n".join(f"Line {m['pos']['line']}: {m['data']}" for m in errors)
        return finish(fail(detail or run.stderr or f"Lean exited with {run.returncode}", verdict))
    if leak:
        return finish(fail(receipt, "AXIOM_LEAK_DETECTED"))
    if not report["checked_signature"] or receipt != f"'{thm_name}' does not depend on any axioms":
        return finish(fail("Missing named compiler receipt"))
    if expected_signature is not None:
        oracle_prefix = oracle + " :"
        wanted = infos.get(check_line + 3, "")
        if not wanted.startswith(oracle_prefix) or report["checked_signature"] != " ".join(
            wanted[len(oracle_prefix) :].split()
        ):
            return finish(fail("Checked type differs from the expected type", "TYPE_ORACLE_MISMATCH"))
    report.update(verified=True, verdict=VERDICT_VERIFIED_WITNESS, exit_code=0)
    return finish(report)
