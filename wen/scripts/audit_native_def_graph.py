#!/usr/bin/env python3
"""Audit the native Wen (.wenz) definition dependency graph and formal/Dao Lean import DAG.

Pure Python 3.11+ standard library only; ZERO floating-point literals or float() calls;
ZERO bare ``assert`` statements (safe under ``python3 -B -O``); zero host-path leaks.

Modes:
  --write   Recompute live .wenz and formal/Dao/ audits and write
            wen/spec/native_def_graph_audit.json deterministically.
  --check   Verify wen/spec/native_def_graph_audit.json against live .wenz SHA-256
            hashes, formal/Dao/ file SHA-256 hashes, and live recomputed graph counts.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

SCHEMA_VERSION = "native-def-graph-audit-v1"

WENZ_FILES: tuple[str, ...] = (
    "wen/wen-native/00_c0_bootstrap.wenz",
    "wen/wen-native/01_c1_four_laws.wenz",
    "wen/wen-native/02_c2_emergence_and_genesis.wenz",
    "wen/wen-native/03_c3_compression_and_iso.wenz",
    "wen/wen-native/04_c4_complete_tree.wenz",
)

AUDIT_JSON_REL = "wen/spec/native_def_graph_audit.json"
NATIVE_PORT_LEDGER_REL = "wen/spec/native_port_ledger.json"

DAO_TARGET_PREFIXES: tuple[str, ...] = (
    "Dao.Core",
    "Dao.Analysis",
    "Dao.Learning",
    "Dao.Alignment",
)

IMPORT_LINE_RE = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)$")

ROLE_KIND_LABELS: dict[tuple[str, str], str] = {
    ("体", "透"): "归纳",
    ("体", "藏"): "归纳",
    ("体", "立"): "立",
    ("用", "透"): "定义",
    ("用", "藏"): "封藏",
    ("用", "立"): "立",
    ("律", "藏"): "律",
    ("律", "透"): "律",
    ("律", "立"): "立",
}

WENZ_DELIMS = frozenset("()[]:|\";@")


class WenzParseError(ValueError):
    """Raised on malformed .wenz input."""


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    pos: int


def tokenize_wenz(src: str) -> list[Token]:
    """Tokenize .wenz text while stripping `;` line comments and decoding string literals."""
    tokens: list[Token] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
            continue
        if c == ";":
            nl = src.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
            continue
        if c in "()[]|@":
            tokens.append((Token(c, c, i)))
            i += 1
            continue
        if c == ":":
            if i + 1 < n and src[i + 1] == "=":
                tokens.append(Token(":=", ":=", i))
                i += 2
            else:
                tokens.append(Token(":", ":", i))
                i += 1
            continue
        if c == '"':
            j = i + 1
            buf: list[str] = []
            closed = False
            while j < n:
                ch = src[j]
                if ch == "\\":
                    if j + 1 < n:
                        nxt = src[j + 1]
                        if nxt == "n":
                            buf.append("\n")
                        elif nxt == "t":
                            buf.append("\t")
                        else:
                            buf.append(nxt)
                        j += 2
                    else:
                        j += 1
                elif ch == '"':
                    closed = True
                    j += 1
                    break
                else:
                    buf.append(ch)
                    j += 1
            if not closed:
                raise WenzParseError(f"unterminated string literal at offset {i}")
            tokens.append(Token("STR", "".join(buf), i))
            i = j
            continue
        j = i
        while j < n and not (src[j].isspace() or src[j] in WENZ_DELIMS):
            j += 1
        tokens.append(Token("ATOM", src[i:j], i))
        i = j
    return tokens


@dataclass
class CtorAst:
    name: str
    en_name: str
    fields: list[tuple[str, Any]]
    ret: Any


@dataclass
class DeclAst:
    reach: str
    role: str
    body_kind: str
    kind_label: str
    name: str
    en_name: str
    rec_name: str | None
    rec_en_name: str | None
    univs: list[str]
    walls: list[str]
    params: list[tuple[str, Any]]
    ty: Any
    ctors: list[CtorAst]
    value: Any
    unit_id: str = ""
    file_rel: str = ""


@dataclass
class UnitAst:
    uid: str
    zh_label: str
    en_label: str
    stratum: str | None
    decls: list[DeclAst]
    file_rel: str = ""


class _WenzParser:
    """Recursive-descent parser matching crates/daoli-wen-skin/src/parser.rs."""

    def __init__(self, toks: list[Token]) -> None:
        self.toks = toks
        self.i = 0

    def peek(self, offset: int = 0) -> Token | None:
        idx = self.i + offset
        if idx < len(self.toks):
            return self.toks[idx]
        return None

    def bump(self) -> Token:
        if self.i >= len(self.toks):
            raise WenzParseError("unexpected end of .wenz input")
        tok = self.toks[self.i]
        self.i += 1
        return tok

    def expect(self, kind: str) -> Token:
        tok = self.bump()
        if tok.kind != kind:
            raise WenzParseError(f"expected {kind!r}, found {tok.kind!r} at offset {tok.pos}")
        return tok

    def atom(self) -> str:
        return self.expect("ATOM").value

    def dual(self) -> tuple[str, str]:
        first = self.atom()
        nxt = self.peek()
        if nxt is not None and nxt.kind == "|":
            self.bump()
            second = self.atom()
        else:
            second = first
        return first, second

    def level(self) -> Any:
        tok = self.bump()
        if tok.kind == "ATOM":
            return ("lvl", tok.value)
        if tok.kind == "(":
            op = self.atom()
            args: list[Any] = []
            while True:
                nxt = self.peek()
                if nxt is None:
                    raise WenzParseError("unterminated level expression")
                if nxt.kind == ")":
                    break
                args.append(self.level())
            self.expect(")")
            return ("lvl_op", op, args)
        raise WenzParseError(f"unexpected level token {tok.kind!r} at offset {tok.pos}")

    def binders(self) -> list[tuple[str, Any]]:
        self.expect("(")
        out: list[tuple[str, Any]] = []
        while True:
            nxt = self.peek()
            if nxt is None:
                raise WenzParseError("unterminated binder list")
            if nxt.kind == ")":
                break
            self.expect("[")
            bname = self.atom()
            self.expect(":")
            bty = self.term()
            self.expect("]")
            out.append((bname, bty))
        self.bump()
        return out

    def term(self) -> Any:
        tok = self.bump()
        if tok.kind == "ATOM":
            if tok.value == "理境":
                return ("Prop",)
            return ("Ident", tok.value)
        if tok.kind == "(":
            res = self.paren_term()
            self.expect(")")
            return res
        raise WenzParseError(f"unexpected term token {tok.kind!r} at offset {tok.pos}")

    def paren_term(self) -> Any:
        nxt = self.peek()
        if nxt is None:
            raise WenzParseError("unterminated parenthesized term")
        if nxt.kind == "@":
            self.bump()
            name = self.atom()
            lvls: list[Any] = []
            while True:
                cur = self.peek()
                if cur is None:
                    raise WenzParseError("unterminated @ instantiation")
                if cur.kind == ")":
                    break
                lvls.append(self.level())
            return ("Inst", name, lvls)
        if nxt.kind == "ATOM":
            kw = nxt.value
            if kw in ("型", "界"):
                self.bump()
                return ("Sort", kw, self.level())
            if kw == "箭":
                self.bump()
                items: list[Any] = []
                while True:
                    cur = self.peek()
                    if cur is None:
                        raise WenzParseError("unterminated arrow term")
                    if cur.kind == ")":
                        break
                    items.append(self.term())
                return ("Arrow", items)
            if kw in ("全", "函"):
                self.bump()
                bs = self.binders()
                body = self.term()
                return ("Bind", kw, bs, body)
            if kw in ("若", "令"):
                self.bump()
                self.expect("[")
                bname = self.atom()
                self.expect(":")
                bty = self.term()
                self.expect(":=")
                val = self.term()
                self.expect("]")
                body = self.term()
                return ("Let", bname, bty, val, body)
            if kw == "驻":
                self.bump()
                self.expect("[")
                bname = self.atom()
                self.expect(":")
                bty = self.term()
                self.expect("]")
                body = self.term()
                return ("Fix", bname, bty, body)
            if kw == "析":
                self.bump()
                scrut = self.term()
                self.expect(":")
                motive = self.term()
                arms: list[tuple[str, list[str], Any]] = []
                while True:
                    cur = self.peek()
                    if cur is None:
                        raise WenzParseError("unterminated match term")
                    if cur.kind == ")":
                        break
                    self.expect("[")
                    ctor = self.atom()
                    self.expect("(")
                    arm_binders: list[str] = []
                    while True:
                        ac = self.peek()
                        if ac is None:
                            raise WenzParseError("unterminated match arm binders")
                        if ac.kind == ")":
                            break
                        arm_binders.append(self.atom())
                    self.bump()
                    arrow_tok = self.atom()
                    if arrow_tok != "=>":
                        raise WenzParseError(f"expected '=>', found {arrow_tok!r}")
                    arm_body = self.term()
                    self.expect("]")
                    arms.append((ctor, arm_binders, arm_body))
                return ("Match", scrut, motive, arms)
        head = self.term()
        args: list[Any] = []
        while True:
            cur = self.peek()
            if cur is None:
                raise WenzParseError("unterminated application")
            if cur.kind == ")":
                break
            args.append(self.term())
        if not args:
            return head
        return ("App", head, args)

    def decl(self) -> DeclAst:
        self.expect("(")
        reach = self.atom()
        role = self.atom()
        body_kind = self.atom()
        if (role, body_kind) not in ROLE_KIND_LABELS:
            raise WenzParseError(f"unknown declaration role/body_kind ({role!r}, {body_kind!r})")
        kind_label = ROLE_KIND_LABELS[(role, body_kind)]
        name, en_name = self.dual()
        rec_name: str | None = None
        rec_en_name: str | None = None
        nxt = self.peek()
        if role == "体" and body_kind != "立" and nxt is not None and nxt.kind == "ATOM":
            rec_name, rec_en_name = self.dual()
        univs: list[str] = []
        if (nxt := self.peek()) is not None and nxt.kind == "[":
            self.bump()
            while True:
                cur = self.peek()
                if cur is None:
                    raise WenzParseError("unterminated universe binder list")
                if cur.kind == "]":
                    break
                univs.append(self.atom())
            self.bump()
        self.expect("(")
        walls: list[str] = []
        while True:
            cur = self.peek()
            if cur is None:
                raise WenzParseError("unterminated wall list")
            if cur.kind == ")":
                break
            walls.append(self.atom())
        self.bump()
        params = self.binders()
        self.expect(":")
        ty = self.term()
        ctors: list[CtorAst] = []
        value: Any = None
        if rec_name is not None:
            while True:
                p0 = self.peek(0)
                p1 = self.peek(1)
                if p0 is not None and p0.kind == "(" and p1 is not None and p1.value == "构":
                    self.bump()
                    self.bump()
                    cname, cen_name = self.dual()
                    fields = self.binders()
                    self.expect(":")
                    ret = self.term()
                    self.expect(")")
                    ctors.append(CtorAst(name=cname, en_name=cen_name, fields=fields, ret=ret))
                else:
                    break
        elif body_kind != "立":
            self.expect(":=")
            value = self.term()
        self.expect(")")
        return DeclAst(
            reach=reach,
            role=role,
            body_kind=body_kind,
            kind_label=kind_label,
            name=name,
            en_name=en_name,
            rec_name=rec_name,
            rec_en_name=rec_en_name,
            univs=univs,
            walls=walls,
            params=params,
            ty=ty,
            ctors=ctors,
            value=value,
        )

    def unit(self) -> UnitAst:
        self.expect("(")
        kw = self.atom()
        if kw != "子":
            raise WenzParseError(f"expected top-level '子', found {kw!r}")
        uid = self.atom()
        zh_label, en_label = uid, uid
        if (nxt := self.peek()) is not None and nxt.kind == "|":
            self.bump()
            zh_label = self.expect("STR").value
            self.expect("|")
            en_label = self.expect("STR").value
        stratum: str | None = None
        p0 = self.peek(0)
        p1 = self.peek(1)
        if p0 is not None and p0.kind == "(" and p1 is not None and p1.value == "格":
            self.bump()
            self.bump()
            stratum = self.atom()
            self.expect(")")
        decls: list[DeclAst] = []
        while True:
            cur = self.peek()
            if cur is None:
                raise WenzParseError(f"unclosed unit {uid}")
            if cur.kind == ")":
                break
            decls.append(self.decl())
        self.bump()
        return UnitAst(uid=uid, zh_label=zh_label, en_label=en_label, stratum=stratum, decls=decls)

    def parse_all(self) -> list[UnitAst]:
        units: list[UnitAst] = []
        while self.i < len(self.toks):
            units.append(self.unit())
        return units


def parse_wenz_units(src: str, file_rel: str = "") -> list[UnitAst]:
    """Parse all top-level units from a .wenz source string."""
    units = _WenzParser(tokenize_wenz(src)).parse_all()
    for unit in units:
        unit.file_rel = file_rel
        for decl in unit.decls:
            decl.unit_id = unit.uid
            decl.file_rel = file_rel
    return units


def _collect_term_refs(
    term: Any,
    locals_set: frozenset[str],
    refs: set[str],
    bound_names: set[str],
) -> None:
    """Iteratively collect free symbol references in a parsed term."""
    stack: list[tuple[Any, frozenset[str]]] = [(term, locals_set)]
    while stack:
        cur_term, cur_locals = stack.pop()
        kind = cur_term[0]
        if kind in ("Prop", "Sort"):
            continue
        if kind == "Ident":
            ident = cur_term[1]
            if ident not in cur_locals:
                refs.add(ident)
            continue
        if kind == "Inst":
            ident = cur_term[1]
            if ident not in cur_locals:
                refs.add(ident)
            continue
        if kind == "Arrow":
            for item in cur_term[1]:
                stack.append((item, cur_locals))
            continue
        if kind == "Bind":
            _, _, binders, body = cur_term
            next_locals = set(cur_locals)
            for bname, bty in binders:
                bound_names.add(bname)
                stack.append((bty, frozenset(next_locals)))
                next_locals.add(bname)
            stack.append((body, frozenset(next_locals)))
            continue
        if kind == "Let":
            _, bname, bty, val, body = cur_term
            bound_names.add(bname)
            stack.append((bty, cur_locals))
            stack.append((val, cur_locals))
            stack.append((body, cur_locals | {bname}))
            continue
        if kind == "Fix":
            _, bname, bty, body = cur_term
            bound_names.add(bname)
            stack.append((bty, cur_locals))
            stack.append((body, cur_locals | {bname}))
            continue
        if kind == "Match":
            _, scrut, motive, arms = cur_term
            stack.append((scrut, cur_locals))
            stack.append((motive, cur_locals))
            for ctor, arm_binders, arm_body in arms:
                refs.add(ctor)
                bound_names.update(arm_binders)
                stack.append((arm_body, cur_locals | frozenset(arm_binders)))
            continue
        if kind == "App":
            _, head, args = cur_term
            stack.append((head, cur_locals))
            for arg in args:
                stack.append((arg, cur_locals))
            continue
        raise WenzParseError(f"unknown AST node kind {kind!r}")


def tarjan_scc(nodes: list[str], adj: dict[str, set[str]]) -> list[list[str]]:
    """Run exact iterative Tarjan SCC on directed graph (nodes, adj).

    Returns SCCs in topological dependency order (dependencies first, each SCC sorted).
    """
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    on_stack: set[str] = set()
    stack: list[str] = []
    sccs: list[list[str]] = []

    for start in sorted(nodes):
        if start in indices:
            continue
        call_stack: list[tuple[str, list[str], int]] = [
            (start, sorted(n for n in adj.get(start, ()) if n in adj or n in nodes), 0)
        ]
        indices[start] = index_counter
        lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack.add(start)

        while call_stack:
            v, nbrs, pos = call_stack[-1]
            if pos < len(nbrs):
                w = nbrs[pos]
                call_stack[-1] = (v, nbrs, pos + 1)
                if w not in indices:
                    indices[w] = index_counter
                    lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    w_nbrs = sorted(n for n in adj.get(w, ()) if n in adj or n in nodes)
                    call_stack.append((w, w_nbrs, 0))
                elif w in on_stack:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp: list[str] = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(sorted(comp))
    return sccs


def compute_ranks(nodes: list[str], adj: dict[str, set[str]]) -> dict[str, int]:
    """Compute exact RankedDef depth iteratively on an acyclic dependency graph.

    ``adj[u]`` is the set of dependencies of ``u`` (u depends on v for v in adj[u]).
    Rank 0 nodes have zero dependencies.
    """
    node_set = set(nodes)
    dependents: dict[str, list[str]] = defaultdict(list)
    out_deg: dict[str, int] = {}
    for u in node_set:
        deps = [v for v in adj.get(u, ()) if v in node_set]
        out_deg[u] = len(deps)
        for v in deps:
            dependents[v].append(u)

    queue: deque[str] = deque(sorted(u for u, deg in out_deg.items() if deg == 0))
    ranks: dict[str, int] = {}
    while queue:
        v = queue.popleft()
        deps = [d for d in adj.get(v, ()) if d in node_set]
        ranks[v] = 0 if not deps else 1 + max(ranks[d] for d in deps)
        for parent in sorted(dependents.get(v, ())):
            out_deg[parent] -= 1
            if out_deg[parent] == 0:
                queue.append(parent)

    if len(ranks) != len(node_set):
        remaining = sorted(node_set - set(ranks))
        raise ValueError(f"cannot rank cyclic graph; remaining nodes: {remaining[:10]}")
    return ranks


@dataclass
class FinDefGraphResult:
    nodes: list[str]
    raw_edges: dict[str, set[str]]
    stripped_edges: dict[str, set[str]]
    raw_sccs: list[list[str]]
    stripped_sccs: list[list[str]]
    inductive_self_sccs: list[str]
    non_inductive_self_cycles: list[str]
    multi_node_sccs: list[list[str]]
    is_acyclic: bool
    raw_zero_dep_primitives: list[str]
    is_primitive_nodes: list[str]
    ranks: dict[str, int] | None
    max_rank: int | None
    num_strata: int | None
    per_stratum_counts: dict[str, int]


def analyze_fin_def_graph(
    nodes: list[str],
    raw_edges: dict[str, set[str]],
    inductive_nodes: set[str],
) -> FinDefGraphResult:
    """Run Tarjan SCC, separate inductive self-loops, preserve real cycles, and rank if acyclic."""
    node_set = set(nodes)
    clean_raw: dict[str, set[str]] = {
        u: {v for v in raw_edges.get(u, set()) if v in node_set} for u in nodes
    }
    raw_sccs = tarjan_scc(nodes, clean_raw)

    inductive_self_sccs: list[str] = []
    non_inductive_self_cycles: list[str] = []
    multi_node_sccs: list[list[str]] = []

    for comp in raw_sccs:
        if len(comp) >= 2:
            multi_node_sccs.append(comp)
        elif len(comp) == 1:
            u = comp[0]
            if u in clean_raw.get(u, set()):
                if u in inductive_nodes:
                    inductive_self_sccs.append(u)
                else:
                    non_inductive_self_cycles.append(u)

    inductive_self_sccs.sort()
    non_inductive_self_cycles.sort()
    multi_node_sccs.sort()

    stripped_edges: dict[str, set[str]] = {}
    for u in nodes:
        deps = set(clean_raw[u])
        if u in inductive_nodes:
            deps.discard(u)
        stripped_edges[u] = deps

    stripped_sccs = tarjan_scc(nodes, stripped_edges)
    is_acyclic = len(non_inductive_self_cycles) == 0 and len(multi_node_sccs) == 0

    raw_zero_dep_primitives = sorted(u for u in nodes if len(clean_raw[u]) == 0)
    is_primitive_nodes = sorted(u for u in nodes if len(stripped_edges[u]) == 0)

    ranks: dict[str, int] | None = None
    max_rank: int | None = None
    num_strata: int | None = None
    per_stratum_counts: dict[str, int] = {}

    if is_acyclic:
        ranks = compute_ranks(nodes, stripped_edges)
        for u, deps in stripped_edges.items():
            for v in deps:
                if ranks[u] <= ranks[v]:
                    raise ValueError(
                        f"rank monotonicity violated: {u}({ranks[u]}) -> {v}({ranks[v]})"
                    )
        hist = Counter(ranks.values())
        max_rank = max(ranks.values()) if ranks else 0
        num_strata = max_rank + 1 if ranks else 0
        per_stratum_counts = {str(k): hist[k] for k in sorted(hist)}

    return FinDefGraphResult(
        nodes=sorted(nodes),
        raw_edges=clean_raw,
        stripped_edges=stripped_edges,
        raw_sccs=raw_sccs,
        stripped_sccs=stripped_sccs,
        inductive_self_sccs=inductive_self_sccs,
        non_inductive_self_cycles=non_inductive_self_cycles,
        multi_node_sccs=multi_node_sccs,
        is_acyclic=is_acyclic,
        raw_zero_dep_primitives=raw_zero_dep_primitives,
        is_primitive_nodes=is_primitive_nodes,
        ranks=ranks,
        max_rank=max_rank,
        num_strata=num_strata,
        per_stratum_counts=per_stratum_counts,
    )


def audit_wenz_units(units: list[UnitAst]) -> dict[str, Any]:
    """Audit a parsed list of .wenz units (synthetic or real corpus)."""
    decls: list[DeclAst] = []
    sym_to_decl: dict[str, DeclAst] = {}
    ctor_to_ind: dict[str, str] = {}
    rec_to_ind: dict[str, str] = {}
    duplicate_symbols: list[str] = []

    for unit in units:
        for decl in unit.decls:
            if decl.name in sym_to_decl:
                duplicate_symbols.append(decl.name)
            sym_to_decl[decl.name] = decl
            if decl.rec_name is not None:
                if decl.rec_name in rec_to_ind or decl.rec_name in sym_to_decl:
                    duplicate_symbols.append(decl.rec_name)
                rec_to_ind[decl.rec_name] = decl.name
            for ctor in decl.ctors:
                if ctor.name in ctor_to_ind or ctor.name in sym_to_decl:
                    duplicate_symbols.append(ctor.name)
                ctor_to_ind[ctor.name] = decl.name
            decls.append(decl)

    raw_edges: dict[str, set[str]] = {}
    undefined_references: list[dict[str, str]] = []
    local_shadowing_globals: set[str] = set()
    all_declared_names = set(sym_to_decl) | set(ctor_to_ind) | set(rec_to_ind)
    all_bound_names: set[str] = set()

    field_recursive_inductives: list[str] = []
    return_only_inductives: list[str] = []
    zero_ctor_inductives: list[str] = []
    forward_references: list[dict[str, str]] = []
    seen_so_far: set[str] = set()

    for decl in decls:
        refs: set[str] = set()
        cur_locals: set[str] = set()
        for bname, bty in decl.params:
            all_bound_names.add(bname)
            _collect_term_refs(bty, frozenset(cur_locals), refs, all_bound_names)
            cur_locals.add(bname)
        _collect_term_refs(decl.ty, frozenset(cur_locals), refs, all_bound_names)

        field_refs: set[str] = set()
        ret_refs: set[str] = set()
        for ctor in decl.ctors:
            ctor_locals = set(cur_locals)
            for fname, fty in ctor.fields:
                all_bound_names.add(fname)
                _collect_term_refs(fty, frozenset(ctor_locals), field_refs, all_bound_names)
                ctor_locals.add(fname)
            _collect_term_refs(ctor.ret, frozenset(ctor_locals), ret_refs, all_bound_names)
        refs |= field_refs | ret_refs

        if decl.value is not None:
            _collect_term_refs(decl.value, frozenset(cur_locals), refs, all_bound_names)

        if decl.role == "体":
            if len(decl.ctors) == 0:
                zero_ctor_inductives.append(decl.name)
            elif decl.name in field_refs:
                field_recursive_inductives.append(decl.name)
            elif decl.name in ret_refs:
                return_only_inductives.append(decl.name)

        dep_targets: set[str] = set()
        for ref in sorted(refs):
            if ref in sym_to_decl:
                target = ref
            elif ref in ctor_to_ind:
                target = ctor_to_ind[ref]
            elif ref in rec_to_ind:
                target = rec_to_ind[ref]
            else:
                undefined_references.append({"from": decl.name, "symbol": ref})
                continue
            dep_targets.add(target)
            if target != decl.name and target not in seen_so_far:
                forward_references.append({"from": decl.name, "to": target})
        raw_edges[decl.name] = dep_targets
        seen_so_far.add(decl.name)

    local_shadowing_globals = all_declared_names & all_bound_names

    inductive_nodes = {d.name for d in decls if d.role == "体"}
    graph_res = analyze_fin_def_graph(
        nodes=[d.name for d in decls],
        raw_edges=raw_edges,
        inductive_nodes=inductive_nodes,
    )

    kind_counts = Counter(d.kind_label for d in decls)
    role_counts = Counter(d.role for d in decls)

    primitive_by_kind = Counter(sym_to_decl[n].kind_label for n in graph_res.is_primitive_nodes)
    per_stratum_by_kind: dict[str, dict[str, int]] = {}
    deepest_symbols: list[dict[str, Any]] = []
    if graph_res.ranks is not None:
        by_s: dict[int, Counter[str]] = defaultdict(Counter)
        for name, rk in graph_res.ranks.items():
            by_s[rk][sym_to_decl[name].kind_label] += 1
        per_stratum_by_kind = {
            str(s): {k: by_s[s][k] for k in sorted(by_s[s])} for s in sorted(by_s)
        }
        top_ranked = sorted(graph_res.ranks.items(), key=lambda x: (-x[1], x[0]))[:15]
        deepest_symbols = [
            {
                "name": name,
                "en_name": sym_to_decl[name].en_name,
                "kind": sym_to_decl[name].kind_label,
                "unit": sym_to_decl[name].unit_id,
                "rank": rk,
            }
            for name, rk in top_ranked
        ]

    # Unit-level dependency graph
    unit_ids = [u.uid for u in units]
    unit_edges: dict[str, set[str]] = {uid: set() for uid in unit_ids}
    for d in decls:
        for dep in graph_res.stripped_edges.get(d.name, ()):
            dep_unit = sym_to_decl[dep].unit_id
            if dep_unit != d.unit_id:
                unit_edges[d.unit_id].add(dep_unit)
    unit_graph = analyze_fin_def_graph(
        nodes=unit_ids,
        raw_edges=unit_edges,
        inductive_nodes=set(),
    )

    return {
        "units_count": len(units),
        "declarations_count": len(decls),
        "recursors_count": len(rec_to_ind),
        "constructors_count": len(ctor_to_ind),
        "total_named_symbols": len(decls) + len(rec_to_ind) + len(ctor_to_ind),
        "kind_counts": {k: kind_counts[k] for k in sorted(kind_counts)},
        "role_counts": {k: role_counts[k] for k in sorted(role_counts)},
        "duplicate_symbols": sorted(duplicate_symbols),
        "local_shadowing_globals": sorted(local_shadowing_globals),
        "undefined_references_count": len(undefined_references),
        "undefined_references": undefined_references,
        "forward_references_count": len(forward_references),
        "forward_references": forward_references,
        "raw_edges_count": sum(len(v) for v in graph_res.raw_edges.values()),
        "stripped_edges_count": sum(len(v) for v in graph_res.stripped_edges.values()),
        "inductive_self_recursion": {
            "total_inductives": len(inductive_nodes),
            "total_self_loop_inductives": len(graph_res.inductive_self_sccs),
            "zero_ctor_inductives_count": len(zero_ctor_inductives),
            "zero_ctor_inductives": sorted(zero_ctor_inductives),
            "field_recursive_count": len(field_recursive_inductives),
            "field_recursive_inductives": sorted(field_recursive_inductives),
            "return_type_only_count": len(return_only_inductives),
            "return_type_only_inductives": sorted(return_only_inductives),
        },
        "cycles": {
            "is_acyclic": graph_res.is_acyclic,
            "non_inductive_self_cycles_count": len(graph_res.non_inductive_self_cycles),
            "non_inductive_self_cycles": graph_res.non_inductive_self_cycles,
            "multi_node_sccs_count": len(graph_res.multi_node_sccs),
            "multi_node_sccs": graph_res.multi_node_sccs,
        },
        "primitives": {
            "raw_zero_dep_count": len(graph_res.raw_zero_dep_primitives),
            "raw_zero_dep_nodes": graph_res.raw_zero_dep_primitives,
            "is_primitive_count": len(graph_res.is_primitive_nodes),
            "is_primitive_by_kind": {
                k: primitive_by_kind[k] for k in sorted(primitive_by_kind)
            },
            "is_primitive_nodes": graph_res.is_primitive_nodes,
        },
        "ranked_def": {
            "valid": graph_res.is_acyclic,
            "max_rank": graph_res.max_rank,
            "num_strata": graph_res.num_strata,
            "per_stratum_counts": graph_res.per_stratum_counts,
            "per_stratum_by_kind": per_stratum_by_kind,
            "deepest_symbols": deepest_symbols,
        },
        "unit_graph": {
            "units_count": len(unit_ids),
            "edges_count": sum(len(v) for v in unit_graph.stripped_edges.values()),
            "is_acyclic": unit_graph.is_acyclic,
            "multi_node_sccs": unit_graph.multi_node_sccs,
            "max_rank": unit_graph.max_rank,
            "num_strata": unit_graph.num_strata,
            "per_stratum_counts": unit_graph.per_stratum_counts,
            "unit_ranks": (
                {u.uid: unit_graph.ranks[u.uid] for u in units}
                if unit_graph.ranks is not None
                else None
            ),
            "depends_on": {u.uid: sorted(unit_edges[u.uid]) for u in units},
        },
    }


def scrub_lean_comments_and_strings(text: str) -> str:
    """Strip Lean line `-- ...`, nested `/- ... -/`, and `"..."` strings."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _dao_category(mod_name: str) -> str:
    parts = mod_name.split(".")
    if len(parts) >= 2:
        return parts[1]
    return mod_name


def audit_formal_dao_dag(root: Path) -> dict[str, Any]:
    """Audit formal/Dao/'s Lean module import DAG (Core / Analysis / Learning / Alignment)."""
    formal_dir = root / "formal"
    dao_dir = formal_dir / "Dao"
    if not dao_dir.is_dir():
        raise FileNotFoundError(f"missing directory: formal/Dao")

    lean_files: list[Path] = []
    for dirpath, dirnames, filenames in sorted(
        (d, sorted(ns), sorted(fs)) for d, ns, fs in _walk_sorted(dao_dir)
    ):
        for fname in filenames:
            if fname.endswith(".lean"):
                lean_files.append(Path(dirpath) / fname)

    mods_dao_deps: dict[str, set[str]] = {}
    mods_ext_deps: dict[str, list[str]] = {}
    file_hashes: dict[str, str] = {}

    for lean_path in sorted(lean_files):
        mod_name = ".".join(lean_path.relative_to(formal_dir).with_suffix("").parts)
        is_target = mod_name in DAO_TARGET_PREFIXES or any(
            mod_name.startswith(pfx + ".") for pfx in DAO_TARGET_PREFIXES
        )
        if not is_target:
            continue

        raw_bytes = lean_path.read_bytes()
        rel_posix = lean_path.relative_to(root).as_posix()
        file_hashes[rel_posix] = hashlib.sha256(raw_bytes).hexdigest()

        scrubbed = scrub_lean_comments_and_strings(raw_bytes.decode("utf-8", errors="replace"))
        dao_imps: set[str] = set()
        ext_imps: list[str] = []
        for line in scrubbed.splitlines():
            stripped = line.strip()
            if not stripped:
                continue
            m = IMPORT_LINE_RE.match(stripped)
            if not m:
                continue
            for tok in m.group(1).split():
                if tok == "all":
                    continue
                if tok.startswith("Dao."):
                    dao_imps.add(tok)
                else:
                    ext_imps.append(tok)

        mods_dao_deps[mod_name] = dao_imps
        mods_ext_deps[mod_name] = sorted(set(ext_imps))

    all_mods = sorted(mods_dao_deps)
    unresolved_imports: list[dict[str, str]] = []
    for mod, deps in sorted(mods_dao_deps.items()):
        for dep in sorted(deps):
            if dep not in mods_dao_deps:
                unresolved_imports.append({"module": mod, "import": dep})

    full_res = analyze_fin_def_graph(
        nodes=all_mods,
        raw_edges=mods_dao_deps,
        inductive_nodes=set(),
    )

    barrel_mods = set(DAO_TARGET_PREFIXES)
    leaf_mods = [m for m in all_mods if m not in barrel_mods]
    leaf_deps = {m: {d for d in mods_dao_deps[m] if d not in barrel_mods} for m in leaf_mods}
    leaf_res = analyze_fin_def_graph(
        nodes=leaf_mods,
        raw_edges=leaf_deps,
        inductive_nodes=set(),
    )

    init_only_roots: list[str] = []
    lean_roots: list[str] = []
    mathlib_roots: list[str] = []
    other_roots: list[str] = []
    for mod in full_res.is_primitive_nodes:
        exts = mods_ext_deps[mod]
        tops = {e.split(".")[0] for e in exts}
        if not tops or tops == {"Init"}:
            init_only_roots.append(mod)
        elif "Mathlib" in tops:
            mathlib_roots.append(mod)
        elif "Lean" in tops:
            lean_roots.append(mod)
        else:
            other_roots.append(mod)

    category_stats: dict[str, dict[str, Any]] = {}
    for cat in ("Core", "Analysis", "Learning", "Alignment"):
        cat_mods = [m for m in all_mods if _dao_category(m) == cat]
        cat_ranks = [
            full_res.ranks[m] for m in cat_mods if full_res.ranks is not None
        ]
        category_stats[cat] = {
            "modules_count": len(cat_mods),
            "min_rank": min(cat_ranks) if cat_ranks else None,
            "max_rank": max(cat_ranks) if cat_ranks else None,
        }

    deepest_modules: list[dict[str, Any]] = []
    if full_res.ranks is not None:
        top_mods = sorted(full_res.ranks.items(), key=lambda x: (-x[1], x[0]))[:10]
        deepest_modules = [
            {"module": mod, "category": _dao_category(mod), "rank": rk}
            for mod, rk in top_mods
        ]

    return {
        "modules_count": len(all_mods),
        "leaf_modules_count": len(leaf_mods),
        "barrel_modules": sorted(m for m in barrel_mods if m in mods_dao_deps),
        "internal_edges_count": sum(len(v) for v in full_res.stripped_edges.values()),
        "unresolved_imports_count": len(unresolved_imports),
        "unresolved_imports": unresolved_imports,
        "cycles": {
            "is_acyclic": full_res.is_acyclic,
            "self_cycles_count": len(full_res.non_inductive_self_cycles),
            "self_cycles": full_res.non_inductive_self_cycles,
            "multi_node_sccs_count": len(full_res.multi_node_sccs),
            "multi_node_sccs": full_res.multi_node_sccs,
        },
        "root_primitives": {
            "zero_dao_import_count": len(full_res.is_primitive_nodes),
            "zero_dao_import_modules": full_res.is_primitive_nodes,
            "init_only_roots": sorted(init_only_roots),
            "lean_meta_roots": sorted(lean_roots),
            "mathlib_roots": sorted(mathlib_roots),
            "other_roots": sorted(other_roots),
        },
        "ranked_def": {
            "valid": full_res.is_acyclic,
            "max_rank": full_res.max_rank,
            "num_strata": full_res.num_strata,
            "per_stratum_counts": full_res.per_stratum_counts,
            "leaf_only_max_rank": leaf_res.max_rank,
            "leaf_only_num_strata": leaf_res.num_strata,
            "leaf_only_per_stratum_counts": leaf_res.per_stratum_counts,
            "deepest_modules": deepest_modules,
        },
        "by_category": category_stats,
        "files_sha256": file_hashes,
    }


def _walk_sorted(top: Path) -> list[tuple[Path, list[str], list[str]]]:
    import os

    rows: list[tuple[Path, list[str], list[str]]] = []
    for dirpath, dirnames, filenames in os.walk(top, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        rows.append((Path(dirpath), list(dirnames), sorted(filenames)))
    return rows


def build_audit_report(root: Path) -> dict[str, Any]:
    """Compute the complete live audit report for the 5 .wenz files and formal/Dao/."""
    wenz_files_meta: list[dict[str, Any]] = []
    all_units: list[UnitAst] = []

    for rel in WENZ_FILES:
        path = root / rel
        if not path.is_file():
            raise FileNotFoundError(f"missing .wenz file: {rel}")
        raw_bytes = path.read_bytes()
        sha256 = hashlib.sha256(raw_bytes).hexdigest()
        text = raw_bytes.decode("utf-8")
        units = parse_wenz_units(text, file_rel=rel)
        all_units.extend(units)

        decls_in_file = [d for u in units for d in u.decls]
        kind_counts = Counter(d.kind_label for d in decls_in_file)
        wenz_files_meta.append(
            {
                "path": rel,
                "bytes": len(raw_bytes),
                "lines": len(text.splitlines()),
                "sha256": sha256,
                "units": [u.uid for u in units],
                "declarations_count": len(decls_in_file),
                "kind_counts": {k: kind_counts[k] for k in sorted(kind_counts)},
            }
        )

    wenz_audit = audit_wenz_units(all_units)

    ledger_parity: dict[str, Any] = {"checked": False}
    ledger_path = root / NATIVE_PORT_LEDGER_REL
    if ledger_path.is_file():
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        ledger_units = ledger.get("units", [])
        ledger_deps = {u["unit"]: sorted(u.get("depends_on", [])) for u in ledger_units}
        parsed_deps = wenz_audit["unit_graph"]["depends_on"]
        dep_mismatches = [
            uid
            for uid in sorted(set(ledger_deps) | set(parsed_deps))
            if ledger_deps.get(uid) != parsed_deps.get(uid)
        ]
        admitted = ledger.get("totals", {}).get("admitted", {})
        ledger_parity = {
            "checked": True,
            "ledger_path": NATIVE_PORT_LEDGER_REL,
            "units_match": len(ledger_units) == wenz_audit["units_count"],
            "items_match": admitted.get("items") == wenz_audit["declarations_count"],
            "unit_depends_on_mismatches": dep_mismatches,
            "exact_match": (
                len(ledger_units) == wenz_audit["units_count"]
                and admitted.get("items") == wenz_audit["declarations_count"]
                and len(dep_mismatches) == 0
            ),
        }

    formal_dao_audit = audit_formal_dao_dag(root)

    return {
        "schema": SCHEMA_VERSION,
        "scope_boundary": {
            "wenz_graph_kind": "syntactic_ast_symbol_reference_graph",
            "kernel_type_checked_bridge": "wen/spec/native_port_ledger.json (second_key)",
            "formal_dao_graph_kind": "lean_module_import_dag",
            "note": (
                "Wenz audit reflects exact AST symbol references after stripping comments and "
                "string literals; it is a syntactic well-foundedness check, not a replacement "
                "for kernel-v2 type checking."
            ),
        },
        "wenz_files": wenz_files_meta,
        "wenz_corpus": wenz_audit,
        "native_port_ledger_parity": ledger_parity,
        "formal_dao_dag": formal_dao_audit,
    }


def check_audit_report(root: Path, audit_path: Path | None = None) -> tuple[bool, list[str]]:
    """Verify saved audit JSON against live .wenz and formal/Dao/ files and recomputed graphs."""
    target = audit_path if audit_path is not None else (root / AUDIT_JSON_REL)
    errors: list[str] = []
    if not target.is_file():
        return False, [f"missing audit report: {AUDIT_JSON_REL}"]

    try:
        recorded = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return False, [f"unreadable audit report: {exc}"]

    if not isinstance(recorded, dict):
        return False, ["audit report root must be a JSON object"]
    if recorded.get("schema") != SCHEMA_VERSION:
        errors.append(
            f"schema mismatch: expected {SCHEMA_VERSION!r}, got {recorded.get('schema')!r}"
        )

    live = build_audit_report(root)

    # 1. Explicit SHA-256 check on every .wenz file
    rec_files = recorded.get("wenz_files")
    live_files = live["wenz_files"]
    if not isinstance(rec_files, list) or len(rec_files) != len(live_files):
        errors.append("wenz_files list length mismatch")
    else:
        for rec_f, live_f in zip(rec_files, live_files):
            if not isinstance(rec_f, dict):
                errors.append("wenz_files entry is not an object")
                continue
            if rec_f.get("path") != live_f["path"]:
                errors.append(
                    f"wenz_files path mismatch: {rec_f.get('path')!r} != {live_f['path']!r}"
                )
            if rec_f.get("sha256") != live_f["sha256"]:
                errors.append(
                    f"sha256 mismatch on {live_f['path']}: "
                    f"recorded={rec_f.get('sha256')!r}, live={live_f['sha256']!r}"
                )
            if rec_f.get("bytes") != live_f["bytes"]:
                errors.append(
                    f"byte-size mismatch on {live_f['path']}: "
                    f"recorded={rec_f.get('bytes')!r}, live={live_f['bytes']!r}"
                )
            if rec_f != live_f:
                errors.append(f"metadata mismatch on {live_f['path']}")

    # 2. Explicit SHA-256 check on formal/Dao/ files and live graph equality
    rec_dao = recorded.get("formal_dao_dag")
    live_dao = live["formal_dao_dag"]
    if not isinstance(rec_dao, dict):
        errors.append("formal_dao_dag missing or not an object")
    else:
        rec_dao_hashes = rec_dao.get("files_sha256")
        live_dao_hashes = live_dao["files_sha256"]
        if rec_dao_hashes != live_dao_hashes:
            errors.append("formal_dao_dag.files_sha256 mismatch against live formal/Dao/*.lean")
        if rec_dao != live_dao:
            errors.append("formal_dao_dag recomputed counts/ranks differ from recorded report")

    # 3. Live recomputed Wenz corpus & ledger parity equality
    if recorded.get("wenz_corpus") != live["wenz_corpus"]:
        errors.append("wenz_corpus recomputed counts/SCCs/ranks differ from recorded report")
    if recorded.get("native_port_ledger_parity") != live["native_port_ledger_parity"]:
        errors.append("native_port_ledger_parity differs from recorded report")
    if recorded != live:
        errors.append("recorded JSON payload does not match live deterministic recomputation")

    return len(errors) == 0, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit native .wenz definition graph and formal/Dao import DAG."
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Write deterministic audit JSON.")
    mode.add_argument("--check", action="store_true", help="Verify audit JSON against live files.")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root (default: inferred from script location).",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()
    audit_path = root / AUDIT_JSON_REL

    if args.write:
        report = build_audit_report(root)
        audit_path.parent.mkdir(parents=True, exist_ok=True)
        audit_path.write_text(
            json.dumps(report, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        wc = report["wenz_corpus"]
        fd = report["formal_dao_dag"]
        print(
            json.dumps(
                {
                    "ok": True,
                    "mode": "write",
                    "audit_json": AUDIT_JSON_REL,
                    "wenz_decls": wc["declarations_count"],
                    "wenz_acyclic": wc["cycles"]["is_acyclic"],
                    "wenz_max_rank": wc["ranked_def"]["max_rank"],
                    "dao_modules": fd["modules_count"],
                    "dao_acyclic": fd["cycles"]["is_acyclic"],
                    "dao_max_rank": fd["ranked_def"]["max_rank"],
                },
                ensure_ascii=False,
            )
        )
        return 0

    ok, errors = check_audit_report(root, audit_path)
    if not ok:
        print(
            json.dumps(
                {"ok": False, "mode": "check", "audit_json": AUDIT_JSON_REL, "errors": errors},
                ensure_ascii=False,
            ),
            file=sys.stderr,
        )
        return 1

    print(
        json.dumps(
            {"ok": True, "mode": "check", "audit_json": AUDIT_JSON_REL},
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
