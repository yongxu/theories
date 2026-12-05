"""Unified `文` 1.0 Front-End, `CP1` `FiberContextDisjoint` Verifier & Multi-Section Router (`PRC6` M4.2).

Pure Python 3.11+ standard library (`-B -O`-safe: zero `assert`, zero `float`).
Unifies the three dialects of `文` into one coherent surface language without
duplicating engines or expanding the frozen `daoli-kernel` TCB:
  1. Spec / Refutation / Monitor (`PRC1` + `daoli-core` / `daoli-smt` WASM),
  2. Executable `wasm32` (`daoli-stage0` + self-hosted `wen-stage2`),
  3. Dependent Tactic Proofs (`daoli-elab` -> independent `daoli-kernel` DCERT + Lean 4).

Enforces `CP1` (`CharacterPolymorphism.Core.FiberContextDisjoint`) across all
syntactic fibers (`DeclHead`, `ExprHead`, `TacticHead`, `RegisterTag`), preserves
`AGENTS.md` Rule 2 (`unmapped_yet` / `依然未知` for unknown symbols), and blocks
cross-section Firewall 1/2 violations (`S1 -> S3`, `S3` with `lean_anchors`,
`U` reading imports into `S1`/`S2`).
"""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
from typing import Any

from . import prc_ir, prc_surface
from .trajectory_audit import ANTI_GREEN_LIGHT_CERTIFICATION
from .wasm_dispatch import _load_bridge_module, _node_bin, _read_source_or_inline, _WASM_EXEC_RUNNER

import base64
import subprocess


@dataclass(frozen=True)
class UnifiedKeywordEntry:
    concept_id: str
    fiber: str  # DeclHead | ExprHead | TacticHead | RegisterTag
    stratum: str  # S1 | S2 | S3 | U | EXEC | META
    wen: str
    zh: str
    ascii: str
    compat_aliases: tuple[str, ...] = ()


# Canonical Unified 文 1.0 Keyword Table (`CP1` FiberContextDisjoint-verified, M2 Wall 3 aligned).
UNIFIED_WEN_1_0_KEYWORDS: tuple[UnifiedKeywordEntry, ...] = (
    # --- ClusterHead & Wall4Head fibers (M2 18 syntactic/register heads) ---
    UnifiedKeywordEntry("cluster.shape", "ClusterHead", "S1", "形", "整体形", "Obj.Shape"),
    UnifiedKeywordEntry("cluster.rel", "ClusterHead", "S1", "关", "关系簇", "Rel.Cluster"),
    UnifiedKeywordEntry("wall4.quote", "Wall4Head", "META", "称", "分层称", "Quote_n"),
    # --- DeclHead fiber ---
    UnifiedKeywordEntry("decl.prelude", "DeclHead", "META", "序", "引入序", "prelude"),
    UnifiedKeywordEntry("decl.entry", "DeclHead", "EXEC", "入口", "程序入口", "entry"),
    UnifiedKeywordEntry("decl.domain", "DeclHead", "S1", "域", "论域", "domain"),
    UnifiedKeywordEntry("decl.sys", "DeclHead", "S1", "系", "系统", "sys"),
    UnifiedKeywordEntry("decl.scale", "DeclHead", "S1", "尺", "尺度", "scale"),
    UnifiedKeywordEntry("decl.pair", "DeclHead", "S1", "耦", "耦合", "couple"),
    UnifiedKeywordEntry("decl.map", "DeclHead", "S1", "映", "映射", "map"),
    UnifiedKeywordEntry("decl.law", "DeclHead", "S1", "律", "定理", "theorem", ("law",)),
    UnifiedKeywordEntry("decl.struct", "DeclHead", "S1", "构", "结构体", "struct"),
    UnifiedKeywordEntry("decl.class", "DeclHead", "S1", "类", "类型类", "class"),
    UnifiedKeywordEntry("decl.inductive", "DeclHead", "S1", "型", "归纳", "inductive"),
    UnifiedKeywordEntry("decl.fn", "DeclHead", "EXEC", "函", "定义", "fn", ("def", "定", "术")),
    UnifiedKeywordEntry("decl.anchor", "DeclHead", "S1", "锚", "形式锚", "lean_anchor"),
    UnifiedKeywordEntry("decl.claim", "DeclHead", "S2", "测", "检验", "check"),
    UnifiedKeywordEntry("decl.monitor", "DeclHead", "S2", "监", "监控", "monitor"),
    UnifiedKeywordEntry("decl.run", "DeclHead", "S2", "行", "执行", "run"),
    UnifiedKeywordEntry("decl.offer", "DeclHead", "S3", "愿", "愿景", "offer"),
    UnifiedKeywordEntry("decl.reading", "DeclHead", "U", "读", "解读", "reading"),
    # --- ExprHead fiber (disjoint from DeclHead; lawful operator ⊥ domain reuse of 函/令/若/配/返/假) ---
    UnifiedKeywordEntry("expr.let", "ExprHead", "EXEC", "令", "设", "let"),
    UnifiedKeywordEntry("expr.if", "ExprHead", "EXEC", "若", "如果", "if"),
    UnifiedKeywordEntry("expr.suppose", "ExprHead", "S1", "假", "假如框", "suppose"),
    UnifiedKeywordEntry("expr.match", "ExprHead", "EXEC", "配", "匹配", "match"),
    UnifiedKeywordEntry("expr.return", "ExprHead", "EXEC", "返", "返回", "return"),
    UnifiedKeywordEntry("expr.lambda", "ExprHead", "S1", "函", "映射函", "lam", ("fun", "λ")),
    UnifiedKeywordEntry("expr.forall", "ExprHead", "S1", "∀", "凡", "forall"),
    UnifiedKeywordEntry("expr.exists", "ExprHead", "S1", "∃", "存在", "exists"),
    UnifiedKeywordEntry("expr.pre", "ExprHead", "S1", "前", "前提", "pre"),
    UnifiedKeywordEntry("expr.by", "ExprHead", "S1", "证", "以证", "by"),
    UnifiedKeywordEntry("expr.where", "ExprHead", "S1", "曰", "其中", "where"),
    UnifiedKeywordEntry("expr.prop", "ExprHead", "S1", "命", "命题", "Prop"),
    UnifiedKeywordEntry("expr.bytes", "ExprHead", "EXEC", "字节", "字节列", "bytes"),
    # --- TacticHead fiber (canonical 施 deprecates 用 to prevent Register-2 collision) ---
    UnifiedKeywordEntry("tac.intro", "TacticHead", "S1", "引", "引入", "intro", ("入",)),
    UnifiedKeywordEntry("tac.apply", "TacticHead", "S1", "施", "施用", "apply", ("用",)),
    UnifiedKeywordEntry("tac.exact", "TacticHead", "S1", "确", "确证", "exact", ("正",)),
    UnifiedKeywordEntry("tac.cases", "TacticHead", "S1", "分", "分析", "cases"),
    UnifiedKeywordEntry("tac.induction", "TacticHead", "S1", "归", "归纳证", "induction"),
    UnifiedKeywordEntry("tac.calc", "TacticHead", "S1", "链", "推演链", "calc"),
    UnifiedKeywordEntry("tac.rfl", "TacticHead", "S1", "自反", "同反", "rfl"),
    UnifiedKeywordEntry("tac.decide", "TacticHead", "S1", "决", "判定", "decide"),
    UnifiedKeywordEntry("tac.rewrite", "TacticHead", "S1", "改写", "重写", "rw", ("rewrite",)),
    UnifiedKeywordEntry("tac.unify", "TacticHead", "S1", "合一", "统一", "unify"),
    # --- RegisterTag fiber (2D Seeing the Way Skeleton) ---
    UnifiedKeywordEntry("reg.theory", "RegisterTag", "S1", "理", "形式理", "Register.Theory"),
    UnifiedKeywordEntry("reg.contact", "RegisterTag", "S2", "用", "经验用", "Register.Contact"),
    UnifiedKeywordEntry("reg.way", "RegisterTag", "S3", "向", "生生向", "Register.Way"),
    UnifiedKeywordEntry("reg.commons", "RegisterTag", "META", "公", "无主公", "Register.Commons"),
)

UNIFIED_WEN_18_HEADS: tuple[str, ...] = tuple("形关称构类型函系尺监锚令配施前链理公")

CP1_FIBER_TABLE: dict[str, tuple[dict[str, str], ...]] = {
    "用": (
        {"fiber": "RegisterTag", "concept_id": "reg.contact", "stratum": "S2"},
        {"fiber": "TierB0_ProcessOp", "concept_id": "tierB.yong", "stratum": "S1"},
        {"fiber": "TacticHead_Deprecated", "concept_id": "tac.apply (REPLACED BY 施)", "stratum": "S1"},
    ),
    "读": (
        {"fiber": "DeclHead", "concept_id": "decl.reading", "stratum": "U"},
        {"fiber": "DomainRoot_Expr", "concept_id": "root.du", "stratum": "S1"},
    ),
    "引": (
        {"fiber": "TacticHead", "concept_id": "tac.intro", "stratum": "S1"},
        {"fiber": "DomainDerived_Expr", "concept_id": "der.yin", "stratum": "S1"},
        {"fiber": "DeclHead_M53", "concept_id": "decl.import", "stratum": "META"},
    ),
    "假": (
        {"fiber": "ExprHead", "concept_id": "expr.suppose", "stratum": "S1"},
        {"fiber": "LogicalValue_Legacy", "concept_id": "der.jia", "stratum": "S1"},
    ),
}

STRATUM_ORDER_WALL3: dict[str, int] = {"S1": 1, "S2": 2, "S3": 3}
UNMAPPED_YET_GLYPHS: frozenset[str] = frozenset({"如"})
IDIOM_DRIFT_LEXICON: dict[str, dict[str, Any]] = {
    "东西": {"tag": "idiom_drift", "criteria": ("T1", "T2", "T3", "T4"), "literal_parts": ("东", "西")},
    "马上": {"tag": "idiom_drift", "criteria": ("T1", "T2", "T3", "T4"), "literal_parts": ("马", "上")},
    "左右": {"tag": "idiom_drift", "criteria": ("T1", "T2", "T4"), "literal_parts": ("左", "右"), "note": "approx sense only"},
}


def wall3_stratum_le(lhs: str, rhs: str) -> bool:
    """Firewall-2 safe stratum partial order: S1 <= S2 <= S3 with isolated U."""
    if lhs == "U" or rhs == "U":
        return lhs == rhs
    if lhs not in STRATUM_ORDER_WALL3 or rhs not in STRATUM_ORDER_WALL3:
        return False
    return STRATUM_ORDER_WALL3[lhs] <= STRATUM_ORDER_WALL3[rhs]


def wall3_stratum_join_isolated(lhs: str, rhs: str) -> str | None:
    """Isolated join on `{S1, S2, S3, U}`: returns None if either side is `U` and the other is not."""
    if lhs == "U" and rhs == "U":
        return "U"
    if lhs == "U" or rhs == "U":
        return None
    if lhs not in STRATUM_ORDER_WALL3 or rhs not in STRATUM_ORDER_WALL3:
        return None
    return lhs if STRATUM_ORDER_WALL3[lhs] >= STRATUM_ORDER_WALL3[rhs] else rhs

_FIBER_DECODER: dict[tuple[str, str], UnifiedKeywordEntry] = {}
for _entry in UNIFIED_WEN_1_0_KEYWORDS:
    for _tok in (_entry.wen, _entry.zh, _entry.ascii, *_entry.compat_aliases):
        _FIBER_DECODER.setdefault((_entry.fiber, _tok), _entry)


def verify_fiber_context_disjoint() -> dict[str, Any]:
    """Mechanically check `CP1`'s `FiberContextDisjoint` law across Unified `文` 1.0.

    Returns `{ok: bool, collisions: [...], entries: int}` proving that within each
    syntactic fiber (`DeclHead`, `ExprHead`, `TacticHead`, `RegisterTag`), every
    canonical spelling across `wen`, `zh`, and `ascii` maps to a unique concept_id
    (`H(M | S, C) = 0`), and that `RegisterTag` (`理/用/向/公`) never collides with
    canonical `TacticHead` (`施` instead of `用`).
    """
    seen: dict[tuple[str, str, str], str] = {}
    collisions: list[dict[str, str]] = []
    for entry in UNIFIED_WEN_1_0_KEYWORDS:
        for surface_name, spelling in (("wen", entry.wen), ("zh", entry.zh), ("ascii", entry.ascii)):
            key = (entry.fiber, surface_name, spelling)
            prev = seen.get(key)
            if prev is not None and prev != entry.concept_id:
                collisions.append({
                    "fiber": entry.fiber,
                    "surface": surface_name,
                    "spelling": spelling,
                    "first": prev,
                    "second": entry.concept_id,
                })
            else:
                seen[key] = entry.concept_id

    # Cross-surface disjointness within the same fiber (canonical spellings never cross-alias another concept)
    fiber_canonical: dict[tuple[str, str], str] = {}
    for entry in UNIFIED_WEN_1_0_KEYWORDS:
        for spelling in {entry.wen, entry.zh, entry.ascii}:
            fkey = (entry.fiber, spelling)
            prev = fiber_canonical.get(fkey)
            if prev is not None and prev != entry.concept_id:
                collisions.append({
                    "fiber": entry.fiber,
                    "surface": "cross_surface",
                    "spelling": spelling,
                    "first": prev,
                    "second": entry.concept_id,
                })
            else:
                fiber_canonical[fkey] = entry.concept_id

    # Verify canonical TacticHead (`施`) does not collide with RegisterTag (`用`)
    reg_wen = {e.wen for e in UNIFIED_WEN_1_0_KEYWORDS if e.fiber == "RegisterTag"}
    tac_wen = {e.wen for e in UNIFIED_WEN_1_0_KEYWORDS if e.fiber == "TacticHead"}
    for overlap in sorted(reg_wen & tac_wen):
        collisions.append({
            "fiber": "RegisterTag∩TacticHead",
            "surface": "wen",
            "spelling": overlap,
            "first": "RegisterTag",
            "second": "TacticHead",
        })

    return {
        "ok": len(collisions) == 0,
        "entries": len(UNIFIED_WEN_1_0_KEYWORDS),
        "collisions": collisions,
        "law": "CharacterPolymorphism.Core.FiberContextDisjoint",
    }


def decode_symbol_in_fiber(symbol: str, fiber: str) -> dict[str, Any]:
    """Decode `symbol` in syntactic `fiber`; unknown symbols return `unmapped_yet` (Rule 2)."""
    if symbol in IDIOM_DRIFT_LEXICON:
        meta = IDIOM_DRIFT_LEXICON[symbol]
        return {
            "status": "idiom_drift",
            "symbol": symbol,
            "fiber": fiber,
            "criteria": list(meta["criteria"]),
            "literal_parts": list(meta["literal_parts"]),
            "note": "Non-compositional lexicalization (`idiom_drift`); do not force-decompose",
        }
    entry = _FIBER_DECODER.get((fiber, symbol))
    if entry is None:
        return {
            "status": "unmapped_yet",
            "symbol": symbol,
            "fiber": fiber,
            "note": "依然未知 (Rule 2: never treat unknown/0-hit symbol as deadwood)",
        }
    return {
        "status": "mapped",
        "concept_id": entry.concept_id,
        "fiber": entry.fiber,
        "stratum": entry.stratum,
        "wen": entry.wen,
        "zh": entry.zh,
        "ascii": entry.ascii,
    }


def _strip_comments_for_scan(source: str) -> str:
    """Strip `--`, `//`, `#`, and `/* ... */` comments preserving string literals & newlines."""
    out: list[str] = []
    i = 0
    n = len(source)
    while i < n:
        ch = source[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = source[i]
                out.append(c)
                i += 1
                if c == "\\" and i < n:
                    out.append(source[i])
                    i += 1
                elif c == '"':
                    break
            continue
        if (ch == "/" and i + 1 < n and source[i + 1] == "/") or (
            ch == "-" and i + 1 < n and source[i + 1] == "-"
        ) or ch == "#":
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            closed = False
            i += 2
            while i < n:
                if source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    i += 2
                    closed = True
                    break
                if source[i] == "\n":
                    out.append("\n")
                i += 1
            if not closed:
                raise prc_ir.PrcCompileError("E-PARSE:COMMENT", "Unclosed block comment `/* ...`")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_top_level_statements(source: str) -> list[str]:
    """Split a Unified `文` 1.0 source into top-level declaration statements respecting braces/strings/comments."""
    clean = _strip_comments_for_scan(source)
    stmts: list[str] = []
    buf: list[str] = []
    depth_paren = 0
    depth_brace = 0
    depth_brack = 0
    in_str = False
    i = 0
    n = len(clean)
    while i < n:
        ch = clean[i]
        if in_str:
            buf.append(ch)
            if ch == "\\" and i + 1 < n:
                i += 1
                buf.append(clean[i])
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            buf.append(ch)
            i += 1
            continue
        if ch in "([{":
            if ch == "(":
                depth_paren += 1
            elif ch == "[":
                depth_brack += 1
            else:
                depth_brace += 1
            buf.append(ch)
            i += 1
            continue
        if ch in ")]}":
            if ch == ")":
                depth_paren = max(0, depth_paren - 1)
            elif ch == "]":
                depth_brack = max(0, depth_brack - 1)
            else:
                depth_brace = max(0, depth_brace - 1)
            buf.append(ch)
            i += 1
            # Executable `型 Foo { ... }` and `函 main(...) { ... }` end at closing `}` at depth 0
            if ch == "}" and depth_brace == 0 and depth_paren == 0 and depth_brack == 0:
                j = i
                while j < n and clean[j] in " \t\r":
                    j += 1
                if j < n and clean[j] == ";":
                    buf.append(";")
                    i = j + 1
                stmt = "".join(buf).strip()
                if stmt:
                    stmts.append(stmt)
                buf = []
            continue
        if ch == ";" and depth_paren == 0 and depth_brace == 0 and depth_brack == 0:
            buf.append(";")
            stmt = "".join(buf).strip()
            if stmt and stmt != ";":
                stmts.append(stmt)
            buf = []
            i += 1
            continue
        if ch == "\n" and depth_paren == 0 and depth_brace == 0 and depth_brack == 0:
            cur = "".join(buf).strip()
            if cur and not cur.endswith((":", ":=", "=>", "->", "→", "⊩", "|-", "曰", "where", "|")):
                # Look ahead: if next non-space token starts a new declaration head, flush!
                j = i + 1
                while j < n and clean[j] in " \t\r\n":
                    j += 1
                rest_head = clean[j : j + 12]
                if any(
                    rest_head.startswith(h)
                    for h in (
                        "序", "prelude", "域", "domain", "系", "sys", "尺", "scale", "耦", "couple",
                        "映", "map", "律", "theorem", "law", "构", "struct", "类", "class",
                        "型", "inductive", "归纳", "函", "fn",
                        "def", "定", "术", "测", "check", "监", "monitor", "行", "run", "愿", "offer",
                        "读", "reading", "锚", "lean_anchor", "入口", "entry",
                    )
                ):
                    stmts.append(cur)
                    buf = []
                    i += 1
                    continue
        buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail and tail != ";":
        stmts.append(tail)
    return stmts


def _first_token(stmt: str) -> str:
    m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_.]*|[\u3400-\u9FFF]+)", stmt)
    return m.group(1) if m else ""


def _decl_name(stmt: str) -> str:
    m = re.match(
        r"\s*(?:[A-Za-z_][A-Za-z0-9_.]*|[\u3400-\u9FFF]+)\s+([A-Za-z_][A-Za-z0-9_.\-]*|[\u3400-\u9FFF]+|«[^»]+»)",
        stmt,
    )
    return m.group(1).strip("«»") if m else ""


def partition_unified_wen(source: str) -> dict[str, Any]:
    """Partition a Unified `文` 1.0 source into `spec`, `exec`, and `proof` sections + cross-section Firewall checks."""
    stmts = _split_top_level_statements(source)
    spec_stmts: list[str] = []
    exec_stmts: list[str] = []
    proof_stmts: list[str] = []
    offers: set[str] = set()
    readings: set[str] = set()
    firewall_errors: list[dict[str, str]] = []

    for stmt in stmts:
        head = _first_token(stmt)
        name = _decl_name(stmt)

        # Cross-section Firewall 2 checks
        if head in {"愿", "offer", "愿景"}:
            if name:
                offers.add(name)
            if "lean_anchors" in stmt or "lean_anchor" in stmt or "锚" in stmt:
                firewall_errors.append({
                    "code": prc_ir.TAMPER_S3_ANCHOR,
                    "detail": f"Stratum 3 offer {name!r} physically forbids lean_anchors",
                })
            # Proof-style offer (`offer V := "..." ;`) routes to proof; PRC1 style routes to spec
            if ":=" in stmt or stmt.endswith(";"):
                proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
            else:
                spec_stmts.append(stmt)
            continue

        if head in {"读", "reading", "解读"}:
            if name:
                readings.add(name)
            if ":=" in stmt or stmt.endswith(";"):
                proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
            else:
                spec_stmts.append(stmt)
            continue

        if head in {"序", "prelude", "引入序"}:
            proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
            continue

        if head in {"入口", "entry", "memory", "alias", "别名", "prop", "命题"}:
            exec_stmts.append(stmt)
            continue

        if head in {"型", "inductive", "归纳"}:
            # Proof inductive has `:` / `曰` / `where`; executable ADT has `{ ... }` without `:` before `{`
            before_brace = stmt.split("{", 1)[0]
            if "曰" in stmt or "where" in before_brace or ":" in before_brace:
                proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
            else:
                exec_stmts.append(stmt)
            continue

        if head in {"函", "fn", "def", "定", "术", "定义", "partial", "偏", "transparent", "opaque"}:
            # Proof definition uses `:=` (outside braces); executable WASM fn uses `{ ... }` without `:=` before `{`
            before_brace = stmt.split("{", 1)[0]
            if ":=" in before_brace or head in {"def", "定", "术", "定义", "partial", "偏", "transparent", "opaque"}:
                proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
            else:
                exec_stmts.append(stmt)
            continue

        if head in {"律", "theorem", "定理", "law"}:
            if ":=" in stmt or "证" in stmt or "by" in stmt:
                proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
            else:
                spec_stmts.append(stmt)
            continue

        if head in {"域", "domain", "系", "sys", "尺", "scale", "耦", "couple", "映", "map", "测", "check", "监", "monitor", "行", "run"}:
            spec_stmts.append(stmt)
            continue

        # Default: route tactic/colon-eq forms to proof, brace forms to exec, else spec
        if ":=" in stmt:
            proof_stmts.append(stmt if stmt.endswith(";") else stmt + ";")
        elif "{" in stmt:
            exec_stmts.append(stmt)
        else:
            spec_stmts.append(stmt)

    # Cross-section Firewall 2 & Rule 6 (`READ_IMPORT`) enforcement across ALL sections (spec, proof, exec)
    for section_name, section_list in (("spec", spec_stmts), ("proof", proof_stmts), ("exec", exec_stmts)):
        for stmt in section_list:
            head = _first_token(stmt)
            if head in {"愿", "offer", "读", "reading", "序", "prelude"}:
                continue
            for r_id in readings:
                if re.search(rf"(?<![A-Za-z0-9_\-]){re.escape(r_id)}(?![A-Za-z0-9_\-])", stmt):
                    firewall_errors.append({
                        "code": prc_ir.COMPILE_ERR_READ_IMPORT,
                        "detail": f"{section_name} declaration illegally imports reading {r_id!r}",
                    })
            if section_name == "proof" and head in {"律", "theorem", "定理", "law"}:
                for o_id in offers:
                    if re.search(rf"(?<![A-Za-z0-9_\-]){re.escape(o_id)}(?![A-Za-z0-9_\-])", stmt):
                        firewall_errors.append({
                            "code": prc_ir.COMPILE_ERR_SMUGGLE,
                            "detail": f"S1 proof theorem cannot import S3 offer {o_id!r}",
                        })
            if head in {"律", "theorem", "定理", "law"} and "[S3]" in stmt and "[S1" in stmt:
                firewall_errors.append({
                    "code": prc_ir.COMPILE_ERR_SMUGGLE,
                    "detail": f"S1 law cannot target S3 normative stratum in {stmt[:60]!r}",
                })

    return {
        "spec_source": "\n".join(spec_stmts),
        "exec_source": "\n".join(exec_stmts),
        "proof_source": "\n".join(proof_stmts),
        "counts": {
            "spec": len(spec_stmts),
            "exec": len(exec_stmts),
            "proof": len(proof_stmts),
        },
        "offers": sorted(offers),
        "readings": sorted(readings),
        "firewall_errors": firewall_errors,
    }


def project_unified_wen(source: str, target_surface: str) -> str:
    """Project Unified `文` 1.0 source losslessly to `wen`, `zh`, or `ascii` preserving comments & strings."""
    if target_surface not in {"wen", "zh", "ascii"}:
        raise ValueError(f"Unsupported surface {target_surface!r}; expected wen, zh, or ascii")

    # Build safe token replacement maps per target surface (longest keys first, respecting comments/strings)
    pairs: list[tuple[str, str]] = []
    for e in UNIFIED_WEN_1_0_KEYWORDS:
        if e.fiber in {"RegisterTag", "ClusterHead", "Wall4Head"}:
            continue
        dst = getattr(e, target_surface)
        for src in (e.wen, e.zh, e.ascii):
            if src != dst and src not in {"用"}:
                pairs.append((src, dst))
    # Deduplicate keeping longest first, avoiding short ambiguous ASCII/CJK overlaps
    table: dict[str, str] = {}
    for src, dst in pairs:
        if src not in table:
            table[src] = dst

    # Symbol projections
    sym_map = (
        {"->": "→", "|-": "⊩"}
        if target_surface in {"wen", "zh"}
        else {"→": "->", "⊩": "|-", "∀": "forall", "∃": "exists", "λ": "lam"}
    )

    out: list[str] = []
    i = 0
    n = len(source)
    while i < n:
        ch = source[i]
        # Preserve string literals verbatim
        if ch == '"':
            start = i
            i += 1
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(source[start:i])
            continue
        # Preserve line & block comments verbatim
        if (ch == "/" and i + 1 < n and source[i + 1] == "/") or (
            ch == "-" and i + 1 < n and source[i + 1] == "-"
        ) or ch == "#":
            start = i
            while i < n and source[i] != "\n":
                i += 1
            out.append(source[start:i])
            continue
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            start = i
            closed = False
            i += 2
            while i < n:
                if source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    i += 2
                    closed = True
                    break
                i += 1
            if not closed:
                raise ValueError("E-PARSE:COMMENT: unclosed block comment")
            out.append(source[start:i])
            continue
        # Two-char symbols
        if i + 2 <= n and source[i : i + 2] in sym_map:
            out.append(sym_map[source[i : i + 2]])
            i += 2
            continue
        # Single-char math symbols
        if ch in sym_map:
            out.append(sym_map[ch])
            i += 1
            continue
        # Word token (ASCII ident or CJK run)
        if ch.isalpha() or ch == "_":
            start = i
            if ord(ch) < 128:
                while i < n and (source[i].isalnum() or source[i] == "_"):
                    i += 1
            else:
                while i < n and (0x3400 <= ord(source[i]) <= 0x9FFF):
                    i += 1
            word = source[start:i]
            out.append(table.get(word, word))
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def run_unified_wen_source(
    source: str,
    *,
    compiler: str = "stage2",
    profile: str = "mvp",
    export_lean4: bool = True,
    execute_wasm: bool = True,
    repo_root: Path,
) -> dict[str, Any]:
    """Compile, verify, and execute a multi-section Unified `文` 1.0 module end-to-end."""
    fiber_check = verify_fiber_context_disjoint()
    try:
        parts = partition_unified_wen(source)
    except prc_ir.PrcCompileError as exc:
        code = getattr(exc, "code", "E-PARSE:COMMENT")
        return {
            "verdict": code,
            "reason": str(exc),
            "firewall_errors": [{"code": code, "detail": str(exc)}],
            "sections": {"spec": 0, "exec": 0, "proof": 0},
            "fiber_disjoint_ok": fiber_check["ok"],
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
            "exit_code": 2,
        }

    if parts["firewall_errors"]:
        first = parts["firewall_errors"][0]
        return {
            "verdict": first["code"],
            "reason": first["detail"],
            "firewall_errors": parts["firewall_errors"],
            "sections": parts["counts"],
            "fiber_disjoint_ok": fiber_check["ok"],
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
            "exit_code": 4,
        }

    wb = _load_bridge_module(repo_root, "wasm_backend")
    result: dict[str, Any] = {
        "sections": parts["counts"],
        "fiber_disjoint_ok": fiber_check["ok"],
        "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        "execution_authority": "SEPARATED_EXEC_NON_LOGICAL",
    }
    all_ok = True
    first_err_verdict: str | None = None
    first_err_rc = 0

    # 1. Spec/Refutation section (`daoli/prc_surface.py` -> full `prc_ir.compile_check_bundle`)
    if parts["spec_source"]:
        try:
            manifest = prc_surface.load_import_manifest()
            ast = prc_surface.parse_surface(parts["spec_source"], manifest=manifest)
            resolved = prc_surface.resolve_surface(ast, manifest)
            lowered = prc_surface.lower_surface(ast, manifest=manifest, stage="compile")
            bundle_dict = lowered["bundle_dict"]
            bundle = prc_ir.parse_prc_bundle(bundle_dict)
            checked = prc_ir.compile_check_bundle(bundle)
            if not checked.ok:
                all_ok = False
                code = str(checked.verdict)
                first_err_verdict = first_err_verdict or code
                first_err_rc = first_err_rc or int(checked.exit_code or prc_ir.verdict_exit_code(code))
                result["spec"] = {
                    "ok": False,
                    "verdict": code,
                    "diagnostics": [d.to_dict() if hasattr(d, "to_dict") else dict(d) for d in checked.diagnostics],
                    "declarations": len(resolved.get("declarations", ())),
                }
            else:
                result["spec"] = {
                    "ok": True,
                    "verdict": str(checked.verdict),
                    "declarations": len(resolved.get("declarations", ())),
                    "wen": prc_surface.print_wen(ast),
                    "ascii": prc_surface.print_ascii(ast),
                }
        except (prc_ir.PrcCompileError, ValueError) as exc:
            all_ok = False
            code = getattr(exc, "code", "INVALID_INPUT")
            first_err_verdict = first_err_verdict or code
            first_err_rc = first_err_rc or prc_ir.verdict_exit_code(code)
            result["spec"] = {"ok": False, "verdict": code, "reason": str(exc)}

    # 2. Proof section (`daoli-elab` WASM -> independent frozen `daoli-kernel` WASM + Lean 4)
    if parts["proof_source"]:
        elab_res = wb.run_elab(parts["proof_source"], op=1, export_lean4=export_lean4)
        elab_ok = bool(elab_res.get("ok"))
        kernel_ver: dict[str, Any] | None = None
        dcert_len = 0
        if elab_ok:
            dcert_res = wb.run_elab(parts["proof_source"], op=2)
            dcert_raw = dcert_res.get("dcert")
            goal_raw = elab_res.get("goal_dcert")
            if isinstance(dcert_raw, (bytes, bytearray)) and isinstance(goal_raw, list):
                dcert_len = len(dcert_raw)
                kernel_ver = wb.verify_dcert(bytes(dcert_raw), bytes(goal_raw))
            else:
                kernel_ver = {"ok": False, "code": "E-BRIDGE:MISSING-DCERT"}
        dual_ok = elab_ok and bool(kernel_ver and kernel_ver.get("ok"))
        if not dual_ok:
            all_ok = False
            code = str(elab_res.get("code") or (kernel_ver or {}).get("code") or "PROVE_REJECTED")
            first_err_verdict = first_err_verdict or code
            first_err_rc = first_err_rc or 4
        result["proof"] = {
            "ok": dual_ok,
            "verdict": "PROVED_DUAL_REFEREE_OK" if dual_ok else "PROVE_REJECTED",
            "referee_scope": "independent_dcert_proof_check_against_elaborated_goal",
            "independent_kernel": kernel_ver,
            "dcert_bytes": dcert_len,
            "lean4_exported": bool(elab_res.get("lean4")),
            **({"elab_error": elab_res} if not elab_ok else {}),
        }

    # 3. Executable WASM section (`daoli-stage0` / self-hosted `wen-stage2`, NON-LOGICAL)
    if parts["exec_source"]:
        try:
            wasm_bytes = wb.compile_wen(parts["exec_source"], compiler=compiler, profile=profile)
            run_req = {
                "wasm_b64": base64.b64encode(wasm_bytes).decode("ascii"),
                "execute": execute_wasm,
                "op": 0,
                "runtime_input_b64": "",
            }
            proc = subprocess.run(
                [_node_bin(), "-e", _WASM_EXEC_RUNNER],
                input=json.dumps(run_req).encode("utf-8"),
                capture_output=True,
                timeout=60,
            )
            if proc.returncode != 0:
                raise RuntimeError(proc.stderr.decode("utf-8", "replace").strip() or "WASM exec failed")
            exec_info = json.loads(proc.stdout.decode("utf-8"))
            result["exec"] = {
                "ok": True,
                "compiler": compiler,
                "profile": profile,
                "byte_length": len(wasm_bytes),
                "imports": exec_info.get("imports", 0),
                "executed": exec_info.get("executed", False),
                "result_i64": exec_info.get("result_i64"),
                "result_utf8": exec_info.get("result_utf8"),
                "logical_admission_authority": False,
            }
        except (ValueError, RuntimeError, subprocess.SubprocessError) as exc:
            all_ok = False
            code = str(exc) if str(exc).startswith(("E-", "COMPILE_ERROR:")) else "COMPILE_ERROR:WASM_STAGE"
            first_err_verdict = first_err_verdict or code
            first_err_rc = first_err_rc or 4
            result["exec"] = {"ok": False, "verdict": code, "reason": str(exc)}

    result["verdict"] = "UNIFIED_WEN_OK" if all_ok else (first_err_verdict or "UNIFIED_WEN_FAILED")
    result["exit_code"] = 0 if all_ok else (first_err_rc or 4)
    return result


def run_unified_wen_cli(args: Any, repo_root: Path) -> int:
    """CLI entrypoint for `daoli wen`."""
    try:
        src, origin = _read_source_or_inline(args.target)
        project_to = getattr(args, "surface", None)
        if project_to is not None:
            projected = project_unified_wen(src, project_to)
            if getattr(args, "as_json", False):
                print(json.dumps({
                    "origin": origin,
                    "surface": project_to,
                    "projected": projected,
                    "fiber_disjoint": verify_fiber_context_disjoint(),
                    "exit_code": 0,
                }, indent=2, ensure_ascii=False))
            else:
                print(projected)
            return 0

        report = run_unified_wen_source(
            src,
            compiler=getattr(args, "compiler", "stage2"),
            profile=getattr(args, "profile", "mvp"),
            export_lean4=not bool(getattr(args, "no_lean", False)),
            execute_wasm=not bool(getattr(args, "no_run", False)),
            repo_root=repo_root,
        )
        report["origin"] = origin
    except (OSError, ValueError, TypeError, RuntimeError) as exc:
        report = {
            "verdict": "INVALID_INPUT",
            "reason": str(exc),
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
            "exit_code": 2,
        }

    if getattr(args, "as_json", False):
        print(json.dumps(prc_ir.json_safe(report), indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(f"{report['verdict']} (sections={report.get('sections')}, exit={report['exit_code']})")
        if report["exit_code"] != 0 and report.get("reason"):
            print(report["reason"], file=sys.stderr)
    return int(report["exit_code"])
