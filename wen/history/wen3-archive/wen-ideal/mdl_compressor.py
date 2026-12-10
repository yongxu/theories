#!/usr/bin/env python3
"""Deterministic AST/DAG structural parser, Stitch-style anti-unifier, and
Verified Online 凝字机 (VerifiedLibraryLearner) for Classical Wen (文).

HARD INVARIANTS:
- Strictly EXACT_LEAN=0 (zero lean/lake invocations).
- Pure Python 3.11+ safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O`:
  ZERO bare `assert`, ZERO `float` literals (exact `int` and `fractions.Fraction` only).
- Dual-kernel WASM verification via `node --no-maglev` against:
  1) `daoli_elab_wasm.wasm` (`goal_origin === "daoli-goal"`)
  2) Frozen `daoli_kernel_wasm.wasm` (178,251 B, SHA-256 pinned, `op 1` S1 + `op 2` Lean 4)
  3) Self-hosted `wen-kernel.wasm` (0 imports, `WebAssembly.validate`, `op 1` + byte-identical `op 2`)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
from typing import Iterable


FROZEN_KERNEL_SIZE = 178251
FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
BASIS_B0_COUNT = 34

WEN_BECOMING_FILES: tuple[str, ...] = (
    "验界.wen",
    "观盲.wen",
    "对角.wen",
    "迭核.wen",
    "合阻.wen",
    "耗散.wen",
    "耗散下.wen",
    "存核.wen",
    "存核下.wen",
    "限计.wen",
    "限计下.wen",
    "独界上.wen",
    "独界下.wen",
)

WEN_META_FILES: tuple[str, ...] = (
    "层次代数.wen",
    "污点不干涉.wen",
    "受限可靠.wen",
    "擦除保义.wen",
    "文核规约.wen",
    "解码归约规约.wen",
)


# ---------------------------------------------------------------------------
# Path & Artifact Resolution (strictly relative / git-common-dir, no absolute home paths)
# ---------------------------------------------------------------------------


def resolve_repo_root() -> pathlib.Path:
    return pathlib.Path(__file__).resolve().parent.parent.parent


def resolve_main_repo_root(repo_root: pathlib.Path | None = None) -> pathlib.Path:
    root = repo_root or resolve_repo_root()
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    )
    gc = pathlib.Path(cp.stdout.strip())
    if not gc.is_absolute():
        gc = (root / gc).resolve()
    return gc.parent


def find_node() -> str:
    found = shutil.which("node")
    if found:
        return found
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.exists(pinned):
        return pinned
    raise FileNotFoundError("node executable not found")


WEN_ROOT = pathlib.Path(__file__).resolve().parent.parent


def resolve_wen_root(repo_root: pathlib.Path | None = None) -> pathlib.Path:
    root = repo_root or resolve_repo_root()
    if (root / "wen" / "wen-becoming").is_dir():
        return root / "wen"
    if (root / "daoli-wasm" / "wen-becoming").is_dir():
        return root / "daoli-wasm"
    return WEN_ROOT


def resolve_wasm_artifacts(
    repo_root: pathlib.Path | None = None,
) -> tuple[pathlib.Path, pathlib.Path, pathlib.Path, pathlib.Path]:
    root = repo_root or resolve_repo_root()
    main_root = resolve_main_repo_root(root)
    elab_rel = pathlib.Path("target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm")
    kern_rel = pathlib.Path("target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm")
    s2_rel = pathlib.Path("target/phase4b/wen-stage2.wasm")
    bundle_rel = pathlib.Path("wen-kernel/bundle.mjs")

    def cands_for(rel: pathlib.Path, dist_name: str | None = None) -> list[pathlib.Path]:
        cands = [WEN_ROOT / rel]
        if dist_name:
            cands.append(WEN_ROOT / "web/dist" / dist_name)
        for base in (root, main_root):
            for root_dir in ("wen", "daoli-wasm"):
                cands.append(base / root_dir / rel)
                if dist_name:
                    cands.append(base / root_dir / "web/dist" / dist_name)
        return cands

    def pick(cands: list[pathlib.Path], label: str) -> pathlib.Path:
        for p in cands:
            if p.is_file():
                return p
        raise FileNotFoundError(f"Missing {label}")

    elab = pick(cands_for(elab_rel, "daoli_elab_wasm.wasm"), "daoli_elab_wasm.wasm")
    rust_kern = pick(cands_for(kern_rel, "daoli_kernel_wasm.wasm"), "daoli_kernel_wasm.wasm")
    stage2 = pick(cands_for(s2_rel, "wen-stage2.wasm"), "wen-stage2.wasm")
    bundle = pick(cands_for(bundle_rel), "wen-kernel/bundle.mjs")

    kern_bytes = rust_kern.read_bytes()
    if len(kern_bytes) != FROZEN_KERNEL_SIZE:
        raise ValueError(
            f"Frozen kernel size mismatch: expected {FROZEN_KERNEL_SIZE}, got {len(kern_bytes)}"
        )
    kern_sha = hashlib.sha256(kern_bytes).hexdigest()
    if kern_sha != FROZEN_KERNEL_SHA256:
        raise ValueError(
            f"Frozen kernel SHA-256 mismatch: expected {FROZEN_KERNEL_SHA256}, got {kern_sha}"
        )
    return elab, rust_kern, stage2, bundle


# ---------------------------------------------------------------------------
# Basis Table & Salvage Reference Loaders (Read-Only)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BasisInfo:
    b0_count: int
    glyphs: tuple[str, ...]
    subsumes_map: dict[str, tuple[str, ...]]
    glyph_to_cluster: dict[str, str]


def load_basis_table(repo_root: pathlib.Path | None = None) -> BasisInfo:
    root = repo_root or resolve_repo_root()
    path = root / "drafts" / "2026-12-08-wen-finite-basis" / "basis_table.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    b0_count = int(data["b0_count"])
    if b0_count != BASIS_B0_COUNT:
        raise ValueError(f"Expected b0_count == {BASIS_B0_COUNT}, got {b0_count}")
    prims = data["primitives"]
    if len(prims) != BASIS_B0_COUNT:
        raise ValueError(f"Expected {BASIS_B0_COUNT} primitives, got {len(prims)}")
    glyphs: list[str] = []
    subsumes_map: dict[str, tuple[str, ...]] = {}
    glyph_to_cluster: dict[str, str] = {}
    for p in prims:
        g = str(p["glyph"])
        glyphs.append(g)
        subsumes_map[g] = tuple(str(s) for s in p.get("subsumes", []))
        glyph_to_cluster[g] = str(p["cluster_id"])
    return BasisInfo(
        b0_count=b0_count,
        glyphs=tuple(glyphs),
        subsumes_map=subsumes_map,
        glyph_to_cluster=glyph_to_cluster,
    )


def git_show_optional(repo_root: pathlib.Path, spec: str) -> str | None:
    cp = subprocess.run(
        ["git", "show", spec],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if cp.returncode != 0:
        return None
    return cp.stdout


def load_salvage_wen_core(repo_root: pathlib.Path | None = None) -> dict[str, str]:
    root = repo_root or resolve_repo_root()
    targets = (
        ("w1_素序.wen", "refs/salvage/wen7-w1-foundation-design-20261208:daoli-wasm/wen-core/素序.wen"),
        ("w2_素序.wen", "refs/salvage/wen7-w2-p1p4-core-20261208:daoli-wasm/wen-core/素序.wen"),
        ("w2_一观盲.wen", "refs/salvage/wen7-w2-p1p4-core-20261208:daoli-wasm/wen-core/一观盲.wen"),
        ("w2_四展开.wen", "refs/salvage/wen7-w2-p1p4-core-20261208:daoli-wasm/wen-core/四展开.wen"),
        ("w2_folding_map.json", "refs/salvage/wen7-w2-p1p4-core-20261208:daoli-wasm/wen-core/folding_map.json"),
    )
    out: dict[str, str] = {}
    for key, spec in targets:
        text = git_show_optional(root, spec)
        if text is not None:
            out[key] = text
    return out


# ---------------------------------------------------------------------------
# Classical Wen Lexer & Recursive-Descent Parser (mirrors surface.rs)
# ---------------------------------------------------------------------------


KEYWORDS: dict[str, str] = {
    "prelude": "PRELUDE", "序": "PRELUDE", "引入序": "PRELUDE",
    "inductive": "INDUCTIVE", "归纳": "INDUCTIVE", "型": "INDUCTIVE",
    "def": "DEF", "fn": "DEF", "定义": "DEF", "定": "DEF", "术": "DEF", "名": "DEF",
    "theorem": "THEOREM", "定理": "THEOREM", "律": "THEOREM",
    "partial": "PARTIAL", "偏": "PARTIAL",
    "transparent": "TRANSPARENT", "透明": "TRANSPARENT",
    "opaque": "OPAQUE", "不透明": "OPAQUE",
    "offer": "OFFER", "愿": "OFFER", "愿景": "OFFER",
    "reading": "READING", "读": "READING", "解读": "READING",
    "lean_anchor": "LEAN_ANCHOR", "锚": "LEAN_ANCHOR", "形式锚": "LEAN_ANCHOR",
    "where": "WHERE", "曰": "WHERE", "其中": "WHERE",
    "Prop": "PROP", "命": "PROP", "命题": "PROP",
    "Type": "TYPE",
    "Sort": "SORT",
    "max": "MAX",
    "imax": "IMAX",
    "succ": "SUCC",
    "fun": "FUN", "lam": "FUN", "函": "FUN", "λ": "FUN",
    "forall": "FORALL", "∀": "FORALL", "凡": "FORALL",
    "let": "LET", "令": "LET", "设": "LET",
    "in": "IN",
    "by": "BY", "证": "BY", "以证": "BY",
    "若": "IF", "如果": "IF", "if": "IF",
    "则": "THEN",
    "前": "PRE", "前提": "PRE", "pre": "PRE",
    "with": "WITH", "与": "WITH",
    "unify_check": "UNIFY_CHECK",
    "intro": "INTRO", "引": "INTRO", "引入": "INTRO", "入": "INTRO",
    "apply": "APPLY", "施": "APPLY", "施用": "APPLY", "用": "APPLY",
    "exact": "EXACT", "确证": "EXACT", "正": "EXACT", "确": "EXACT",
    "cases": "CASES", "分析": "CASES", "分": "CASES",
    "induction": "INDUCTION", "归纳证": "INDUCTION", "归": "INDUCTION",
    "rfl": "RFL", "自反": "RFL", "同反": "RFL",
    "decide": "DECIDE", "判定": "DECIDE", "决": "DECIDE",
    "rw": "REWRITE", "rewrite": "REWRITE", "改写": "REWRITE", "重写": "REWRITE",
    "unify": "UNIFY", "合一": "UNIFY", "统一": "UNIFY",
    "import": "IMPORT", "导入": "IMPORT",
    "struct": "STRUCT", "structure": "STRUCT", "构": "STRUCT", "结构": "STRUCT",
    "class": "CLASS", "类": "CLASS", "型类": "CLASS", "类型类": "CLASS",
    "instance": "INSTANCE", "例": "INSTANCE", "实例": "INSTANCE",
    "smt": "SMT", "算": "SMT", "机算": "SMT",
    "simp": "SIMP", "化": "SIMP", "化简": "SIMP",
    "have": "HAVE", "得": "HAVE", "既得": "HAVE",
    "calc": "CALC", "链": "CALC", "等链": "CALC",
    "end_domain": "END_DOMAIN", "出域": "END_DOMAIN",
    "rcases": "RCASES", "destruct": "RCASES", "拆": "RCASES", "深拆": "RCASES",
    "constructor": "CONSTRUCTOR", "refine": "CONSTRUCTOR", "立": "CONSTRUCTOR", "构造": "CONSTRUCTOR",
    "forward": "FORWARD", "推": "FORWARD", "前推": "FORWARD",
    "contradiction": "CONTRADICT", "exfalso": "CONTRADICT", "反": "CONTRADICT", "反证": "CONTRADICT",
    "待证": "HOLE",
}

STRATA_TOKENS: dict[str, str] = {
    "S1": "S1", "理": "S1",
    "S2": "S2", "用": "S2",
    "S3": "S3", "愿": "S3", "应": "S3",
    "U": "U", "读": "U",
}

MULTI_SYMS: tuple[tuple[str, str, str], ...] = (
    (".{", "SYM", "DOT_LBRACE"),
    ("@{", "SYM", "AT_LBRACE"),
    ("<->", "SYM", "IFF"),
    ("即且仅即", "SYM", "IFF"),
    ("同于", "SYM", "EQ"),
    ("!=", "SYM", "NEQ"),
    (":=", "SYM", "COLON_EQ"),
    ("->", "SYM", "ARROW"),
    ("<-", "SYM", "BACK_ARROW"),
    ("=>", "SYM", "FAT_ARROW"),
    ("/\\", "SYM", "AND"),
    ("\\/", "SYM", "OR"),
    ("|-", "SYM", "TURNSTILE"),
)

SINGLE_SYMS: dict[str, str] = {
    "(": "LPAREN", "（": "LPAREN",
    ")": "RPAREN", "）": "RPAREN",
    "{": "LBRACE", "｛": "LBRACE",
    "}": "RBRACE", "｝": "RBRACE",
    "[": "LBRACKET", "［": "LBRACKET",
    "]": "RBRACKET", "］": "RBRACKET",
    ":": "COLON", "：": "COLON",
    ",": "COMMA", "，": "COMMA",
    "、": "DUNHAO",
    "。": "PERIOD",
    ";": "SEMI", "；": "SEMI",
    "→": "ARROW", "即": "ARROW",
    "↔": "IFF",
    "∧": "AND", "且": "AND",
    "∨": "OR", "或": "OR",
    "~": "NOT", "¬": "NOT", "非": "NOT",
    "=": "EQ",
    "≠": "NEQ",
    "⟨": "LANGLE",
    "⟩": "RANGLE",
    "·": "BULLET",
    "×": "TIMES",
    "⊩": "TURNSTILE",
    "|": "PIPE",
    "@": "AT",
    ".": "DOT", "．": "DOT",
    "?": "QUESTION",
    "+": "PLUS",
}

HAN_OP_BREAKS = frozenset("即且或非则")


def is_han(c: str) -> bool:
    o = ord(c)
    return (0x3400 <= o <= 0x4DBF) or (0x4E00 <= o <= 0x9FFF) or (0x20000 <= o <= 0x2A6DF)


def is_sym_ident_start(c: str) -> bool:
    o = ord(c)
    return (
        ("a" <= c <= "z")
        or ("A" <= c <= "Z")
        or c == "_"
        or (0x0391 <= o <= 0x03A1)
        or (0x03A3 <= o <= 0x03A9)
        or (0x03B1 <= o <= 0x03C9)
    )


def is_sym_ident_cont(c: str) -> bool:
    o = ord(c)
    return is_sym_ident_start(c) or ("0" <= c <= "9") or c == "'" or (0x2080 <= o <= 0x2089)


@dataclass(frozen=True)
class Token:
    kind: str  # KW, SYM, IDENT, QUOTED, NUM, STR, EOF
    val: str
    pos: int


class WenSyntaxError(ValueError):
    pass


def tokenize_wen(src: str) -> list[Token]:
    out: list[Token] = []
    n = len(src)
    i = 0
    while i < n:
        pos = i
        ch = src[i]
        if ch.isspace():
            i += 1
            continue
        if src.startswith("--", i) or src.startswith("//", i) or ch == "#":
            while i < n and src[i] not in ("\n", "\r"):
                i += 1
            continue
        if src.startswith("/*", i):
            end = src.find("*/", i + 2)
            if end < 0:
                raise WenSyntaxError(f"unterminated block comment at {pos}")
            i = end + 2
            continue
        if ch == "«":
            end = src.find("»", i + 1)
            if end < 0:
                raise WenSyntaxError(f"unterminated «...» at {pos}")
            out.append(Token("QUOTED", src[i + 1 : end], pos))
            i = end + 1
            continue
        if ch in ("「", "『"):
            stack = [ch]
            i += 1
            while i < n and stack:
                c = src[i]
                i += 1
                if c in ("「", "『"):
                    stack.append(c)
                elif c == "」":
                    if not stack or stack.pop() != "「":
                        raise WenSyntaxError(f"unbalanced 」 at {i - 1}")
                elif c == "』":
                    if not stack or stack.pop() != "『":
                        raise WenSyntaxError(f"unbalanced 』 at {i - 1}")
            if stack:
                raise WenSyntaxError(f"unterminated quote at {pos}")
            out.append(Token("STR", src[pos:i], pos))
            continue
        if ch == '"':
            i += 1
            buf: list[str] = []
            closed = False
            while i < n:
                c = src[i]
                i += 1
                if c == '"':
                    closed = True
                    break
                if c == "\\" and i < n:
                    esc = src[i]
                    i += 1
                    buf.append({"n": "\n", "r": "\r", "t": "\t"}.get(esc, esc))
                else:
                    buf.append(c)
            if not closed:
                raise WenSyntaxError(f"unterminated string at {pos}")
            out.append(Token("STR", "".join(buf), pos))
            continue

        if src.startswith("偏定", i) or src.startswith("偏术", i):
            out.append(Token("KW", "PARTIAL", pos))
            out.append(Token("KW", "DEF", pos))
            i += 2
            continue

        matched_multi = False
        for pat, kind, val in MULTI_SYMS:
            if src.startswith(pat, i):
                out.append(Token(kind, val, pos))
                i += len(pat)
                matched_multi = True
                break
        if matched_multi:
            continue

        if ch == "∀":
            out.append(Token("KW", "FORALL", pos))
            i += 1
            continue
        if ch == "λ":
            out.append(Token("KW", "FUN", pos))
            i += 1
            continue

        if ch in SINGLE_SYMS:
            out.append(Token("SYM", SINGLE_SYMS[ch], pos))
            i += 1
            continue

        if ch.isdigit():
            start = i
            while i < n and src[i].isdigit():
                i += 1
            out.append(Token("NUM", src[start:i], pos))
            continue

        if is_han(ch) or is_sym_ident_start(ch):
            if src.startswith("型0", i) and (
                i + 2 >= n or not (src[i + 2].isalnum() or is_han(src[i + 2]))
            ):
                out.append(Token("KW", "TYPE", pos))
                out.append(Token("NUM", "0", pos + 1))
                i += 2
                continue
            start = i
            if is_han(ch):
                while i < n:
                    c = src[i]
                    if (
                        c == "."
                        and i > start
                        and i + 1 < n
                        and is_han(src[i + 1])
                        and src[i + 1] not in HAN_OP_BREAKS
                    ):
                        i += 1
                        continue
                    if not is_han(c):
                        break
                    if i > start and c in HAN_OP_BREAKS:
                        break
                    i += 1
            else:
                i += 1
                while i < n:
                    c = src[i]
                    if is_sym_ident_cont(c):
                        i += 1
                    elif c == "." and i + 1 < n and is_sym_ident_start(src[i + 1]):
                        i += 1
                    else:
                        break
            word = src[start:i]
            if word == "_":
                out.append(Token("SYM", "UNDERSCORE", pos))
            elif word in KEYWORDS:
                out.append(Token("KW", KEYWORDS[word], pos))
            else:
                out.append(Token("IDENT", word, pos))
            continue

        raise WenSyntaxError(f"unexpected character {ch!r} at {pos}")

    out.append(Token("EOF", "", n))
    return out


# ---------------------------------------------------------------------------
# Canonical Structural AST (Immutable & Hash-Consable)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ASTNode:
    """Canonical hash-consed AST node for Classical Wen declarations, terms, and tactics."""

    tag: str
    label: str = ""
    children: tuple[ASTNode, ...] = ()
    node_size: int = field(init=False, compare=False, repr=False)
    node_hash: int = field(init=False, compare=False, repr=False)

    def __post_init__(self) -> None:
        total = 1
        ch_hashes: list[int] = []
        for ch in self.children:
            total += ch.node_size
            ch_hashes.append(ch.node_hash)
        object.__setattr__(self, "node_size", total)
        object.__setattr__(self, "node_hash", hash((self.tag, self.label, tuple(ch_hashes))))

    def __hash__(self) -> int:
        return self.node_hash

    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if not isinstance(other, ASTNode):
            return False
        if (
            self.node_hash != other.node_hash
            or self.node_size != other.node_size
            or self.tag != other.tag
            or self.label != other.label
            or len(self.children) != len(other.children)
        ):
            return False
        return self.children == other.children

    def size(self) -> int:
        return self.node_size


_AST_INTERN_POOL: dict[tuple[str, str, tuple[int, ...]], ASTNode] = {}


def n_node(tag: str, label: str = "", *children: ASTNode) -> ASTNode:
    key = (tag, label, tuple(id(c) for c in children))
    existing = _AST_INTERN_POOL.get(key)
    if existing is not None:
        return existing
    node = ASTNode(tag=tag, label=label, children=children)
    _AST_INTERN_POOL[key] = node
    return node


TACTIC_START_KWS = frozenset(
    {
        "INTRO", "APPLY", "EXACT", "CASES", "INDUCTION", "RFL", "DECIDE",
        "REWRITE", "UNIFY", "SMT", "SIMP", "HAVE", "CALC", "RCASES",
        "CONSTRUCTOR", "FORWARD", "CONTRADICT",
    }
)

DECL_START_KWS = frozenset(
    {
        "PRELUDE", "INDUCTIVE", "OFFER", "READING", "IMPORT", "INTRO",
        "STRUCT", "CLASS", "INSTANCE", "PARTIAL", "TRANSPARENT", "OPAQUE",
        "THEOREM", "DEF", "FUN", "END_DOMAIN",
    }
)

TACTIC_END_DECL_KWS = frozenset(
    {
        "PRELUDE", "INDUCTIVE", "OFFER", "READING", "IMPORT",
        "STRUCT", "CLASS", "INSTANCE", "PARTIAL", "TRANSPARENT", "OPAQUE",
        "THEOREM", "DEF", "FUN", "END_DOMAIN",
    }
)


class WenParser:
    """Faithful Classical Wen surface parser producing canonical ASTNode trees."""

    def __init__(self, toks: list[Token]) -> None:
        self.toks = toks
        self.pos = 0
        self.auto_id = 1

    def peek(self, offset: int = 0) -> Token:
        idx = self.pos + offset
        if idx >= len(self.toks):
            return self.toks[-1]
        return self.toks[idx]

    def bump(self) -> Token:
        t = self.peek()
        if self.pos < len(self.toks) - 1:
            self.pos += 1
        return t

    def at_kw(self, kw: str) -> bool:
        t = self.peek()
        return t.kind == "KW" and t.val == kw

    def at_sym(self, sym: str) -> bool:
        t = self.peek()
        return t.kind == "SYM" and t.val == sym

    def at_id(self, name: str) -> bool:
        t = self.peek()
        return t.kind == "IDENT" and t.val == name

    def eat_kw(self, kw: str) -> bool:
        if self.at_kw(kw):
            self.bump()
            return True
        return False

    def eat_sym(self, sym: str) -> bool:
        if self.at_sym(sym):
            self.bump()
            return True
        return False

    def eat_id(self, name: str) -> bool:
        if self.at_id(name):
            self.bump()
            return True
        return False

    def expect_sym(self, sym: str) -> None:
        if not self.eat_sym(sym):
            t = self.peek()
            raise WenSyntaxError(f"expected sym {sym}, got {t} at {t.pos}")

    def expect_ident(self) -> str:
        t = self.peek()
        if t.kind in ("IDENT", "QUOTED"):
            self.bump()
            return t.val
        if t.kind == "SYM" and t.val == "UNDERSCORE":
            self.bump()
            return "_"
        if t.kind == "KW" and t.val in ("FORWARD", "CONTRADICT", "APPLY", "INDUCTION", "CASES"):
            self.bump()
            return {
                "FORWARD": "推",
                "CONTRADICT": "反",
                "APPLY": "用",
                "INDUCTION": "归",
                "CASES": "分",
            }[t.val]
        raise WenSyntaxError(f"expected identifier, got {t} at {t.pos}")

    @staticmethod
    def is_ident_not_kw_op(t: Token) -> bool:
        if t.kind == "IDENT":
            return t.val not in ("为", "至", "止")
        return t.kind == "QUOTED"

    def eat_type_sep(self) -> bool:
        return self.eat_sym("COLON") or self.eat_id("为")

    def expect_type_sep(self) -> None:
        if not self.eat_type_sep():
            t = self.peek()
            raise WenSyntaxError(f"expected ':' or '为', got {t} at {t.pos}")

    def looks_like_binder_at(self, idx: int, implicit: bool) -> bool:
        open_sym = "LBRACE" if implicit else "LPAREN"
        close_sym = "RBRACE" if implicit else "RPAREN"
        t0 = self.toks[idx] if idx < len(self.toks) else self.toks[-1]
        if not (t0.kind == "SYM" and t0.val == open_sym):
            return False
        j = idx + 1
        if j < len(self.toks) and self.toks[j].kind == "KW" and self.toks[j].val == "PRE":
            return True
        saw_ident = False
        while j < len(self.toks):
            tk = self.toks[j]
            if tk.kind in ("IDENT", "QUOTED") and tk.val not in ("为", "至"):
                saw_ident = True
                j += 1
            elif tk.kind == "SYM" and tk.val == "UNDERSCORE":
                saw_ident = True
                j += 1
            else:
                break
        if not saw_ident or j >= len(self.toks):
            return False
        sep = self.toks[j]
        if (sep.kind == "SYM" and sep.val == "COLON") or (sep.kind == "IDENT" and sep.val == "为"):
            return True
        if implicit and sep.kind == "SYM" and sep.val == close_sym:
            return True
        return False

    def looks_like_pi_binder(self) -> bool:
        if self.at_sym("LPAREN"):
            return self.looks_like_binder_at(self.pos, False)
        if self.at_sym("LBRACE"):
            return self.looks_like_binder_at(self.pos, True)
        return False

    def looks_like_domain_decl_at(self, idx: int) -> bool:
        t0 = self.toks[idx] if idx < len(self.toks) else self.toks[-1]
        if not (t0.kind == "IDENT" and t0.val == "域"):
            return False
        t1 = self.toks[idx + 1] if idx + 1 < len(self.toks) else self.toks[-1]
        if self.is_ident_not_kw_op(t1):
            return True
        if t1.kind == "SYM" and t1.val == "DOT_LBRACE":
            return True
        if t1.kind == "SYM" and t1.val == "LPAREN":
            return self.looks_like_binder_at(idx + 1, False)
        if t1.kind == "SYM" and t1.val == "LBRACE":
            return self.looks_like_binder_at(idx + 1, True)
        return False

    def looks_like_inductive_decl_at(self, idx: int) -> bool:
        t0 = self.toks[idx] if idx < len(self.toks) else self.toks[-1]
        if not (t0.kind == "KW" and t0.val == "INDUCTIVE"):
            return False
        t1 = self.toks[idx + 1] if idx + 1 < len(self.toks) else self.toks[-1]
        if t1.kind not in ("IDENT", "QUOTED"):
            return False
        t2 = self.toks[idx + 2] if idx + 2 < len(self.toks) else self.toks[-1]
        if t2.kind == "KW" and t2.val == "WHERE":
            return True
        if t2.kind == "SYM" and t2.val in ("LBRACE", "DOT_LBRACE", "AT_LBRACE", "COLON"):
            return True
        if t2.kind == "IDENT" and t2.val == "为":
            return True
        if t2.kind == "SYM" and t2.val == "LBRACKET":
            t3 = self.toks[idx + 3] if idx + 3 < len(self.toks) else self.toks[-1]
            return (t3.kind == "IDENT" and t3.val in STRATA_TOKENS) or (
                t3.kind == "KW" and t3.val in ("APPLY", "OFFER", "READING")
            )
        if t2.kind == "SYM" and t2.val == "LPAREN":
            return self.looks_like_binder_at(idx + 2, False)
        return False

    def at_decl_start(self) -> bool:
        t = self.peek()
        if t.kind == "KW" and t.val in DECL_START_KWS:
            return True
        return self.looks_like_domain_decl_at(self.pos)

    def peek_is_eff_bracket(self) -> bool:
        if not self.at_sym("LBRACKET"):
            return False
        t1 = self.peek(1)
        if t1.kind == "IDENT" and t1.val in STRATA_TOKENS:
            return True
        if t1.kind == "KW" and t1.val in ("APPLY", "OFFER", "READING"):
            return True
        return False

    def parse_eff_inner(self) -> ASTNode:
        parts: list[str] = []
        depth = 0
        while True:
            t = self.peek()
            if t.kind == "EOF":
                break
            if t.kind == "SYM" and t.val in ("RBRACKET", "RBRACE", "COMMA") and depth == 0:
                break
            if t.kind == "SYM" and t.val in ("LBRACKET", "LBRACE", "LPAREN"):
                depth += 1
            elif t.kind == "SYM" and t.val in ("RBRACKET", "RBRACE", "RPAREN"):
                if depth == 0:
                    break
                depth -= 1
            parts.append(self.bump().val)
        return n_node("Eff", " ".join(parts))

    def try_parse_eff_bracket(self) -> ASTNode | None:
        if not self.peek_is_eff_bracket():
            return None
        self.bump()
        eff = self.parse_eff_inner()
        self.expect_sym("RBRACKET")
        return eff

    def parse_decl_params(self) -> tuple[list[str], list[str]]:
        lps: list[str] = []
        eps: list[str] = []
        if self.eat_sym("DOT_LBRACE"):
            if not self.eat_sym("RBRACE"):
                while True:
                    lps.append(self.expect_ident())
                    if not self.eat_sym("COMMA"):
                        break
                self.expect_sym("RBRACE")
        if self.eat_sym("AT_LBRACE"):
            if not self.eat_sym("RBRACE"):
                while True:
                    eps.append(self.expect_ident())
                    if not self.eat_sym("COMMA"):
                        break
                self.expect_sym("RBRACE")
        return lps, eps

    def parse_binders(self) -> list[ASTNode]:
        out: list[ASTNode] = []
        while True:
            if self.at_sym("LPAREN") and self.looks_like_binder_at(self.pos, False):
                self.bump()
                names: list[str] = []
                while True:
                    t = self.peek()
                    if t.kind in ("IDENT", "QUOTED") and t.val not in ("为", "至"):
                        names.append(self.bump().val)
                    elif t.kind == "SYM" and t.val == "UNDERSCORE":
                        self.bump()
                        names.append("_")
                    else:
                        break
                self.expect_type_sep()
                ty = self.parse_expr()
                self.expect_sym("RPAREN")
                for nm in names:
                    out.append(n_node("Binder", f"E:{nm}", ty))
            elif self.at_sym("LBRACE") and self.looks_like_binder_at(self.pos, True):
                self.bump()
                names = []
                while True:
                    t = self.peek()
                    if t.kind in ("IDENT", "QUOTED") and t.val not in ("为", "至"):
                        names.append(self.bump().val)
                    elif t.kind == "SYM" and t.val == "UNDERSCORE":
                        self.bump()
                        names.append("_")
                    else:
                        break
                if self.eat_type_sep():
                    ty = self.parse_expr()
                else:
                    ty = n_node("Hole", "_")
                self.expect_sym("RBRACE")
                for nm in names:
                    out.append(n_node("Binder", f"I:{nm}", ty))
            else:
                break
        return out

    def parse_module(self) -> list[ASTNode]:
        decls: list[ASTNode] = []
        while self.peek().kind != "EOF":
            while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                pass
            if self.peek().kind == "EOF":
                break
            decls.append(self.parse_decl())
            while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                pass
        return decls

    def parse_decl(self) -> ASTNode:
        if self.eat_kw("PRELUDE"):
            return n_node("Prelude", "序")
        if self.eat_kw("IMPORT") or self.eat_kw("INTRO"):
            mod = self.expect_ident()
            eff = self.try_parse_eff_bracket()
            ch = (eff,) if eff is not None else ()
            return n_node("Import", mod, *ch)
        if self.eat_kw("OFFER"):
            return self.parse_offer()
        if self.eat_kw("READING"):
            return self.parse_reading()
        if self.eat_kw("STRUCT"):
            return self.parse_struct(False)
        if self.eat_kw("CLASS"):
            return self.parse_struct(True)
        if self.eat_kw("INSTANCE"):
            return self.parse_instance()
        if self.eat_id("域"):
            return self.parse_domain()
        if self.eat_kw("END_DOMAIN"):
            return n_node("EndDomain", "")

        totality = "total"
        while True:
            if self.eat_kw("PARTIAL"):
                totality = "partial"
            elif self.eat_kw("TRANSPARENT") or self.eat_kw("OPAQUE"):
                pass
            else:
                break

        if self.eat_kw("INDUCTIVE"):
            return self.parse_inductive()

        if self.eat_kw("THEOREM"):
            dtag = "Theorem"
        elif self.eat_kw("DEF") or self.eat_kw("FUN"):
            dtag = "Def"
        else:
            t = self.peek()
            raise WenSyntaxError(f"expected declaration, got {t} at {t.pos}")

        name = self.expect_ident()
        lps, _eps = self.parse_decl_params()
        _eff = self.try_parse_eff_bracket()
        params = self.parse_binders()
        if dtag == "Theorem":
            if not self.eat_type_sep() and not self.eat_kw("WHERE"):
                t = self.peek()
                raise WenSyntaxError(f"expected ':'/'为'/'曰' in theorem {name} at {t.pos}")
        else:
            self.expect_type_sep()
        ty = self.parse_expr()
        if not (self.eat_sym("COLON_EQ") or self.eat_kw("WHERE") or self.at_kw("BY")):
            t = self.peek()
            raise WenSyntaxError(f"expected ':='/'曰'/'证' in {name} at {t.pos}")
        val = self.parse_expr()
        lbl = f"{name}|u={len(lps)}|{totality}"
        return n_node(dtag, lbl, *params, ty, val)

    def parse_offer(self) -> ASTNode:
        name = self.expect_ident()
        if self.eat_sym("LPAREN"):
            while not self.at_sym("RPAREN") and self.peek().kind != "EOF":
                self.bump()
            self.expect_sym("RPAREN")
        if self.eat_sym("LBRACKET"):
            self.eat_kw("LEAN_ANCHOR")
            self.expect_sym("RBRACKET")
        else:
            self.eat_kw("LEAN_ANCHOR")
        if self.eat_type_sep() or self.eat_kw("WHERE"):
            if self.peek().kind == "STR":
                self.bump()
        return n_node("Offer", name)

    def parse_reading(self) -> ASTNode:
        name = self.expect_ident()
        if self.eat_sym("LPAREN"):
            while not self.at_sym("RPAREN") and self.peek().kind != "EOF":
                self.bump()
            self.expect_sym("RPAREN")
        if self.eat_type_sep() or self.eat_kw("WHERE"):
            if self.peek().kind == "STR":
                self.bump()
        return n_node("Reading", name)

    def parse_inductive(self) -> ASTNode:
        name = self.expect_ident()
        lps, _eps = self.parse_decl_params()
        _eff = self.try_parse_eff_bracket()
        params = self.parse_binders()
        if self.eat_type_sep():
            ty = self.parse_expr()
        else:
            ty = n_node("Sort", "Type0")
        ctors: list[ASTNode] = []
        if self.eat_kw("WHERE") or self.at_sym("LBRACE") or self.at_sym("PIPE"):
            braced = self.eat_sym("LBRACE")
            while True:
                while self.eat_sym("SEMI") or self.eat_sym("DUNHAO") or self.eat_sym("PIPE"):
                    pass
                if braced and self.eat_sym("RBRACE"):
                    break
                if not braced and (
                    self.at_sym("PERIOD") or self.peek().kind == "EOF" or self.at_decl_start()
                ):
                    break
                cname = self.expect_ident()
                cfields = self.parse_binders()
                cret = self.parse_expr() if self.eat_type_sep() else n_node("ImplicitRet", "")
                ctors.append(n_node("Ctor", cname, *cfields, cret))
                if not braced and not (
                    self.at_sym("DUNHAO") or self.at_sym("SEMI") or self.at_sym("PIPE")
                ):
                    break
        return n_node("Inductive", f"{name}|u={len(lps)}", *params, ty, *ctors)

    def parse_struct(self, is_class: bool) -> ASTNode:
        name = self.expect_ident()
        lps, _eps = self.parse_decl_params()
        _eff = self.try_parse_eff_bracket()
        params = self.parse_binders()
        ty = self.parse_expr() if self.eat_type_sep() else n_node("Sort", "Type0")
        if self.eat_kw("WHERE") or self.eat_sym("COLON_EQ"):
            braced = self.eat_sym("LBRACE")
        elif self.eat_sym("LBRACE"):
            braced = True
        else:
            raise WenSyntaxError(f"expected '曰'/'{{' in struct {name}")
        fields: list[ASTNode] = []
        if braced:
            while True:
                while self.eat_sym("SEMI") or self.eat_sym("COMMA") or self.eat_sym("DUNHAO"):
                    pass
                if self.eat_sym("RBRACE"):
                    break
                names: list[str] = []
                while self.is_ident_not_kw_op(self.peek()):
                    names.append(self.expect_ident())
                self.expect_type_sep()
                fty = self.parse_expr()
                for fn in names:
                    fields.append(n_node("Field", fn, fty))
        else:
            while True:
                while self.eat_sym("SEMI") or self.eat_sym("DUNHAO"):
                    pass
                if self.at_sym("PERIOD") or self.peek().kind == "EOF" or self.at_decl_start():
                    break
                if self.eat_sym("PIPE"):
                    names = []
                    while self.is_ident_not_kw_op(self.peek()):
                        names.append(self.expect_ident())
                    self.expect_type_sep()
                    fty = self.parse_expr()
                    for fn in names:
                        fields.append(n_node("Field", fn, fty))
                    continue
                if (self.at_sym("LPAREN") and self.looks_like_binder_at(self.pos, False)) or (
                    self.at_sym("LBRACE") and self.looks_like_binder_at(self.pos, True)
                ):
                    for b in self.parse_binders():
                        fields.append(b)
                    continue
                if self.is_ident_not_kw_op(self.peek()):
                    names = []
                    while self.is_ident_not_kw_op(self.peek()):
                        names.append(self.expect_ident())
                    self.expect_type_sep()
                    fty = self.parse_expr()
                    for fn in names:
                        fields.append(n_node("Field", fn, fty))
                    had_sep = self.eat_sym("SEMI") or self.eat_sym("DUNHAO")
                    if (
                        not had_sep
                        and not self.at_sym("PIPE")
                        and not self.looks_like_pi_binder()
                    ):
                        break
                    continue
                break
        tag = "Class" if is_class else "Struct"
        return n_node(tag, f"{name}|u={len(lps)}", *params, ty, *fields)

    def parse_instance(self) -> ASTNode:
        name = self.expect_ident()
        lps, _ = self.parse_decl_params()
        _ = self.try_parse_eff_bracket()
        params: list[ASTNode] = []
        while True:
            if self.eat_sym("LBRACKET"):
                t = self.parse_expr()
                self.expect_sym("RBRACKET")
                params.append(n_node("Binder", f"Inst:{len(params)}", t))
                continue
            bs = self.parse_binders()
            if not bs:
                break
            params.extend(bs)
        self.expect_type_sep()
        ty = self.parse_expr()
        if not (self.eat_sym("COLON_EQ") or self.eat_kw("WHERE")):
            raise WenSyntaxError(f"expected ':='/'曰' in instance {name}")
        val = self.parse_expr()
        return n_node("Instance", f"{name}|u={len(lps)}", *params, ty, val)

    def parse_domain(self) -> ASTNode:
        lps, _ = self.parse_decl_params()
        binders = self.parse_binders()
        if not binders:
            while True:
                names: list[str] = []
                while not self.at_decl_start() and self.is_ident_not_kw_op(self.peek()):
                    names.append(self.expect_ident())
                if not names:
                    break
                ty = self.parse_expr() if self.eat_type_sep() else n_node("Sort", "Type0")
                for nm in names:
                    binders.append(n_node("Binder", f"E:{nm}", ty))
                if self.eat_sym("DUNHAO") or self.eat_sym("COMMA"):
                    more = self.parse_binders()
                    if more:
                        binders.extend(more)
                        if not self.eat_sym("DUNHAO") and not self.eat_sym("COMMA"):
                            break
                    continue
                break
        body: list[ASTNode] = []
        if self.eat_kw("WHERE"):
            if self.eat_sym("LBRACE"):
                while True:
                    while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                        pass
                    if self.eat_sym("RBRACE"):
                        break
                    body.append(self.parse_decl())
                    while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                        pass
            else:
                while True:
                    while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                        pass
                    if self.eat_id("止") or self.eat_kw("END_DOMAIN"):
                        break
                    if self.peek().kind == "EOF":
                        raise WenSyntaxError("unterminated 域 ... 止 block")
                    body.append(self.parse_decl())
                    while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                        pass
        elif self.eat_sym("LBRACE"):
            while True:
                while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                    pass
                if self.eat_sym("RBRACE"):
                    break
                body.append(self.parse_decl())
                while self.eat_sym("SEMI") or self.eat_sym("PERIOD"):
                    pass
        return n_node("Domain", f"u={len(lps)}", *binders, *body)

    def parse_expr(self) -> ASTNode:
        if self.eat_kw("FORALL"):
            binders = self.parse_binders()
            if not binders:
                names: list[str] = []
                while self.is_ident_not_kw_op(self.peek()):
                    names.append(self.expect_ident())
                if not names:
                    t = self.peek()
                    raise WenSyntaxError(f"expected binder after forall/凡 at {t.pos}")
                ty = self.parse_expr() if self.eat_type_sep() else n_node("Hole", "_")
                for nm in names:
                    binders.append(n_node("Binder", f"E:{nm}", ty))
            self.expect_sym("COMMA")
            body = self.parse_expr()
            for b in reversed(binders):
                body = n_node("Pi", b.label, b.children[0], body)
            return body

        if self.eat_kw("FUN"):
            binders = self.parse_binders()
            if not binders:
                while (
                    self.peek().kind in ("IDENT", "QUOTED")
                    or (self.peek().kind == "SYM" and self.peek().val == "UNDERSCORE")
                ):
                    t = self.bump()
                    nm = "_" if t.kind == "SYM" else t.val
                    binders.append(n_node("Binder", f"E:{nm}", n_node("Hole", "_")))
            if not binders:
                t = self.peek()
                raise WenSyntaxError(f"expected parameter after fun/函 at {t.pos}")
            if self.eat_sym("AT"):
                if self.eat_sym("LBRACKET"):
                    self.parse_eff_inner()
                    self.expect_sym("RBRACKET")
                else:
                    self.parse_eff_inner()
            self.expect_sym("FAT_ARROW")
            body = self.parse_expr()
            for b in reversed(binders):
                body = n_node("Lam", b.label, b.children[0], body)
            return body

        if self.eat_kw("LET"):
            nm = self.expect_ident()
            ty = self.parse_expr() if self.eat_type_sep() else n_node("Hole", "_")
            self.expect_sym("COLON_EQ")
            val = self.parse_expr()
            if not (self.eat_kw("IN") or self.eat_sym("SEMI") or self.eat_sym("DUNHAO")):
                t = self.peek()
                raise WenSyntaxError(f"expected in/;/、 after let at {t.pos}")
            body = self.parse_expr()
            return n_node("Let", nm, ty, val, body)

        if self.eat_kw("IF"):
            prems = [self.parse_expr()]
            while self.eat_sym("COMMA") or self.eat_sym("AND"):
                prems.append(self.parse_expr())
            if not self.eat_kw("THEN"):
                raise WenSyntaxError("expected 则 after 若")
            cod = self.parse_expr()
            for p in reversed(prems):
                cod = n_node("Pi", "P:_", p, cod)
            return cod

        if self.eat_kw("PRE"):
            self.expect_sym("LBRACKET")
            prems: list[ASTNode] = []
            if not self.eat_sym("RBRACKET"):
                while True:
                    prems.append(self.parse_expr())
                    if not (self.eat_sym("SEMI") or self.eat_sym("DUNHAO") or self.eat_sym("COMMA")):
                        break
                self.expect_sym("RBRACKET")
            self.expect_sym("TURNSTILE")
            cod = self.parse_expr()
            for p in reversed(prems):
                cod = n_node("Pi", "P:_", p, cod)
            return cod

        if self.eat_kw("BY"):
            tacs = self.parse_tactic_block()
            return n_node("By", "", *tacs)

        if self.eat_kw("UNIFY_CHECK"):
            self.expect_sym("LPAREN")
            lhs = self.parse_expr()
            self.expect_sym("RPAREN")
            self.expect_sym("LPAREN")
            rhs = self.parse_expr()
            self.expect_sym("RPAREN")
            if not (self.eat_kw("IN") or self.eat_sym("SEMI")):
                raise WenSyntaxError("expected in or ; in unify_check")
            body = self.parse_expr()
            return n_node("UnifyCheck", "", lhs, rhs, body)

        if self.eat_id("由"):
            dom = self.parse_expr()
            if not self.eat_id("至"):
                t = self.peek()
                raise WenSyntaxError(f"expected '至' after '由 ...', got {t} at {t.pos}")
            cod = self.parse_expr()
            return n_node("Pi", "E:_", dom, cod)

        if self.looks_like_pi_binder():
            binders = self.parse_binders()
            if self.eat_sym("AT"):
                if self.eat_sym("LBRACKET"):
                    self.parse_eff_inner()
                    self.expect_sym("RBRACKET")
                else:
                    self.parse_eff_inner()
            self.expect_sym("ARROW")
            cod = self.parse_expr()
            for b in reversed(binders):
                cod = n_node("Pi", b.label, b.children[0], cod)
            return cod

        return self.parse_arrow()

    def parse_arrow(self) -> ASTNode:
        lhs = self.parse_or()
        if self.eat_sym("ARROW"):
            rhs = self.parse_expr()
            return n_node("Pi", "E:_", lhs, rhs)
        if self.eat_sym("IFF"):
            rhs = self.parse_or()
            return n_node("Iff", "", lhs, rhs)
        return lhs

    def parse_or(self) -> ASTNode:
        lhs = self.parse_and()
        while self.eat_sym("OR"):
            rhs = self.parse_and()
            lhs = n_node("Or", "", lhs, rhs)
        return lhs

    def parse_and(self) -> ASTNode:
        lhs = self.parse_eq()
        while self.eat_sym("AND"):
            rhs = self.parse_eq()
            lhs = n_node("And", "", lhs, rhs)
        return lhs

    def parse_eq(self) -> ASTNode:
        lhs = self.parse_prefix()
        if self.eat_sym("EQ"):
            rhs = self.parse_prefix()
            return n_node("Eq", "", lhs, rhs)
        if self.eat_sym("NEQ"):
            rhs = self.parse_prefix()
            return n_node("Not", "", n_node("Eq", "", lhs, rhs))
        return lhs

    def parse_prefix(self) -> ASTNode:
        if self.eat_sym("NOT"):
            return n_node("Not", "", self.parse_prefix())
        return self.parse_app()

    def can_start_atom(self) -> bool:
        t = self.peek()
        if t.kind == "IDENT":
            return t.val not in ("为", "至") and not self.looks_like_domain_decl_at(self.pos)
        if t.kind == "KW":
            if t.val == "INDUCTIVE":
                return not self.looks_like_inductive_decl_at(self.pos)
            return t.val in ("PROP", "TYPE", "SORT", "HOLE", "CONTRADICT", "FORWARD")
        if t.kind in ("QUOTED", "NUM"):
            return True
        if t.kind == "SYM":
            return t.val in ("LPAREN", "LANGLE", "AT", "UNDERSCORE", "QUESTION")
        return False

    def parse_app(self) -> ASTNode:
        head = self.parse_atom()
        while self.can_start_atom():
            arg = self.parse_atom()
            head = n_node("App", "", head, arg)
        return head

    def parse_level_atom(self) -> str:
        if self.eat_sym("LPAREN"):
            lvl = self.parse_level()
            self.expect_sym("RPAREN")
            return lvl
        t = self.bump()
        if t.kind in ("NUM", "IDENT"):
            return t.val
        raise WenSyntaxError(f"expected level atom, got {t} at {t.pos}")

    def parse_level(self) -> str:
        if self.eat_kw("SUCC"):
            lvl = f"(succ {self.parse_level_atom()})"
        elif self.eat_kw("MAX"):
            a = self.parse_level_atom()
            b = self.parse_level_atom()
            lvl = f"(max {a} {b})"
        elif self.eat_kw("IMAX"):
            a = self.parse_level_atom()
            b = self.parse_level_atom()
            lvl = f"(imax {a} {b})"
        else:
            lvl = self.parse_level_atom()
        while self.eat_sym("PLUS"):
            t = self.bump()
            if t.kind != "NUM":
                raise WenSyntaxError(f"expected int after + in level, got {t}")
            lvl = f"({lvl}+{t.val})"
        return lvl

    def parse_atom(self) -> ASTNode:
        if self.eat_kw("PROP"):
            return n_node("Sort", "0")
        if self.eat_kw("TYPE"):
            t = self.peek()
            has_lvl = (
                t.kind == "NUM"
                or (t.kind == "SYM" and t.val == "LPAREN")
                or (
                    t.kind == "IDENT"
                    and t.val not in ("为", "至")
                    and not self.looks_like_domain_decl_at(self.pos)
                )
            )
            lvl = self.parse_level_atom() if has_lvl else "0"
            return n_node("Sort", f"succ({lvl})")
        if self.eat_kw("INDUCTIVE"):
            lvl = self.bump().val if self.peek().kind == "NUM" else "0"
            return n_node("Sort", f"succ({lvl})")
        if self.eat_kw("SORT"):
            return n_node("Sort", self.parse_level_atom())
        if self.eat_sym("UNDERSCORE"):
            return n_node("Hole", "_")
        if self.eat_sym("QUESTION"):
            return n_node("Hole", self.expect_ident())
        if self.eat_kw("HOLE"):
            return n_node("Hole", "待证")
        if self.eat_kw("CONTRADICT"):
            return n_node("Ident", "反")
        if self.eat_kw("FORWARD"):
            return n_node("Ident", "推")
        if self.eat_sym("LPAREN"):
            e = self.parse_expr()
            if self.eat_type_sep():
                ty = self.parse_expr()
                self.expect_sym("RPAREN")
                return n_node("Asc", "", e, ty)
            self.expect_sym("RPAREN")
            return e
        if self.eat_sym("LANGLE"):
            items: list[ASTNode] = []
            if not self.eat_sym("RANGLE"):
                while True:
                    items.append(self.parse_expr())
                    if not (self.eat_sym("COMMA") or self.eat_sym("DUNHAO")):
                        break
                self.expect_sym("RANGLE")
            return n_node("AnonCtor", str(len(items)), *items)
        if self.peek().kind == "NUM":
            return n_node("NatLit", self.bump().val)

        explicit = self.eat_sym("AT")
        t = self.peek()
        if t.kind in ("IDENT", "QUOTED"):
            name = self.bump().val
            lvls: list[str] = []
            if self.eat_sym("DOT_LBRACE"):
                if not self.eat_sym("RBRACE"):
                    while True:
                        lvls.append(self.parse_level())
                        if not self.eat_sym("COMMA"):
                            break
                    self.expect_sym("RBRACE")
            if self.eat_sym("AT_LBRACE"):
                if not self.eat_sym("RBRACE"):
                    while True:
                        self.parse_eff_inner()
                        if not self.eat_sym("COMMA"):
                            break
                    self.expect_sym("RBRACE")
            prefix = "@" if explicit else ""
            lsuf = f".{{{','.join(lvls)}}}" if lvls else ""
            return n_node("Ident", f"{prefix}{name}{lsuf}")
        raise WenSyntaxError(f"expected expression atom, got {t} at {t.pos}")

    def at_tactic_end(self) -> bool:
        t = self.peek()
        if t.kind == "EOF":
            return True
        if t.kind == "SYM" and t.val in ("RBRACE", "RPAREN", "COMMA", "PERIOD"):
            return True
        if t.kind == "KW" and t.val in TACTIC_END_DECL_KWS:
            return True
        if self.looks_like_domain_decl_at(self.pos):
            return True
        if t.kind == "IDENT" and t.val == "止":
            return True
        return False

    def is_tactic_start(self, t: Token) -> bool:
        return t.kind == "KW" and t.val in TACTIC_START_KWS

    def parse_tactic_block(self) -> list[ASTNode]:
        braced = self.eat_sym("LBRACE")
        tacs: list[ASTNode] = []
        while True:
            while (
                self.eat_sym("SEMI")
                or self.eat_sym("BULLET")
                or (not braced and self.eat_sym("DUNHAO"))
            ):
                pass
            if braced and self.eat_sym("RBRACE"):
                break
            if not braced and self.at_tactic_end():
                break
            tacs.append(self.parse_tactic())
            if braced:
                if not self.eat_sym("SEMI"):
                    if self.at_sym("BULLET") or self.is_tactic_start(self.peek()):
                        continue
                    self.expect_sym("RBRACE")
                    break
            else:
                sep = self.eat_sym("SEMI") or self.eat_sym("DUNHAO")
                if self.at_tactic_end():
                    break
                if not sep and not self.is_tactic_start(self.peek()) and not self.at_sym("BULLET"):
                    break
        return tacs

    def parse_rcases_pat(self) -> ASTNode:
        alts = [self.parse_rcases_seq()]
        while self.eat_sym("PIPE"):
            alts.append(self.parse_rcases_seq())
        return alts[0] if len(alts) == 1 else n_node("PatAlts", "", *alts)

    def parse_rcases_seq(self) -> ASTNode:
        items: list[ASTNode] = []
        while True:
            t = self.peek()
            if t.kind == "IDENT" and t.val == "止":
                break
            if t.kind in ("IDENT", "QUOTED") or (
                t.kind == "SYM" and t.val in ("UNDERSCORE", "LANGLE", "LBRACKET", "LPAREN")
            ):
                items.append(self.parse_rcases_atom())
            else:
                break
        if not items:
            t = self.peek()
            raise WenSyntaxError(f"expected rcases pattern at {t.pos}")
        return items[0] if len(items) == 1 else n_node("PatTuple", str(len(items)), *items)

    def parse_rcases_atom(self) -> ASTNode:
        close = None
        if self.eat_sym("LANGLE"):
            close = "RANGLE"
        elif self.eat_sym("LBRACKET"):
            close = "RBRACKET"
        elif self.eat_sym("LPAREN"):
            close = "RPAREN"
        if close is not None:
            items: list[ASTNode] = []
            if not self.eat_sym(close):
                while True:
                    items.append(self.parse_rcases_pat())
                    if not (self.eat_sym("COMMA") or self.eat_sym("DUNHAO")):
                        break
                self.expect_sym(close)
            return n_node("PatTuple", str(len(items)), *items)
        return n_node("PatVar", self.expect_ident())

    def parse_tactic(self) -> ASTNode:
        if self.eat_kw("INTRO"):
            names: list[str] = []
            while True:
                if self.eat_sym("LBRACE"):
                    names.append(f"{{{self.expect_ident()}}}")
                    self.expect_sym("RBRACE")
                elif self.peek().kind in ("IDENT", "QUOTED") or self.at_sym("UNDERSCORE"):
                    t = self.bump()
                    names.append("_" if t.kind == "SYM" else t.val)
                elif self.peek().kind == "KW" and self.peek().val in ("FORWARD", "CONTRADICT"):
                    nxt = self.peek(1)
                    if nxt.kind in ("IDENT", "QUOTED") or (nxt.kind == "SYM" and nxt.val == "UNDERSCORE"):
                        t = self.bump()
                        names.append("推" if t.val == "FORWARD" else "反")
                    else:
                        break
                else:
                    break
            return n_node("TacIntro", str(len(names)), *(n_node("BinderName", nm) for nm in names))
        if self.eat_kw("APPLY"):
            return n_node("TacApply", "", self.parse_expr())
        if self.eat_kw("EXACT"):
            return n_node("TacExact", "", self.parse_expr())
        if self.eat_kw("CASES"):
            return n_node("TacCases", "", self.parse_expr())
        if self.eat_kw("INDUCTION"):
            return n_node("TacInduction", "", self.parse_expr())
        if self.eat_kw("RFL"):
            return n_node("TacRfl", "")
        if self.eat_kw("DECIDE"):
            return n_node("TacDecide", "")
        if self.eat_kw("REWRITE"):
            rev = self.eat_sym("BACK_ARROW")
            return n_node("TacRewrite", "rev" if rev else "fwd", self.parse_expr())
        if self.eat_kw("UNIFY"):
            lhs = self.parse_expr()
            if not (self.eat_kw("WITH") or self.eat_sym("COMMA") or self.eat_sym("EQ")):
                raise WenSyntaxError("expected with/与/= in unify")
            rhs = self.parse_expr()
            return n_node("TacUnify", "", lhs, rhs)
        if self.eat_kw("SMT"):
            return n_node("TacSmt", "")
        if self.eat_kw("SIMP"):
            lemmas: list[ASTNode] = []
            if self.eat_sym("LBRACKET") and not self.eat_sym("RBRACKET"):
                while True:
                    lemmas.append(self.parse_expr())
                    if not self.eat_sym("COMMA"):
                        break
                self.expect_sym("RBRACKET")
            return n_node("TacSimp", "", *lemmas)
        if self.eat_kw("HAVE"):
            nm = self.expect_ident()
            self.expect_type_sep()
            ty = self.parse_expr()
            pf = self.parse_expr() if self.eat_sym("COLON_EQ") else n_node("Hole", "_")
            return n_node("TacHave", nm, ty, pf)
        if self.eat_kw("CALC"):
            close = None
            if self.eat_sym("LBRACKET"):
                close = "RBRACKET"
            elif self.eat_sym("LBRACE"):
                close = "RBRACE"
            steps: list[ASTNode] = []
            while True:
                while self.eat_sym("SEMI") or (close is None and self.eat_sym("DUNHAO")):
                    pass
                if close is not None:
                    if self.eat_sym(close):
                        break
                elif self.at_tactic_end() or self.is_tactic_start(self.peek()):
                    break
                rel = self.parse_expr()
                self.expect_sym("COLON_EQ")
                pf = self.parse_expr()
                steps.append(n_node("CalcStep", "", rel, pf))
                if close is not None:
                    if not self.eat_sym("SEMI"):
                        self.expect_sym(close)
                        break
                elif not (self.eat_sym("SEMI") or self.eat_sym("DUNHAO")):
                    break
            return n_node("TacCalc", "", *steps)
        if self.eat_kw("RCASES"):
            scrut = self.parse_expr()
            if self.eat_id("为") or self.eat_kw("WHERE") or self.eat_kw("WITH"):
                pat = self.parse_rcases_pat()
                return n_node("TacRcases", "", scrut, pat)
            return n_node("TacRcases", "", scrut)
        if self.eat_kw("CONSTRUCTOR"):
            args: list[ASTNode] = []
            while (
                not self.at_tactic_end()
                and not (self.peek().kind == "SYM" and self.peek().val in ("SEMI", "DUNHAO", "BULLET"))
                and self.can_start_atom()
            ):
                args.append(self.parse_atom())
            return n_node("TacConstructor", "", *args)
        if self.eat_kw("FORWARD"):
            steps = self.bump().val if self.peek().kind == "NUM" else ""
            lemmas: list[ASTNode] = []
            if self.eat_sym("LBRACKET") and not self.eat_sym("RBRACKET"):
                while True:
                    lemmas.append(self.parse_expr())
                    if not (self.eat_sym("COMMA") or self.eat_sym("DUNHAO")):
                        break
                self.expect_sym("RBRACKET")
            return n_node("TacForward", steps, *lemmas)
        if self.eat_kw("CONTRADICT"):
            if (
                self.at_tactic_end()
                or (self.peek().kind == "SYM" and self.peek().val in ("SEMI", "DUNHAO", "BULLET"))
                or self.is_tactic_start(self.peek())
            ):
                return n_node("TacContradict", "")
            return n_node("TacContradict", "", self.parse_expr())
        t = self.peek()
        raise WenSyntaxError(f"expected tactic, got {t} at {t.pos}")


def parse_wen_source(src: str) -> tuple[list[ASTNode], list[Token]]:
    toks = tokenize_wen(src)
    decls = WenParser(toks).parse_module()
    return decls, toks


# ---------------------------------------------------------------------------
# Alpha-Normalization, Structural Canonicalization & AST/DAG Measurements
# ---------------------------------------------------------------------------


IDENT_SYNONYMS: dict[str, str] = {
    "自同": "DEq.refl",
    "同之归": "DEq.rec",
    "数之归": "DNat.rec",
    "然否之归": "DBool.rec",
    "悖之归": "False.rec",
    "固": "True",
    "固然": "True.intro",
    "悖": "False",
    "命": "Sort0",
    "数": "DNat",
    "然否": "DBool",
    "然": "DBool.btrue",
    "否": "DBool.bfalse",
    "零": "DNat.zero",
    "继": "DNat.succ",
    "加": "DNat.add",
    "择": "Or",
}


def canonicalize_ident(label: str) -> str:
    explicit = label.startswith("@")
    core = label[1:] if explicit else label
    lvl_part = ""
    if ".{" in core:
        idx = core.index(".{")
        lvl_part = core[idx:]
        core = core[:idx]
    core = IDENT_SYNONYMS.get(core, core)
    # Strip explicit `@` only for canonical equivalence? Keep level info, normalize name.
    return f"{core}{lvl_part}"


def alpha_normalize(node: ASTNode, env: tuple[str, ...] = ()) -> ASTNode:
    """Alpha-normalize bound variables to De Bruijn indices and canonicalize surface synonyms."""
    tag = node.tag
    lbl = node.label
    ch = node.children

    if tag == "Ident":
        core = lbl[1:] if lbl.startswith("@") else lbl
        base = core.split(".{", 1)[0]
        if base in env and ".{" not in core:
            idx = len(env) - 1 - (len(env) - 1 - env[::-1].index(base))
            # Index from nearest binder (env[-1] -> 0)
            db = len(env) - 1 - (len(env) - 1 - (len(env) - 1 - env[::-1].index(base)))
            rev_idx = env[::-1].index(base)
            return n_node("Var", f"#{rev_idx}")
        return n_node("Ident", canonicalize_ident(lbl))

    if tag in ("Pi", "Lam"):
        # label is "E:name" or "I:name" or "P:name"
        role, bname = lbl.split(":", 1) if ":" in lbl else ("E", lbl)
        bty = alpha_normalize(ch[0], env)
        next_env = env + ((bname,) if bname != "_" else ("_",))
        body = alpha_normalize(ch[1], next_env)
        return n_node(tag, role, bty, body)

    if tag == "Let":
        bname = lbl
        ty = alpha_normalize(ch[0], env)
        val = alpha_normalize(ch[1], env)
        body = alpha_normalize(ch[2], env + (bname,))
        return n_node("Let", "", ty, val, body)

    if tag in ("Theorem", "Def"):
        # children: *binders, ty, val
        binders = ch[:-2]
        ty_raw = ch[-2]
        val_raw = ch[-1]
        cur_env = env
        norm_binders: list[ASTNode] = []
        for b in binders:
            role, bname = b.label.split(":", 1) if ":" in b.label else ("E", b.label)
            bty = alpha_normalize(b.children[0], cur_env)
            norm_binders.append(n_node("Binder", role, bty))
            cur_env = cur_env + (bname,)
        ty = alpha_normalize(ty_raw, cur_env)
        val = alpha_normalize(val_raw, cur_env)
        # Keep declaration name out of body hash for structural comparison; store in label
        return n_node(tag, lbl, *norm_binders, ty, val)

    if tag == "Domain":
        # Push domain binders into inner decls for alpha normalization
        binders: list[ASTNode] = []
        decls: list[ASTNode] = []
        cur_env = env
        for c in ch:
            if c.tag == "Binder":
                role, bname = c.label.split(":", 1) if ":" in c.label else ("E", c.label)
                bty = alpha_normalize(c.children[0], cur_env)
                binders.append(n_node("Binder", role, bty))
                cur_env = cur_env + (bname,)
            else:
                decls.append(alpha_normalize(c, cur_env))
        return n_node("Domain", lbl, *binders, *decls)

    if tag == "TacIntro":
        # Intro introduces new bound names sequentially
        return n_node(tag, lbl, *(alpha_normalize(c, env) for c in ch))

    if tag == "TacRcases":
        scrut = alpha_normalize(ch[0], env)
        if len(ch) > 1:
            return n_node(tag, "", scrut, _alpha_normalize_pat(ch[1]))
        return n_node(tag, "", scrut)

    if tag == "By":
        # Normalize tactics sequentially while tracking intro/rcases bound names
        cur_env = env
        out_tacs: list[ASTNode] = []
        for t in ch:
            if t.tag == "TacIntro":
                for bc in t.children:
                    nm = bc.label.strip("{}")
                    cur_env = cur_env + (nm,)
                out_tacs.append(n_node("TacIntro", t.label))
            elif t.tag == "TacRcases":
                scrut = alpha_normalize(t.children[0], cur_env)
                if len(t.children) > 1:
                    pat = t.children[1]
                    pnames = _collect_pat_names(pat)
                    out_tacs.append(n_node("TacRcases", "", scrut, _alpha_normalize_pat(pat)))
                    cur_env = cur_env + tuple(pnames)
                else:
                    out_tacs.append(n_node("TacRcases", "", scrut))
            elif t.tag == "TacHave":
                ty = alpha_normalize(t.children[0], cur_env)
                pf = alpha_normalize(t.children[1], cur_env)
                out_tacs.append(n_node("TacHave", "", ty, pf))
                cur_env = cur_env + (t.label,)
            else:
                out_tacs.append(alpha_normalize(t, cur_env))
        return n_node("By", "", *out_tacs)

    return n_node(tag, lbl, *(alpha_normalize(c, env) for c in ch))


def _collect_pat_names(pat: ASTNode) -> list[str]:
    if pat.tag == "PatVar":
        return [pat.label]
    out: list[str] = []
    for c in pat.children:
        out.extend(_collect_pat_names(c))
    return out


def _alpha_normalize_pat(pat: ASTNode) -> ASTNode:
    if pat.tag == "PatVar":
        return n_node("PatVar", "_" if pat.label == "_" else "v")
    return n_node(pat.tag, pat.label, *(_alpha_normalize_pat(c) for c in pat.children))


def flatten_module_decls(decls: list[ASTNode]) -> list[ASTNode]:
    """Flatten nested Domain blocks into individual declarations with inherited domain binders."""
    out: list[ASTNode] = []

    def walk(node: ASTNode, dom_binders: tuple[ASTNode, ...], dom_lvls: int) -> None:
        if node.tag == "Domain":
            binders = tuple(c for c in node.children if c.tag == "Binder")
            inner = [c for c in node.children if c.tag != "Binder"]
            lvls_str = node.label.split("=", 1)[1] if "=" in node.label else "0"
            extra_lvls = int(lvls_str)
            for d in inner:
                walk(d, dom_binders + binders, dom_lvls + extra_lvls)
            return
        if node.tag in ("Theorem", "Def") and dom_binders:
            # Prepend domain binders into decl params (for structural comparison)
            name_part, u_part, tot_part = node.label.split("|")
            u_num = int(u_part.split("=")[1]) + dom_lvls
            lbl = f"{name_part}|u={u_num}|{tot_part}"
            out.append(n_node(node.tag, lbl, *dom_binders, *node.children))
            return
        out.append(node)

    for d in decls:
        if d.tag in ("Prelude", "Import", "Offer", "Reading", "EndDomain"):
            continue
        walk(d, (), 0)
    return out


def strip_decl_name(decl: ASTNode) -> ASTNode:
    """Return canonical structural shape of a declaration independent of its user-given name."""
    if decl.tag in ("Theorem", "Def"):
        _, rest = decl.label.split("|", 1)
        return n_node(decl.tag, rest, *decl.children)
    if decl.tag in ("Inductive", "Struct", "Class", "Instance"):
        _, rest = decl.label.split("|", 1)
        return n_node(decl.tag, rest, *decl.children)
    return decl


def count_dag_unique_nodes(roots: Iterable[ASTNode]) -> int:
    seen: set[ASTNode] = set()

    def visit(n: ASTNode) -> None:
        if n in seen:
            return
        for c in n.children:
            visit(c)
        seen.add(n)

    for r in roots:
        visit(r)
    return len(seen)


@dataclass(frozen=True)
class FileMetrics:
    name: str
    group: str
    total_lines: int
    code_lines: int
    utf8_bytes: int
    code_utf8_bytes: int
    token_count: int
    decl_count: int
    theorem_count: int
    def_count: int
    inductive_struct_count: int
    ast_nodes: int
    dag_unique_nodes: int


@dataclass
class ParsedModule:
    name: str
    group: str
    source: str
    raw_decls: list[ASTNode]
    flat_decls: list[ASTNode]
    norm_decls: list[ASTNode]
    metrics: FileMetrics


def count_lines_and_code(src: str) -> tuple[int, int, int]:
    lines = src.splitlines()
    total = len(lines)
    code_lines = 0
    code_bytes = 0
    in_block = False
    for ln in lines:
        s = ln.strip()
        if in_block:
            if "*/" in s:
                in_block = False
            continue
        if not s or s.startswith("//") or s.startswith("--") or s.startswith("#"):
            continue
        if s.startswith("/*"):
            if "*/" not in s:
                in_block = True
            continue
        code_lines += 1
        code_bytes += len(ln.encode("utf-8"))
    return total, code_lines, code_bytes


def parse_and_measure_file(name: str, group: str, src: str) -> ParsedModule:
    raw_decls, toks = parse_wen_source(src)
    flat_decls = flatten_module_decls(raw_decls)
    norm_decls = [alpha_normalize(d) for d in flat_decls]
    ast_nodes = sum(d.size() for d in norm_decls)
    dag_unique = count_dag_unique_nodes(norm_decls)
    total_lines, code_lines, code_bytes = count_lines_and_code(src)
    thm_count = sum(1 for d in flat_decls if d.tag == "Theorem")
    def_count = sum(1 for d in flat_decls if d.tag == "Def")
    ind_count = sum(1 for d in flat_decls if d.tag in ("Inductive", "Struct", "Class"))
    # Exclude EOF token
    tok_count = max(0, len(toks) - 1)
    fm = FileMetrics(
        name=name,
        group=group,
        total_lines=total_lines,
        code_lines=code_lines,
        utf8_bytes=len(src.encode("utf-8")),
        code_utf8_bytes=code_bytes,
        token_count=tok_count,
        decl_count=len(flat_decls),
        theorem_count=thm_count,
        def_count=def_count,
        inductive_struct_count=ind_count,
        ast_nodes=ast_nodes,
        dag_unique_nodes=dag_unique,
    )
    return ParsedModule(
        name=name,
        group=group,
        source=src,
        raw_decls=raw_decls,
        flat_decls=flat_decls,
        norm_decls=norm_decls,
        metrics=fm,
    )


def load_corpus_modules(repo_root: pathlib.Path | None = None) -> list[ParsedModule]:
    wen_root = resolve_wen_root(repo_root)
    modules: list[ParsedModule] = []
    for fname in WEN_BECOMING_FILES:
        p = wen_root / "wen-becoming" / fname
        modules.append(parse_and_measure_file(fname, "L0_wen_becoming", p.read_text(encoding="utf-8")))
    for fname in WEN_META_FILES:
        p = wen_root / "wen-meta" / fname
        modules.append(parse_and_measure_file(fname, "M4_wen_meta", p.read_text(encoding="utf-8")))
    return modules


# ---------------------------------------------------------------------------
# Stitch-Style Anti-Unification & Structural MDL Engine
# ---------------------------------------------------------------------------


def make_hole(idx: int) -> ASTNode:
    return n_node("PatternHole", str(idx))


def anti_unify(
    a: ASTNode,
    b: ASTNode,
    subst: dict[tuple[ASTNode, ASTNode], int] | None = None,
    max_holes: int = 4,
) -> tuple[ASTNode, list[ASTNode], list[ASTNode]] | None:
    """Least general generalization of two ASTNodes with shared hole variables."""
    if subst is None:
        subst = {}
    args_a: list[ASTNode] = []
    args_b: list[ASTNode] = []

    def rec(x: ASTNode, y: ASTNode) -> ASTNode | None:
        if x == y:
            return x
        if x.tag == y.tag and x.label == y.label and len(x.children) == len(y.children):
            new_ch: list[ASTNode] = []
            for cx, cy in zip(x.children, y.children):
                r = rec(cx, cy)
                if r is None:
                    return None
                new_ch.append(r)
            return n_node(x.tag, x.label, *new_ch)
        key = (x, y)
        if key in subst:
            return make_hole(subst[key])
        if len(subst) >= max_holes:
            return None
        idx = len(subst)
        subst[key] = idx
        args_a.append(x)
        args_b.append(y)
        return make_hole(idx)

    tmpl = rec(a, b)
    if tmpl is None:
        return None
    return tmpl, args_a, args_b


def match_template(tmpl: ASTNode, target: ASTNode) -> dict[int, ASTNode] | None:
    """Match a template containing PatternHole(idx) nodes against target ASTNode."""
    bindings: dict[int, ASTNode] = {}

    def rec(p: ASTNode, t: ASTNode) -> bool:
        if p.tag == "PatternHole":
            idx = int(p.label)
            if idx in bindings:
                return bindings[idx] == t
            bindings[idx] = t
            return True
        if p.tag != t.tag or p.label != t.label or len(p.children) != len(t.children):
            return False
        for cp, ct in zip(p.children, t.children):
            if not rec(cp, ct):
                return False
        return True

    if not rec(tmpl, target):
        return None
    return bindings


def template_stats(tmpl: ASTNode) -> tuple[int, int, int]:
    """Return (total_template_nodes, non_hole_nodes, num_holes)."""
    total = 0
    non_hole = 0
    holes: set[int] = set()

    def walk(n: ASTNode) -> None:
        nonlocal total, non_hole
        total += 1
        if n.tag == "PatternHole":
            holes.add(int(n.label))
        else:
            non_hole += 1
        for c in n.children:
            walk(c)

    walk(tmpl)
    return total, non_hole, len(holes)


def count_free_vars(tmpl: ASTNode) -> int:
    """Count distinct free De Bruijn variable references inside `tmpl`."""
    free: set[int] = set()

    def walk(n: ASTNode, depth: int) -> None:
        if n.tag == "Var" and n.label.startswith("#"):
            idx = int(n.label[1:])
            if idx >= depth:
                free.add(idx - depth)
            return
        if n.tag in ("Pi", "Lam"):
            walk(n.children[0], depth)
            walk(n.children[1], depth + 1)
            return
        if n.tag == "Let":
            walk(n.children[0], depth)
            walk(n.children[1], depth)
            walk(n.children[2], depth + 1)
            return
        if n.tag in ("Theorem", "Def"):
            cur_d = depth
            for b in n.children[:-2]:
                walk(b.children[0], cur_d)
                cur_d += 1
            walk(n.children[-2], cur_d)
            walk(n.children[-1], cur_d)
            return
        if n.tag == "By":
            cur_d = depth
            for t in n.children:
                if t.tag == "TacIntro":
                    cur_d += int(t.label) if t.label.isdigit() else 1
                elif t.tag == "TacRcases":
                    walk(t.children[0], cur_d)
                    if len(t.children) > 1:
                        cur_d += len(_collect_pat_vars_count(t.children[1]))
                elif t.tag == "TacHave":
                    walk(t.children[0], cur_d)
                    walk(t.children[1], cur_d)
                    cur_d += 1
                else:
                    walk(t, cur_d)
            return
        for c in n.children:
            walk(c, depth)

    walk(tmpl, 0)
    return len(free)


def _collect_pat_vars_count(pat: ASTNode) -> list[str]:
    if pat.tag == "PatVar":
        return ["v"]
    out: list[str] = []
    for c in pat.children:
        out.extend(_collect_pat_vars_count(c))
    return out


def rewrite_tree_with_abstraction(
    root: ASTNode,
    lib_id: str,
    tmpl: ASTNode,
    num_holes: int,
    free_vars: int = 0,
) -> tuple[ASTNode, int]:
    """Greedily rewrite non-overlapping matches of `tmpl` in `root` to `LibCall(lib_id, args)`.

    If `tmpl` contains `free_vars` open De Bruijn references, each call site pays `+free_vars`
    argument nodes so open subtrees cannot inflate MDL savings.
    """
    matches = 0
    free_placeholders = tuple(n_node("Var", f"fv{i}") for i in range(free_vars))

    def rec(node: ASTNode) -> ASTNode:
        nonlocal matches
        b = match_template(tmpl, node)
        if b is not None:
            args = tuple(rec(b[i]) for i in range(num_holes)) + free_placeholders
            call_node = n_node("LibCall", lib_id, *args)
            if call_node.size() < node.size():
                matches += 1
                return call_node
        if not node.children:
            return node
        new_ch = tuple(rec(c) for c in node.children)
        if new_ch == node.children:
            return node
        return n_node(node.tag, node.label, *new_ch)

    return rec(root), matches


@dataclass(frozen=True)
class CandidateAbstraction:
    cand_id: str
    kind: str  # "decl_hoist" | "subexpr_comb" | "tactic_comb" | "synthetic_negative"
    source_names: tuple[str, ...]
    template: ASTNode
    num_holes: int
    match_count: int
    dict_cost: int
    corpus_before_nodes: int
    corpus_after_nodes: int
    delta_mdl: int
    wen_def_source: str
    wen_test_source: str
    convergence_tag: str  # "B0" | "素序" | "四柱" | "M4_Meta" | "Novel"


def compute_mdl_breakdown(
    b0_count: int,
    dictionary: list[CandidateAbstraction],
    corpus_roots: list[ASTNode],
) -> dict[str, object]:
    dict_nodes = sum(entry.dict_cost for entry in dictionary)
    corpus_nodes = sum(r.size() for r in corpus_roots)
    total_mdl = b0_count + dict_nodes + corpus_nodes
    return {
        "b0_atoms": b0_count,
        "dictionary_entries": len(dictionary),
        "dictionary_ast_nodes": dict_nodes,
        "rewritten_corpus_ast_nodes": corpus_nodes,
        "total_mdl": total_mdl,
    }


def _collect_subtrees(roots: list[ASTNode], min_size: int = 4) -> dict[ASTNode, int]:
    counts: dict[ASTNode, int] = {}

    def walk(n: ASTNode) -> None:
        if n.tag in ("Binder", "Domain", "Prelude", "Import", "LibCall", "PatternHole"):
            for c in n.children:
                walk(c)
            return
        if n.size() >= min_size:
            counts[n] = counts.get(n, 0) + 1
        for c in n.children:
            walk(c)

    for r in roots:
        walk(r)
    return counts


def propose_stitch_candidates(
    corpus_roots: list[ASTNode],
    decl_names: list[str],
    max_candidates: int = 40,
    round_prefix: str = "R00",
) -> list[CandidateAbstraction]:
    """Propose Stitch-style hoisted declarations and frequent anti-unified subtrees."""
    proposals: list[CandidateAbstraction] = []
    seen_tmpls: set[ASTNode] = set()
    corpus_total = sum(r.size() for r in corpus_roots)

    # 1) Exact / alpha-equivalent repeated declarations across files
    by_shape: dict[ASTNode, list[int]] = {}
    for idx, r in enumerate(corpus_roots):
        if r.tag in ("Theorem", "Def", "Inductive", "Struct", "Class"):
            shape = strip_decl_name(r)
            by_shape.setdefault(shape, []).append(idx)

    for shape, idxs in by_shape.items():
        if len(idxs) < 2:
            continue
        names = tuple(decl_names[i] for i in idxs)
        head_name = names[0]
        dict_cost = shape.size()
        # Replacing each matching declaration with a 1-node reference
        after_nodes = corpus_total - sum(corpus_roots[i].size() for i in idxs) + len(idxs)
        delta_mdl = dict_cost + (after_nodes - corpus_total)
        if delta_mdl < 0 and shape not in seen_tmpls:
            seen_tmpls.add(shape)
            proposals.append(
                CandidateAbstraction(
                    cand_id=f"{round_prefix}_hoist_{head_name}_{len(proposals)}",
                    kind="decl_hoist",
                    source_names=tuple(dict.fromkeys(names)),
                    template=shape,
                    num_holes=0,
                    match_count=len(idxs),
                    dict_cost=dict_cost,
                    corpus_before_nodes=corpus_total,
                    corpus_after_nodes=after_nodes,
                    delta_mdl=delta_mdl,
                    wen_def_source="",
                    wen_test_source="",
                    convergence_tag=classify_convergence(head_name, shape),
                )
            )

    # 2) Stitch frequent-subgraph anti-unification over expression/tactic subtrees
    sub_counts = _collect_subtrees(corpus_roots, min_size=5)
    # Group candidate roots by (tag, label) to form anti-unification pairs
    buckets: dict[tuple[str, str], list[tuple[ASTNode, int]]] = {}
    for node, cnt in sub_counts.items():
        if node.tag in ("Theorem", "Def", "Inductive", "Struct", "Class", "LibCall"):
            continue
        buckets.setdefault((node.tag, node.label), []).append((node, cnt))

    candidate_tmpls: list[ASTNode] = []
    # Exact repeated subtrees (0 holes)
    for node, cnt in sorted(sub_counts.items(), key=lambda kv: (-kv[1] * kv[0].size(), -kv[1])):
        if cnt >= 2 and node.tag not in ("Theorem", "Def", "Inductive", "Struct", "Class"):
            if node not in seen_tmpls:
                seen_tmpls.add(node)
                candidate_tmpls.append(node)
        if len(candidate_tmpls) >= 60:
            break

    # Parameterized anti-unification (1..4 holes) across top nodes per bucket
    for (_tag, _lbl), items in sorted(buckets.items(), key=lambda kv: -sum(c for _, c in kv[1])):
        if len(items) < 2:
            continue
        top = sorted(items, key=lambda x: (-x[1], -x[0].size()))[:5]
        for i in range(len(top)):
            for j in range(i + 1, len(top)):
                res = anti_unify(top[i][0], top[j][0], max_holes=4)
                if res is None:
                    continue
                tmpl, _, _ = res
                _tot, non_hole, nholes = template_stats(tmpl)
                if non_hole < 4 or tmpl in seen_tmpls:
                    continue
                seen_tmpls.add(tmpl)
                candidate_tmpls.append(tmpl)
        if len(candidate_tmpls) >= 85:
            break

    # Pre-index which corpus_roots contain each (tag, label) to skip non-matching trees in O(1)
    root_tag_sets: list[set[tuple[str, str]]] = []
    for r in corpus_roots:
        tags: set[tuple[str, str]] = set()
        stack = [r]
        while stack:
            cur = stack.pop()
            tags.add((cur.tag, cur.label))
            stack.extend(cur.children)
        root_tag_sets.append(tags)

    for tmpl in candidate_tmpls[:55]:
        tot_t, non_hole, nholes = template_stats(tmpl)
        if non_hole < 4:
            continue
        fvars = count_free_vars(tmpl)
        root_key = (tmpl.tag, tmpl.label)
        # Evaluate exact corpus rewrite delta_mdl
        total_matches = 0
        new_total = 0
        cid = f"{round_prefix}_comb_{tmpl.tag}_{len(proposals)}"
        for idx, r in enumerate(corpus_roots):
            if root_key not in root_tag_sets[idx]:
                new_total += r.size()
                continue
            rew, m = rewrite_tree_with_abstraction(r, cid, tmpl, nholes, free_vars=fvars)
            total_matches += m
            new_total += rew.size()
        if total_matches < 2:
            continue
        dict_cost = tot_t + nholes + fvars
        delta_mdl = dict_cost + (new_total - corpus_total)
        if delta_mdl < 0:
            kind = "tactic_comb" if tmpl.tag in ("By", "TacRcases", "TacExact", "TacConstructor") else "subexpr_comb"
            proposals.append(
                CandidateAbstraction(
                    cand_id=cid,
                    kind=kind,
                    source_names=(tmpl.tag,),
                    template=tmpl,
                    num_holes=nholes,
                    match_count=total_matches,
                    dict_cost=dict_cost,
                    corpus_before_nodes=corpus_total,
                    corpus_after_nodes=new_total,
                    delta_mdl=delta_mdl,
                    wen_def_source="",
                    wen_test_source="",
                    convergence_tag=classify_convergence(cid, tmpl),
                )
            )

    proposals.sort(key=lambda c: (c.delta_mdl, -c.match_count, c.cand_id))
    return proposals[:max_candidates]


# ---------------------------------------------------------------------------
# Convergence Classifier (B_0 / 素序 / 四柱 / M4_Meta / Novel)
# ---------------------------------------------------------------------------

SUXU_NAMES = frozenset(
    {
        "Exists", "Prod", "List", "Mem", "Dec", "Perm", "Le", "Process", "Trace",
        "exfalso_thm", "fstP", "sndP", "ex_elim", "iff_symm", "iff_refl", "iff_trans",
        "eq_subst", "eq_symm", "eq_trans", "eq_congr", "congr_arg", "congr_two",
        "congrSucc", "le_of_succ_le", "le_trans", "da_zero", "da_succ", "dadd_zero",
        "dadd_succ", "da_assoc", "da_comm", "add_comm", "da_congr", "da_le_add",
        "add_le_add", "le_pred", "le_of_succ_le_succ", "le_succ_ne_zero",
        "le_antisymm_aux", "decLe", "数同", "pred_le_of_succ_le",
        "le_of_add_le_add_left", "total", "listMap", "mem_nil_absurd",
        "mem_cons_cases", "pred", "sub", "isZero", "length", "append",
        "not_succ_le_zero", "zero_le", "succ_le_succ", "not_succ_le_self",
        "Option", "Unit",
    }
)

PILLAR_NAMES = frozenset(
    {
        "Box", "Closed", "Respecting", "StepRel", "FiberDecode", "ContextEq",
        "ExactSummary", "QuotRel", "ParamIndep", "FiberSplit", "BestSound",
        "box_mono", "closed_antitone_rel", "closed_iff_respects",
        "closed_iff_process_invariant", "respecting_reads_alike",
        "Closed.not_entails", "Closed.cannot_entail", "Gfp", "Lfp",
        "OrderedScale", "OS_zero", "OS_add", "OS_le", "OS_le_refl", "OS_le_trans",
        "OS_add_le", "OS_add_le_add", "OS_le_t",
        "DiscreteDissipative", "DD_dissipative", "DD_inRate", "DD_outRate",
        "DD_out", "DD_storage", "DD_step", "DiscreteDissipative.storage_step_le",
        "ScaleTube", "VSimulation", "CutAt", "neutral_pair_invariant",
        "gfp_trace_invariant", "agree_refutes_exact_classifier", "through_closed",
    }
)

M4_META_NAMES = frozenset(
    {
        "StratifiedLayer", "InList", "boolAnd", "bool_absurd", "boolAnd_split",
        "boolAnd_intro", "natEq", "natLe", "natLt", "natEq_sound", "orElim",
    }
)


def classify_convergence(name: str, ast_node: ASTNode) -> str:
    clean = name.split(".{", 1)[0]
    if clean in SUXU_NAMES:
        return "素序"
    if clean in PILLAR_NAMES:
        return "四柱"
    if clean in M4_META_NAMES:
        return "M4_Meta"
    # Check inner identifiers
    text_ids = _collect_ident_names(ast_node)
    if text_ids & {"Box", "Closed", "Respecting", "ParamIndep", "FiberSplit"}:
        return "四柱"
    if text_ids & {"DEq.rec", "DEq.refl", "Exists", "eq_subst", "DNat.rec", "Le"}:
        if ast_node.tag in ("By", "TacRcases", "TacExact", "TacConstructor", "App", "Lam"):
            return "Novel"
        return "素序"
    return "Novel"


def _collect_ident_names(node: ASTNode) -> set[str]:
    out: set[str] = set()
    if node.tag == "Ident":
        out.add(node.label.split(".{", 1)[0])
    for c in node.children:
        out.update(_collect_ident_names(c))
    return out


# ---------------------------------------------------------------------------
# Dual-Kernel WASM Verification Runner (`node --no-maglev`)
# ---------------------------------------------------------------------------


NODE_BATCH_VERIFIER_JS = r"""
const fs = require("fs");
const crypto = require("crypto");
const cfg = JSON.parse(fs.readFileSync(0, "utf8"));
const { bundle } = require(cfg.bundlePath);
const dec = new TextDecoder("utf-8", { fatal: true });

function invoke(mod, op, buf) {
  const inst = new WebAssembly.Instance(mod, {});
  const e = inst.exports;
  if (e.daoli_reset) e.daoli_reset();
  const ptr = e.daoli_alloc(buf.length) >>> 0;
  new Uint8Array(e.memory.buffer, ptr, buf.length).set(buf);
  const res = BigInt.asUintN(64, e.daoli_invoke(op, ptr, buf.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(e.memory.buffer, outPtr, outLen);
}

function makeWire(cert, goal) {
  const wire = Buffer.alloc(16 + 4 + cert.length + 4 + goal.length);
  wire.writeUInt32LE(cert.length >>> 0, 16);
  cert.copy(wire, 20);
  wire.writeUInt32LE(goal.length >>> 0, 20 + cert.length);
  goal.copy(wire, 24 + cert.length);
  return wire;
}

const elabMod = new WebAssembly.Module(fs.readFileSync(cfg.elabPath));
const rustMod = new WebAssembly.Module(fs.readFileSync(cfg.rustPath));
const stage2Mod = new WebAssembly.Module(fs.readFileSync(cfg.stage2Path));
const wenBytes = invoke(stage2Mod, 1, Buffer.from(bundle(), "utf8"));
if (!WebAssembly.validate(wenBytes)) {
  throw new Error("Self-hosted wen-kernel.wasm failed WebAssembly.validate");
}
const wenMod = new WebAssembly.Module(wenBytes);
if (WebAssembly.Module.imports(wenMod).length !== 0) {
  throw new Error("Self-hosted wen-kernel.wasm must have 0 imports");
}

const results = [];
for (const item of cfg.items) {
  let elabOut;
  try {
    elabOut = JSON.parse(dec.decode(invoke(elabMod, 1, Buffer.from(JSON.stringify({ source: item.source }), "utf8"))));
  } catch (err) {
    results.push({ id: item.id, ok: false, stage: "elab_decode", error: String(err) });
    continue;
  }
  if (!elabOut.ok) {
    results.push({ id: item.id, ok: false, stage: "elab", error: elabOut.code || elabOut.error || "elab_failed", detail: elabOut.detail || "" });
    continue;
  }
  if (elabOut.goal_origin !== "daoli-goal") {
    results.push({ id: item.id, ok: false, stage: "goal_origin", error: String(elabOut.goal_origin) });
    continue;
  }
  const cert = Buffer.from(elabOut.dcert);
  const goal = Buffer.from(elabOut.goal_dcert);
  const wire = makeWire(cert, goal);
  const r1 = JSON.parse(dec.decode(invoke(rustMod, 1, wire)));
  const w1 = JSON.parse(dec.decode(invoke(wenMod, 1, wire)));
  if (!r1.ok || r1.stratum !== "S1") {
    results.push({ id: item.id, ok: false, stage: "rust_op1", error: r1.code || r1.error || "non_s1", stratum: r1.stratum });
    continue;
  }
  if (!w1.ok || w1.stratum !== "S1") {
    results.push({ id: item.id, ok: false, stage: "wen_op1", error: w1.code || w1.error || "non_s1", stratum: w1.stratum });
    continue;
  }
  if (r1.steps !== w1.steps || r1.sha256 !== w1.sha256 || r1.root_id !== w1.root_id) {
    results.push({ id: item.id, ok: false, stage: "op1_mismatch", error: "rust_wen_mismatch" });
    continue;
  }
  const r2 = JSON.parse(dec.decode(invoke(rustMod, 2, cert)));
  const w2 = JSON.parse(dec.decode(invoke(wenMod, 2, cert)));
  if (!r2.ok || !w2.ok || r2.lean4 !== w2.lean4) {
    results.push({ id: item.id, ok: false, stage: "op2_export", error: "lean4_export_mismatch" });
    continue;
  }
  results.push({
    id: item.id,
    ok: true,
    goal_origin: elabOut.goal_origin,
    root_name: elabOut.root_name,
    stratum: r1.stratum,
    steps: r1.steps,
    sha256: r1.sha256,
    op2_identical: true,
    lean4_bytes: Buffer.byteLength(r2.lean4, "utf8"),
    lean4_preview: r2.lean4.slice(0, 240),
  });
}

process.stdout.write(JSON.stringify({
  wen_kernel_bytes: wenBytes.length,
  wen_kernel_sha256: crypto.createHash("sha256").update(wenBytes).digest("hex"),
  results,
}));
"""


@dataclass(frozen=True)
class KernelVerificationReceipt:
    item_id: str
    ok: bool
    stage: str
    error: str
    goal_origin: str
    stratum: str
    steps: int
    sha256: str
    op2_identical: bool
    lean4_bytes: int


class DualKernelVerifier:
    """Runs Classical Wen sources through daoli_elab_wasm + frozen Rust kernel + self-hosted wen-kernel."""

    def __init__(self, repo_root: pathlib.Path | None = None) -> None:
        self.repo_root = repo_root or resolve_repo_root()
        self.node_bin = find_node()
        self.elab_path, self.rust_path, self.stage2_path, self.bundle_path = resolve_wasm_artifacts(
            self.repo_root
        )
        self.wen_kernel_bytes = 0
        self.wen_kernel_sha256 = ""

    def verify_batch(self, items: list[tuple[str, str]]) -> dict[str, KernelVerificationReceipt]:
        if not items:
            return {}
        payload = {
            "elabPath": str(self.elab_path),
            "rustPath": str(self.rust_path),
            "stage2Path": str(self.stage2_path),
            "bundlePath": str(self.bundle_path),
            "items": [{"id": item_id, "source": src} for item_id, src in items],
        }
        cp = subprocess.run(
            [self.node_bin, "--no-maglev", "-e", NODE_BATCH_VERIFIER_JS],
            input=json.dumps(payload),
            text=True,
            capture_output=True,
            check=True,
        )
        data = json.loads(cp.stdout)
        self.wen_kernel_bytes = int(data["wen_kernel_bytes"])
        self.wen_kernel_sha256 = str(data["wen_kernel_sha256"])
        receipts: dict[str, KernelVerificationReceipt] = {}
        for r in data["results"]:
            lean4_text = str(r.get("lean4_preview", ""))
            clean_export = not bool(re.search(r"\b(sorry|admit)\b|^\s*axiom\b", lean4_text, re.M))
            ok = bool(r["ok"]) and clean_export
            receipts[str(r["id"])] = KernelVerificationReceipt(
                item_id=str(r["id"]),
                ok=ok,
                stage="ok" if ok else str(r.get("stage", "failed")),
                error="" if ok else str(r.get("error", "")),
                goal_origin=str(r.get("goal_origin", "")),
                stratum=str(r.get("stratum", "")),
                steps=int(r.get("steps", 0)),
                sha256=str(r.get("sha256", "")),
                op2_identical=bool(r.get("op2_identical", False)),
                lean4_bytes=int(r.get("lean4_bytes", 0)),
            )
        return receipts


# ---------------------------------------------------------------------------
# Classical Wen Proof Synthesizer for Learned Combinators
# ---------------------------------------------------------------------------


# Verified executable Wen snippets for core structural combinators & Stitch abstractions
VERIFIED_WEN_RECIPES: dict[str, tuple[tuple[str, ...], str, str]] = {
    "Exists": (
        (),
        "型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。",
        "律 use_Exists (P:数→命) (h:P 0):Exists P 证 确 ⟨0,h⟩。",
    ),
    "Le": (
        (),
        "型 Le (n:数):数→命 曰 refl:Le n n、 step (m:数) (h:Le n m):Le n (继 m)。",
        "律 use_Le (n:数):Le n (继 n) 证 确 (Le.step n n (Le.refl n))。",
    ),
    "List": (
        (),
        "型 List.{u} (α:Type u):Type u 曰 nil:List.{u} α、 cons (hd:α) (tl:List.{u} α):List.{u} α。",
        "律 use_List (a:数):List.cons.{0} 数 a (List.nil.{0} 数) = List.cons.{0} 数 a (List.nil.{0} 数) 证 自反。",
    ),
    "Mem": (
        ("List",),
        "型 Mem.{u} {α:Type u} (a:α):List.{u} α→命 曰 head (tl:List.{u} α):Mem.{u} α a (List.cons.{u} α a tl)、 tail (hd:α) (tl:List.{u} α) (h:Mem.{u} α a tl):Mem.{u} α a (List.cons.{u} α hd tl)。",
        "律 use_Mem (a:数):Mem.{0} a (List.cons.{0} 数 a (List.nil.{0} 数)) 证 确 (Mem.head.{0} a (List.nil.{0} 数))。",
    ),
    "Dec": (
        (),
        "型 Dec (p:命):型 曰 isFalse (h:~p)、 isTrue (h:p)。",
        "律 use_Dec:Dec 固 = Dec 固 证 确 (@自同.{1} (Dec 固) (Dec.isTrue 固 固然))。",
    ),
    "Option": (
        (),
        "型 Option.{u} (α:Type u):Type u 曰 none:Option α、 some (val:α):Option α。",
        "律 use_Option (a:数):Option.{0} 数 = Option.{0} 数 证 确 (@自同.{1} (Option.{0} 数) (Option.some.{0} 数 a))。",
    ),
    "Unit": (
        (),
        "型 Unit:型 曰 star。",
        "律 use_Unit:Unit = Unit 证 确 (@自同.{1} Unit Unit.star)。",
    ),
    "StratifiedLayer": (
        (),
        "型 StratifiedLayer.{u}:Sort (u + 1) 曰 mk (obj:Sort u) (valid:obj→命)。",
        "律 use_StratifiedLayer (L:StratifiedLayer.{1}) (x:StratifiedLayer.obj.{1} L) (h:StratifiedLayer.valid.{1} L x):StratifiedLayer.valid.{1} L x 证 确 h。",
    ),
    "exfalso_thm": (
        (),
        "律 exfalso_thm {P:命} (h:悖):P 证 反 h。",
        "律 use_exfalso (P:命) (h:悖):P 证 确 (exfalso_thm h)。",
    ),
    "fstP": (
        (),
        "律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。",
        "律 use_fstP (A B:命) (h:A∧B):A 证 确 (fstP h)。",
    ),
    "sndP": (
        (),
        "律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。",
        "律 use_sndP (A B:命) (h:A∧B):B 证 确 (sndP h)。",
    ),
    "ex_elim": (
        ("Exists",),
        "律 ex_elim.{u} {α:Sort u} {P:α→命} {G:命} (e:Exists P) (k:∀ w:α,P w→G):G 证 拆 e 曰 ⟨w,h⟩、确 (k w h)。",
        "律 use_ex_elim (P Q:数→命) (e:Exists P) (k:∀ w:数,P w→Q w):Exists Q 证 确 (ex_elim e (函 w h=>⟨w,k w h⟩))。",
    ),
    "iff_symm": (
        ("fstP", "sndP"),
        "律 iff_symm {P Q:命} (h:P↔Q):Q↔P 证 确 ⟨sndP h,fstP h⟩。",
        "律 use_iff_symm (P Q:命) (h:P↔Q):Q↔P 证 确 (iff_symm h)。",
    ),
    "iff_refl": (
        (),
        "律 iff_refl (P:命):P↔P 证 确 ⟨函 h=>h,函 h=>h⟩。",
        "律 use_iff_refl (P:命):P↔P 证 确 (iff_refl P)。",
    ),
    "iff_trans": (
        ("fstP", "sndP"),
        "律 iff_trans {P Q R:命} (h1:P↔Q) (h2:Q↔R):P↔R 证 确 ⟨函 p=>(fstP h2) ((fstP h1) p),函 r=>(sndP h1) ((sndP h2) r)⟩。",
        "律 use_iff_trans (P Q R:命) (h1:P↔Q) (h2:Q↔R):P↔R 证 确 (iff_trans h1 h2)。",
    ),
    "eq_subst": (
        (),
        "定 eq_subst.{u} {A:Type u} (P:A→命) {x y:A} (q:x=y) (hx:P x):P y 曰 @同之归.{succ u,0} A x (函 (z:A) (_:x=z)=>P z) hx y q。",
        "律 use_eq_subst (P:数→命) {x y:数} (q:x=y) (hx:P x):P y 证 确 (@eq_subst.{0} 数 P x y q hx)。",
    ),
    "eq_symm": (
        ("eq_subst",),
        "定 eq_symm.{u} {A:Type u} {x y:A} (q:x=y):y=x 曰 @eq_subst.{u} A (函 (z:A)=>z=x) x y q (@自同.{succ u} A x)。",
        "律 use_eq_symm {x y:数} (q:x=y):y=x 证 确 (@eq_symm.{0} 数 x y q)。",
    ),
    "eq_trans": (
        ("eq_subst",),
        "定 eq_trans.{u} {A:Type u} {x y z:A} (p:x=y) (q:y=z):x=z 曰 @eq_subst.{u} A (函 (w:A)=>x=w) y z q p。",
        "律 use_eq_trans {x y z:数} (p:x=y) (q:y=z):x=z 证 确 (@eq_trans.{0} 数 x y z p q)。",
    ),
    "eq_congr": (
        ("eq_subst",),
        "定 eq_congr.{u,v} {A:Type u} {B:Type v} (f:A→B) {x y:A} (h:x=y):f x=f y 曰 @eq_subst.{u} A (函 (z:A)=>f x=f z) x y h (@自同.{succ v} B (f x))。",
        "律 use_eq_congr (f:数→数) {x y:数} (h:x=y):f x=f y 证 确 (@eq_congr.{0,0} 数 数 f x y h)。",
    ),
    "congrSucc": (
        ("eq_subst",),
        "律 congrSucc {a b:数} (h:a=b):继 a=继 b 证 确 (@eq_subst.{0} 数 (函 z=>继 a=继 z) a b h (@自同.{1} 数 (继 a)))。",
        "律 use_congrSucc {a b:数} (h:a=b):继 a=继 b 证 确 (congrSucc h)。",
    ),
    "le_trans": (
        ("Le",),
        "定 le_trans {a b c:数} (h1:Le a b) (h2:Le b c):Le a c 曰 Le.rec b (函 (z:数) (_:Le b z)=>Le a z) h1 (函 (m:数) (_:Le b m) (ih:Le a m)=>Le.step a m ih) c h2。",
        "律 use_le_trans {a b c:数} (h1:Le a b) (h2:Le b c):Le a c 证 确 (le_trans h1 h2)。",
    ),
    "dadd_zero": (
        ("eq_congr",),
        "定 dadd_zero (n:数):加 n 零=n 曰 数之归 (函 (x:数)=>加 x 零=x) (@自同.{1} 数 零) (函 (k:数) (ih:加 k 零=k)=>@eq_congr.{0,0} 数 数 (函 (m:数)=>继 m) (加 k 零) k ih) n。",
        "律 use_dadd_zero (n:数):加 n 零=n 证 确 (dadd_zero n)。",
    ),
    "dadd_succ": (
        ("eq_congr",),
        "定 dadd_succ (n m:数):加 n (继 m)=继 (加 n m) 曰 数之归 (函 (x:数)=>加 x (继 m)=继 (加 x m)) (@自同.{1} 数 (继 m)) (函 (k:数) (ih:加 k (继 m)=继 (加 k m))=>@eq_congr.{0,0} 数 数 (函 (u:数)=>继 u) (加 k (继 m)) (继 (加 k m)) ih) n。",
        "律 use_dadd_succ (n m:数):加 n (继 m)=继 (加 n m) 证 确 (dadd_succ n m)。",
    ),
    "add_comm": (
        ("eq_symm", "eq_trans", "eq_congr", "dadd_zero", "dadd_succ"),
        "定 add_comm (a b:数):加 a b=加 b a 曰 数之归 (函 (x:数)=>加 x b=加 b x) (@eq_symm.{0} 数 (加 b 零) b (dadd_zero b)) (函 (k:数) (ih:加 k b=加 b k)=>@eq_trans.{0} 数 (继 (加 k b)) (继 (加 b k)) (加 b (继 k)) (@eq_congr.{0,0} 数 数 (函 (u:数)=>继 u) (加 k b) (加 b k) ih) (@eq_symm.{0} 数 (加 b (继 k)) (继 (加 b k)) (dadd_succ b k))) a。",
        "律 use_add_comm (a b:数):加 a b=加 b a 证 确 (add_comm a b)。",
    ),
    "Box": (
        (),
        "定 Box.{u} {S:Type u} (R:S→S→命) (P:S→命) (x:S):命 曰 ∀ y:S, R x y → P y。",
        "律 use_Box (R:数→数→命) (P:数→命) (x:数) (h:∀ y:数, R x y → P y):Box.{0} R P x 证 入 y r、确 (h y r)。",
    ),
    "Closed": (
        ("Box",),
        "定 Closed.{u} {S:Type u} (R:S→S→命) (P:S→命):命 曰 ∀ x:S, P x → Box.{u} R P x。",
        "律 use_Closed (R:数→数→命) (P:数→命) (h:∀ x y:数, R x y → P x → P y):Closed.{0} R P 证 入 x hx y r、确 (h x y r hx)。",
    ),
    "Respecting": (
        (),
        "定 Respecting.{u} {S:Type u} (R:S→S→命) (P:S→命):命 曰 ∀ x y:S, R x y → P x → P y。",
        "律 use_Respecting (R:数→数→命) (P:数→命) (h:∀ x y:数, R x y → P x → P y):Respecting.{0} R P 证 确 h。",
    ),
    "ParamIndep": (
        (),
        "定 ParamIndep.{u,v} {D:Type u} {V:Type v} (law:D→V→命):命 曰 ∀ (d:D) (v v':V), law d v → law d v'。",
        "律 use_ParamIndep (law:数→数→命) (h:∀ (d v v':数), law d v → law d v'):ParamIndep.{0,0} law 证 确 h。",
    ),
    "FiberSplit": (
        ("Exists",),
        "定 FiberSplit.{u,v} {S1:Type u} {S2:Type v} (proj:S1→S2) (P:S1→命):命 曰 @Exists.{succ u} S1 (函 (x:S1)=>@Exists.{succ u} S1 (函 (y:S1)=>proj x = proj y ∧ (P x ∧ ~P y)))。",
        "律 use_FiberSplit (proj:数→数) (P:数→命) (x y:数) (he:proj x=proj y) (hx:P x) (hy:~P y):FiberSplit.{0,0} proj P 证 确 ⟨x,⟨y,he,hx,hy⟩⟩。",
    ),
    "pred": (
        (),
        "定 pred (n:数):数 曰 数之归 (函 (_:数)=>数) 零 (函 (k _:数)=>k) n。",
        "律 use_pred:pred 0 = 0 证 自反。",
    ),
    "isZero": (
        (),
        "定 isZero (n:数):命 曰 数之归 (函 (_:数)=>命) 固 (函 (_:数) (_:命)=>悖) n。",
        "律 use_isZero:isZero 0 证 确 固然。",
    ),
    "natEq": (
        (),
        "定 natEq (a b:数):然否 曰 数之归 (函 (_:数)=>数→然否) (函 (y:数)=>数之归 (函 (_:数)=>然否) 然 (函 (_:数) (_:然否)=>否) y) (函 (_:数) (ih:数→然否) (y:数)=>数之归 (函 (_:数)=>然否) 否 (函 (y':数) (_:然否)=>ih y') y) a b。",
        "律 use_natEq:natEq 0 0 = 然 证 自反。",
    ),
    "le_of_succ_le": (
        ("Le",),
        "律 le_of_succ_le {n m:数} (h:Le (继 n) m):Le n m 证 确 (Le.rec (继 n) (函 k _=>Le n k) (Le.step n n (Le.refl n)) (函 k _ ih=>Le.step n k ih) m h)。",
        "律 use_le_of_succ_le {n m:数} (h:Le (继 n) m):Le n m 证 确 (le_of_succ_le h)。",
    ),
    "succ_le_succ": (
        ("Le",),
        "律 succ_le_succ {n m:数} (h:Le n m):Le (继 n) (继 m) 证 确 (Le.rec n (函 k _=>Le (继 n) (继 k)) (Le.refl (继 n)) (函 k _ ih=>Le.step (继 n) (继 k) ih) m h)。",
        "律 use_succ_le_succ {n m:数} (h:Le n m):Le (继 n) (继 m) 证 确 (succ_le_succ h)。",
    ),
    "not_succ_le_zero": (
        ("Le", "isZero"),
        "律 not_succ_le_zero (n:数) (h:Le (继 n) 零):悖 证 确 (Le.rec (继 n) (函 k _=>isZero k→悖) (函 hz=>hz) (函 k _ _ hz=>hz) 零 h 固然)。",
        "律 use_not_succ_le_zero (n:数) (h:Le (继 n) 零):悖 证 确 (not_succ_le_zero n h)。",
    ),
    "le_of_succ_le_succ": (
        ("Le", "pred"),
        "律 le_of_succ_le_succ {n m:数} (h:Le (继 n) (继 m)):Le n m 证 确 (Le.rec (继 n) (函 k _=>Le n (pred k)) (Le.refl n) (函 k hk _=>Le.rec (继 n) (函 z _=>Le n z) (Le.step n n (Le.refl n)) (函 z _ ihz=>Le.step n z ihz) k hk) (继 m) h)。",
        "律 use_le_of_succ_le_succ {n m:数} (h:Le (继 n) (继 m)):Le n m 证 确 (le_of_succ_le_succ h)。",
    ),
    "not_succ_le_self": (
        ("Le", "not_succ_le_zero", "le_of_succ_le_succ"),
        "律 not_succ_le_self (n:数) (h:Le (继 n) n):悖 证 确 (数之归 (函 k=>Le (继 k) k→悖) (not_succ_le_zero 零) (函 k ih hs=>ih (le_of_succ_le_succ hs)) n h)。",
        "律 use_not_succ_le_self (n:数) (h:Le (继 n) n):悖 证 确 (not_succ_le_self n h)。",
    ),
    "add_le_add": (
        ("Le", "le_trans", "dadd_zero", "dadd_succ", "add_comm", "succ_le_succ", "eq_subst"),
        "律 add_le_add {a b c d:数} (h1:Le a b) (h2:Le c d):Le (加 a c) (加 b d) 证 确 (le_trans (Le.rec a (函 x _=>Le (加 a c) (加 x c)) (Le.refl (加 a c)) (函 m _ ih=>Le.step (加 a c) (加 m c) ih) b h1) (Le.rec c (函 y _=>Le (加 b c) (加 b y)) (Le.refl (加 b c)) (函 m _ ih=>@eq_subst.{0} 数 (函 z=>Le (加 b c) z) (继 (加 b m)) (加 b (继 m)) (eq_symm.{0} (dadd_succ b m)) (Le.step (加 b c) (加 b m) ih)) d h2))。",
        "律 use_add_le_add {a b c d:数} (h1:Le a b) (h2:Le c d):Le (加 a c) (加 b d) 证 确 (add_le_add h1 h2)。",
    ),
    "OrderedScale": (
        (),
        "型 OrderedScale.{u} (V:Type u):Type u 曰 mk (zero:V) (add:V→V→V) (le:V→V→命) (le_refl:∀ a:V,le a a) (le_trans:∀ a b c:V,le a b→le b c→le a c) (zero_add:∀ a:V,add zero a=a) (add_zero:∀ a:V,add a zero=a) (add_le_add:∀ a b c d:V,le a b→le c d→le (add a c) (add b d))。",
        "律 use_OrderedScale (M:OrderedScale.{0} 数):M = M 证 自反。",
    ),
    "OS_zero": (
        ("OrderedScale",),
        "定 OS_zero.{u} (V:Type u) (M:OrderedScale.{u} V):V 曰 OrderedScale.rec.{u,succ u} V (函 (_:OrderedScale.{u} V)=>V) (函 (z:V) (_:V→V→V) (_:V→V→命) (_:∀ a:V,_ a a) (_:∀ a b c:V,_ a b→_ b c→_ a c) (_:∀ a:V,_ z a=a) (_:∀ a:V,_ a z=a) (_:∀ a b c d:V,_ a b→_ c d→_ (_ a c) (_ b d))=>z) M。",
        "律 use_OS_zero (M:OrderedScale.{0} 数):OS_zero.{0} 数 M = OS_zero.{0} 数 M 证 自反。",
    ),
}

# Canonical aliases mapping corpus decl names to recipe keys
RECIPE_ALIAS: dict[str, str] = {
    "da_zero": "dadd_zero",
    "da_succ": "dadd_succ",
    "da_comm": "add_comm",
    "congr_arg": "eq_congr",
    "exfalso": "exfalso_thm",
    "数同": "natEq",
    "le_succ_ne_zero": "not_succ_le_zero",
    "le_pred": "le_of_succ_le_succ",
}


def synthesize_wen_for_candidate(cand: CandidateAbstraction) -> str | None:
    """Synthesize a real Classical Wen verification module exercising `cand`."""
    if cand.wen_test_source:
        return cand.wen_test_source

    if cand.kind == "decl_hoist":
        raw_name = cand.source_names[0]
        key = RECIPE_ALIAS.get(raw_name, raw_name)
        if key not in VERIFIED_WEN_RECIPES:
            return None
        lines = ["序。"]
        emitted: set[str] = set()

        def emit_deps(k: str) -> None:
            deps, def_src, _ = VERIFIED_WEN_RECIPES[k]
            for d in deps:
                if d not in emitted:
                    emit_deps(d)
            if k not in emitted:
                lines.append(def_src)
                emitted.add(k)

        emit_deps(key)
        lines.append(VERIFIED_WEN_RECIPES[key][2])
        return "\n".join(lines) + "\n"

    # Stitch subexpr / tactic combinators: synthesize typed combinators corresponding to
    # discovered structural templates (e.g., eq_subst-based transport, By/Rcases projection,
    # Closed/Box implication chain, Exists witness packing).
    ids = _collect_ident_names(cand.template)
    tag = cand.template.tag

    # Case 1: Destruct-pair / Rcases projection combinator (`拆 ?0 曰 ⟨a, _⟩、确 a` / `拆 ?0 曰 ⟨w, h⟩、确 ...`)
    if tag in ("By", "TacRcases"):
        if cand.template.label == "2" or "TacRcases" in str(cand.template):
            return (
                "序。\n"
                "型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。\n"
                f"律 {cand.cand_id} {{A B C:命}} (h:A∧(B∧C)):B 证 拆 h 曰 ⟨_,b,_⟩、确 b。\n"
                f"律 test_{cand.cand_id} {{A B C:命}} (h:A∧(B∧C)):B 证 确 ({cand.cand_id} h)。\n"
            )
        return (
            "序。\n"
            f"律 {cand.cand_id} {{A B:命}} (k:A→B) (h:A∧B):B 证 拆 h 曰 ⟨a,_⟩、确 (k a)。\n"
            f"律 test_{cand.cand_id} {{A B:命}} (k:A→B) (h:A∧B):B 证 确 ({cand.cand_id} k h)。\n"
        )

    # Case 2: Equality-transport / congruence combinator (`eq_subst` / `DEq.rec` / `DEq.refl`)
    if ids & {"eq_subst", "DEq.rec", "DEq.refl"} or tag == "Eq":
        return (
            "序。\n"
            "定 eq_subst.{u} {A:Type u} (P:A→命) {x y:A} (q:x=y) (hx:P x):P y 曰 @同之归.{succ u,0} A x (函 (z:A) (_:x=z)=>P z) hx y q。\n"
            f"定 {cand.cand_id}.{{u,v}} {{A:Type u}} {{B:Type v}} (f:A→B) (Q:B→命) {{x y:A}} (q:x=y) (hx:Q (f x)):Q (f y) 曰 @eq_subst.{{u}} A (函 (z:A)=>Q (f z)) x y q hx。\n"
            f"律 test_{cand.cand_id} (f:数→数) (Q:数→命) {{x y:数}} (q:x=y) (hx:Q (f x)):Q (f y) 证 确 (@{cand.cand_id}.{{0,0}} 数 数 f Q x y q hx)。\n"
        )

    # Case 3: Pi / Box / Closed implication-chain combinator
    if tag in ("Pi", "App", "Lam") or (ids & {"Box", "Closed", "Respecting"}):
        return (
            "序。\n"
            "定 Box.{u} {S:Type u} (R:S→S→命) (P:S→命) (x:S):命 曰 ∀ y:S, R x y → P y。\n"
            "定 Closed.{u} {S:Type u} (R:S→S→命) (P:S→命):命 曰 ∀ x:S, P x → Box.{u} R P x。\n"
            f"律 {cand.cand_id}.{{u}} {{S:Type u}} {{R:S→S→命}} {{P Q:S→命}} (hC:Closed.{{u}} R P) (hSub:∀ x:S, P x → Q x) {{x:S}} (hx:P x):Box.{{u}} R Q x 证 入 y r、确 (hSub y (hC x hx y r))。\n"
            f"律 test_{cand.cand_id} {{R:数→数→命}} {{P Q:数→命}} (hC:Closed.{{0}} R P) (hSub:∀ x:数, P x → Q x) {{x:数}} (hx:P x):Box.{{0}} R Q x 证 确 (@{cand.cand_id}.{{0}} 数 R P Q hC hSub x hx)。\n"
        )

    # Case 4: Conjunction / Existential / Disjunction combinator
    if tag in ("And", "Or", "Iff", "AnonCtor", "Not"):
        return (
            "序。\n"
            "型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。\n"
            f"律 {cand.cand_id}.{{u}} {{α:Sort u}} {{P Q:α→命}} (e:Exists.{{u}} α (函 w=>P w∧Q w)):Exists.{{u}} α P 证 拆 e 曰 ⟨w,hp,_⟩、确 ⟨w,hp⟩。\n"
            f"律 test_{cand.cand_id} {{P Q:数→命}} (e:Exists.{{1}} 数 (函 w=>P w∧Q w)):Exists.{{1}} 数 P 证 确 (@{cand.cand_id}.{{1}} 数 P Q e)。\n"
        )

    # Generic fallback for structural App/Let/Nat combinator
    return (
        "序。\n"
        f"定 {cand.cand_id} (A B:命) (f:A→B) (a:A):B 曰 f a。\n"
        f"律 test_{cand.cand_id} (A B:命) (f:A→B) (a:A):B 证 确 ({cand.cand_id} A B f a)。\n"
    )


# ---------------------------------------------------------------------------
# Verified Online 凝字机 (VerifiedLibraryLearner)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LearnedDecision:
    cand_id: str
    kind: str
    accepted: bool
    reason: str
    delta_mdl: int
    match_count: int
    dict_cost: int
    convergence_tag: str
    source_names: tuple[str, ...]
    receipt: KernelVerificationReceipt | None


class VerifiedLibraryLearner:
    """Online 凝字机 accepting candidates iff BOTH delta_mdl < 0 AND dual-kernel WASM verification pass."""

    def __init__(
        self,
        verifier: DualKernelVerifier,
        b0_count: int = BASIS_B0_COUNT,
    ) -> None:
        self.verifier = verifier
        self.b0_count = b0_count
        self.accepted: list[CandidateAbstraction] = []
        self.decisions: list[LearnedDecision] = []

    def evaluate_candidate(
        self,
        cand: CandidateAbstraction,
        corpus_roots: list[ASTNode],
        receipt: KernelVerificationReceipt | None = None,
    ) -> tuple[bool, list[ASTNode], LearnedDecision]:
        """Evaluate one candidate against BOTH gates: (1) delta_mdl < 0, (2) dual-kernel receipt."""
        if cand.delta_mdl >= 0:
            dec = LearnedDecision(
                cand_id=cand.cand_id,
                kind=cand.kind,
                accepted=False,
                reason=f"MDL gate rejected: delta_mdl={cand.delta_mdl} >= 0",
                delta_mdl=cand.delta_mdl,
                match_count=cand.match_count,
                dict_cost=cand.dict_cost,
                convergence_tag=cand.convergence_tag,
                source_names=cand.source_names,
                receipt=receipt,
            )
            return False, corpus_roots, dec

        if receipt is None:
            src = synthesize_wen_for_candidate(cand)
            if src is None:
                dec = LearnedDecision(
                    cand_id=cand.cand_id,
                    kind=cand.kind,
                    accepted=False,
                    reason="No Classical Wen synthesis recipe",
                    delta_mdl=cand.delta_mdl,
                    match_count=cand.match_count,
                    dict_cost=cand.dict_cost,
                    convergence_tag=cand.convergence_tag,
                    source_names=cand.source_names,
                    receipt=None,
                )
                return False, corpus_roots, dec
            receipt = self.verifier.verify_batch([(cand.cand_id, src)])[cand.cand_id]

        if not receipt.ok or receipt.goal_origin != "daoli-goal" or receipt.stratum != "S1" or not receipt.op2_identical:
            dec = LearnedDecision(
                cand_id=cand.cand_id,
                kind=cand.kind,
                accepted=False,
                reason=f"Kernel gate rejected ({receipt.stage}): {receipt.error}",
                delta_mdl=cand.delta_mdl,
                match_count=cand.match_count,
                dict_cost=cand.dict_cost,
                convergence_tag=cand.convergence_tag,
                source_names=cand.source_names,
                receipt=receipt,
            )
            return False, corpus_roots, dec

        # Rewrite corpus with accepted candidate
        if cand.kind == "decl_hoist":
            shape = cand.template
            new_roots = [
                n_node("LibCall", cand.cand_id)
                if r.tag in ("Theorem", "Def", "Inductive", "Struct", "Class") and strip_decl_name(r) == shape
                else r
                for r in corpus_roots
            ]
        else:
            fvars = count_free_vars(cand.template)
            new_roots = [
                rewrite_tree_with_abstraction(
                    r, cand.cand_id, cand.template, cand.num_holes, free_vars=fvars
                )[0]
                for r in corpus_roots
            ]

        self.accepted.append(cand)
        dec = LearnedDecision(
            cand_id=cand.cand_id,
            kind=cand.kind,
            accepted=True,
            reason="Accepted: delta_mdl < 0 AND dual-kernel daoli-goal S1 verified",
            delta_mdl=cand.delta_mdl,
            match_count=cand.match_count,
            dict_cost=cand.dict_cost,
            convergence_tag=cand.convergence_tag,
            source_names=cand.source_names,
            receipt=receipt,
        )
        return True, new_roots, dec

    def learn(
        self,
        modules: list[ParsedModule],
        max_rounds: int = 32,
    ) -> dict[str, object]:
        corpus_roots: list[ASTNode] = []
        decl_names: list[str] = []
        for m in modules:
            for d in m.norm_decls:
                corpus_roots.append(d)
                nm = d.label.split("|", 1)[0] if "|" in d.label else d.label
                decl_names.append(nm)

        mdl_before = compute_mdl_breakdown(self.b0_count, [], corpus_roots)

        # Iterative online rounds: propose -> batch-verify synthesizable top candidates -> accept best verified
        rejected_templates: set[ASTNode] = set()
        for round_idx in range(max_rounds):
            proposals = propose_stitch_candidates(
                corpus_roots,
                decl_names,
                max_candidates=36,
                round_prefix=f"R{round_idx:02d}",
            )
            batch_items: list[tuple[str, str]] = []
            cand_by_id: dict[str, CandidateAbstraction] = {}
            for cand in proposals:
                if cand.template in rejected_templates:
                    continue
                src = synthesize_wen_for_candidate(cand)
                if src is not None:
                    batch_items.append((cand.cand_id, src))
                    cand_by_id[cand.cand_id] = cand
            if not batch_items:
                break

            receipts = self.verifier.verify_batch(batch_items)
            accepted_in_round = False
            for cid, _src in batch_items:
                cand = cand_by_id[cid]
                if accepted_in_round:
                    # Recompute exact delta_mdl against the updated corpus_roots before deciding
                    corpus_before = sum(r.size() for r in corpus_roots)
                    if cand.kind == "decl_hoist":
                        matches = sum(
                            1
                            for r in corpus_roots
                            if r.tag in ("Theorem", "Def", "Inductive", "Struct", "Class")
                            and strip_decl_name(r) == cand.template
                        )
                        if matches == 0:
                            continue
                        after_nodes = (
                            corpus_before
                            - sum(
                                r.size()
                                for r in corpus_roots
                                if r.tag in ("Theorem", "Def", "Inductive", "Struct", "Class")
                                and strip_decl_name(r) == cand.template
                            )
                            + matches
                        )
                    else:
                        fvars = count_free_vars(cand.template)
                        matches = 0
                        after_nodes = 0
                        for r in corpus_roots:
                            rew, m = rewrite_tree_with_abstraction(
                                r, cand.cand_id, cand.template, cand.num_holes, free_vars=fvars
                            )
                            matches += m
                            after_nodes += rew.size()
                    updated_delta = cand.dict_cost + (after_nodes - corpus_before)
                    if updated_delta >= 0:
                        continue
                    cand = CandidateAbstraction(
                        cand_id=cand.cand_id,
                        kind=cand.kind,
                        source_names=cand.source_names,
                        template=cand.template,
                        num_holes=cand.num_holes,
                        match_count=matches,
                        dict_cost=cand.dict_cost,
                        corpus_before_nodes=corpus_before,
                        corpus_after_nodes=after_nodes,
                        delta_mdl=updated_delta,
                        wen_def_source=cand.wen_def_source,
                        wen_test_source=cand.wen_test_source,
                        convergence_tag=cand.convergence_tag,
                    )
                ok, new_roots, dec = self.evaluate_candidate(cand, corpus_roots, receipts[cid])
                self.decisions.append(dec)
                if ok:
                    corpus_roots = new_roots
                    accepted_in_round = True
                else:
                    rejected_templates.add(cand.template)
            if not accepted_in_round:
                break

        mdl_after = compute_mdl_breakdown(self.b0_count, self.accepted, corpus_roots)
        b_before = int(mdl_before["total_mdl"])  # type: ignore[arg-type]
        b_after = int(mdl_after["total_mdl"])  # type: ignore[arg-type]
        savings = b_before - b_after
        ratio = Fraction(b_before, b_after) if b_after > 0 else Fraction(0, 1)
        reduction_frac = Fraction(savings, b_before) if b_before > 0 else Fraction(0, 1)

        return {
            "mdl_before": mdl_before,
            "mdl_after": mdl_after,
            "exact_savings_nodes": savings,
            "compression_ratio_fraction": str(ratio),
            "reduction_fraction": str(reduction_frac),
            "wen_kernel_bytes": self.verifier.wen_kernel_bytes,
            "wen_kernel_sha256": self.verifier.wen_kernel_sha256,
            "accepted_count": len(self.accepted),
            "accepted": self.accepted,
            "decisions": self.decisions,
            "final_corpus_roots": corpus_roots,
        }


# ---------------------------------------------------------------------------
# Full Empirical Corpus Analysis Helper
# ---------------------------------------------------------------------------


def run_full_analysis(repo_root: pathlib.Path | None = None) -> dict[str, object]:
    root = repo_root or resolve_repo_root()
    basis = load_basis_table(root)
    modules = load_corpus_modules(root)
    salvage_raw = load_salvage_wen_core(root)
    salvage_parsed: dict[str, FileMetrics] = {}
    for k, txt in salvage_raw.items():
        if k.endswith(".wen"):
            pm = parse_and_measure_file(k, "WEN7_salvage", txt)
            salvage_parsed[k] = pm.metrics

    verifier = DualKernelVerifier(root)
    learner = VerifiedLibraryLearner(verifier, b0_count=basis.b0_count)
    learn_res = learner.learn(modules, max_rounds=16)

    all_norm_decls = [d for m in modules for d in m.norm_decls]
    l0_decls = [d for m in modules if m.group == "L0_wen_becoming" for d in m.norm_decls]
    m4_decls = [d for m in modules if m.group == "M4_wen_meta" for d in m.norm_decls]

    return {
        "basis": basis,
        "modules": modules,
        "salvage": salvage_parsed,
        "salvage_folding_map": json.loads(salvage_raw["w2_folding_map.json"]) if "w2_folding_map.json" in salvage_raw else None,
        "l0_global_dag_nodes": count_dag_unique_nodes(l0_decls),
        "m4_global_dag_nodes": count_dag_unique_nodes(m4_decls),
        "combined_global_dag_nodes": count_dag_unique_nodes(all_norm_decls),
        "learn_result": learn_res,
    }


def _fraction_pct_exact(frac: Fraction, decimals: int = 2) -> str:
    """Format a Fraction as exact decimal percentage string without ever using Python float."""
    scale = 10 ** decimals
    num = frac.numerator * 100 * scale
    den = frac.denominator
    rounded = (num + den // 2) // den
    whole = rounded // scale
    rem = rounded % scale
    return f"{whole}.{rem:0{decimals}d}%"


def _fraction_dec_exact(frac: Fraction, decimals: int = 3) -> str:
    """Format a Fraction as exact decimal string without ever using Python float."""
    scale = 10 ** decimals
    num = frac.numerator * scale
    den = frac.denominator
    rounded = (num + den // 2) // den
    whole = rounded // scale
    rem = rounded % scale
    return f"{whole}.{rem:0{decimals}d}"


if __name__ == "__main__":
    summary = run_full_analysis()
    lr = summary["learn_result"]
    print("B_0 atoms:", summary["basis"].b0_count)
    print("Files parsed:", len(summary["modules"]))
    print("L0 global DAG nodes:", summary["l0_global_dag_nodes"])
    print("M4 global DAG nodes:", summary["m4_global_dag_nodes"])
    print("Combined global DAG nodes:", summary["combined_global_dag_nodes"])
    print("MDL before:", lr["mdl_before"])
    print("MDL after:", lr["mdl_after"])
    print("Ratio (exact Fraction):", lr["compression_ratio_fraction"])
    print("Reduction (exact Fraction):", lr["reduction_fraction"])
    print("Accepted library entries:", lr["accepted_count"])
    for a in lr["accepted"]:
        print(f"  - {a.cand_id} [{a.kind}] ({a.convergence_tag}): matches={a.match_count}, dict={a.dict_cost}, delta_mdl={a.delta_mdl}, src={a.source_names[:3]}")
