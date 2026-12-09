#!/usr/bin/env python3
"""Deterministic consistency validator for Phase 5 M5.0 (「文之全图」 / Daoli-Wen 2.0).

Pure Python 3.11+ stdlib, `-B -O`-safe:
- ZERO `assert` statements (`ast.Assert`).
- ZERO `float` literals or `float(...)` references.
- ZERO `__pycache__` writes when run with `python3 -B -O`.
"""
from __future__ import annotations

import argparse
import ast
import json
from pathlib import Path
import re
import sys
from typing import Any

DEFAULT_ROOT = Path(__file__).resolve().parents[2]

DAG_REL_PATH = Path("theories/becoming/results/data/daoli-glyph-dag.json")
WEN_REL_PATH = Path("theories/becoming/daoli/DAOLI-WEN-FULL-MAP.wen")
MD_REL_PATH = Path("theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md")
ZH_MD_REL_PATH = Path("theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md")
SOURCE_REL_PATH = Path("sources/15-codex-theory-conversations/2026-12-05-wen2-full-map-before-decoder.md")
TEST_REL_PATH = Path("tools/research/tests/test_wen2_full_map.py")
SELF_REL_PATH = Path("tools/research/validate_wen2_full_map.py")
LEAN_REL_DIR = Path("experiments/integrated-correction/general-framework/generative-basis/lean")

# Ground-truth constants from daoli-glyph-dag.json & NDB1 189-slot matrix
V25_SUBSTRATE_BUCKETS = (
    "structural_relators",
    "logic_combinators",
    "order_polarity",
    "finite_numerals",
    "unmapped_yet",
)
V26_EXT_BUCKETS = (
    "finite_numerals_extended",
    "normative_modals_fw2",
    "deixis_and_analogical",
    "inquiry_and_metalang",
    "causal_and_choice_verbs",
    "aspect_and_degree_operators",
    "formal_science_operators",
)
EXPECTED_ROOT_POINTERS_8 = tuple("合同分界入内序量")
EXPECTED_DER_POINTERS_34 = tuple("逆异并粗细真假未多少众单先后早晚仍已常终尽增减逾足容极外闭开通连高低")
EXPECTED_NEW_S1_84 = tuple(
    "映属含等"
    "是抑苟倘悖设"
    "任某俱兼体半"
    "因依使许阻被辄"
    "始今曾将永暂遂待再渐顿愈"
    "须固堪盖殆疑"
    "此彼他己旁向临隔跨沿归离近远"
    "也谓名矣焉耳曰"
    "何孰谁乌岂乎"
    "递迭"
    "略除滤"
    "反顺左右"
    "替换例"
    "域层"
    "倍级"
)
EXPECTED_NEW_NUM_6 = tuple("零五七八九十")
EXPECTED_FW2_5 = tuple("勿应宜欲敢")
EXPECTED_BANNED_NICKNAMES = tuple("克凯厄吕康斯泡洛箭铃阿马鸽")
EXPECTED_HIJACKED_9: dict[str, str] = {
    "退": "退相",
    "聚": "鞅聚",
    "破": "扰破",
    "显": "共显",
    "隐": "界隐",
    "实": "有限实",
    "源": "外源",
    "开": "补开",
    "易": "对易",
}
EXPECTED_HIJACKED_8: dict[str, str] = {k: v for k, v in EXPECTED_HIJACKED_9.items() if k != "实"}
EXPECTED_LIBERATED_8: frozenset[str] = frozenset({"间", "中", "实", "随", "共", "未", "先", "后"})

DEFAULT_IDIOM_DRIFT = frozenset({"东西", "马上", "左右"})

REQUIRED_REJECTION_CODES = (
    "E_FW1_CERT",
    "E_FW2_SMUGGLE",
    "E_FW2_DUAL_BARE",
    "E_FW2_UNKNOWN_DECL",
    "E_READ_IMPORT",
    "E_IDIOM_SPLIT",
    "E_GUITU_MISSING",
    "E_GUITU_ANCHOR_MISSING",
    "E_FIBER_COLLISION",
    "E_TIER_LEAK",
    "E_WALL3_UNDEC",
    "E_WALL4_STRATA",
    "E_CERT_ROOT_MISMATCH",
)

VALID_CLUSTERS = frozenset({"化", "形", "关", "合", "界"})
VALID_GRADES = frozenset({"G0", "G1", "G2", "G3", "G4", "G5", "G_dom", "G域"})
VALID_TIERS = frozenset({
    "素核",
    "算核",
    "试界",
    "空动",
    "界读",
    "Init_0ax",
    "Mathlib",
    "Empirical",
    "S3_EmptyDyn",
    "U",
})
ISOLATED_GUITU_TIERS = frozenset({"空动", "界读", "S3_EmptyDyn", "U"})
VALID_TAINTS = frozenset({"S1", "S2", "S3", "U"})
VALID_REGISTERS = frozenset({"理", "用", "向", "公"})
VALID_ROLES = frozenset({"本", "影", "构"})

# Opus P2-1: synced builtin exemption list (no bare uppercase single-letters P/R)
BUILTIN_WEN_ROMAN_TOKENS = frozenset({
    "Type",
    "Nat",
    "Prop",
    "Sort",
    "Bool",
    "True",
    "False",
    "G0",
    "G1",
    "G2",
    "G3",
    "G4",
    "G5",
    "G域",
    "S1",
    "S2",
    "S3",
    "U",
    "L0",
    "L1",
    "L2",
    "Init_0ax",
    "Mathlib",
    "Empirical",
    "S3_EmptyDyn",
    "MinGen11",
    "K_1",
    "K_2",
    "K_3",
    "K_4",
    "K_5",
    "K_6a",
    "K_6b",
    "K_6c",
    "PathA_Expansion",
    "PathB_DomainStub",
    *REQUIRED_REJECTION_CODES,
})

ROMAN_SYMBOL_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*$")
LOWER_BOUND_VAR_RE = re.compile(r"^[a-z][A-Za-z0-9_]*$")
STANDALONE_FOREIGN_TOKEN_RE = re.compile(
    r"(?<![\u4e00-\u9fffA-Za-z0-9_])"
    r"([A-Za-z\u00C0-\u024F\u1E00-\u1EFF\u0900-\u097F]"
    r"[A-Za-z0-9_\u00C0-\u024F\u1E00-\u1EFF\u0900-\u097F]*)"
    r"(?![\u4e00-\u9fffA-Za-z0-9_])"
)
NON_ASCII_FOREIGN_CHAR_RE = re.compile(r"[\u00C0-\u024F\u1E00-\u1EFF\u0900-\u097F]")

# Opus P1-3 & NB4 & Nits: right boundary prevents `当@今日` / `当@即应` bypasses;
# Zero-lexical-ban multi-fiber principle: context-closed compounds & explicit-Val `法` frames resolve cleanly.
ALLOWED_SPLIT_DANG_S1_RE = re.compile(r"当@(?:即|今)(?!\w|[\u4e00-\u9fff])")
ALLOWED_SPLIT_DANG_S3_RE = re.compile(r"当@(?:即|今|应)(?!\w|[\u4e00-\u9fff])")
CONTEXT_CLOSED_DANG_S1_RE = re.compile(
    r"(?:当且仅当|当此|当际|当下|当前|当时|适当|恰当|相当|当然|当选|当做|当作|当成|担当|稳当|得当|妥当)"
)
CONTEXT_CLOSED_FA_OR_S1_MODALS_RE = re.compile(
    r"(?:既欲[^;。\n]*?宜[^;。\n]*?勿|甲欲|知危而敢行|因果相应|相应|应对|适应|应之|器宜其境|相宜|适宜|勿使)"
)

# Opus P2-5 & P2-4: also catch `⊗`, prefix `偏正`/`K2精细`/`K3积合`/`C1偏正` (spaced & paren forms)
SPLIT_OP_RE = re.compile(r"^\s*([^\s▷∘⊗()\[\]{}]+)\s*(?:▷_fib|▷|∘|⊗)\s*([^\s▷∘⊗()\[\]{}]+)\s*$")
INLINE_SPLIT_RE = re.compile(r"([\u4e00-\u9fff])\s*(?:▷_fib|▷|∘|⊗)\s*([\u4e00-\u9fff])")
PREFIX_SPLIT_RE = re.compile(
    r"(?:偏正|K2精细|K3积合|C1偏正)\s*(?:\(\s*)?([^\s▷∘⊗(),，\[\]{}]+)(?:\s*[,，\s]\s*|\s+)([^\s▷∘⊗(),，\[\]{}]+)"
)
DHARMA_CI_RE = re.compile(
    r"(?<![\u4e00-\u9fffA-Za-z0-9_])dharma(?:@s\d)?(?![\u4e00-\u9fffA-Za-z0-9_])",
    re.IGNORECASE,
)
TACTIC_HEAD_START_RE = re.compile(r"^[ \t]*(?:·|归|确|引|施|分|改写|自反|算|化|得|链|决)(?![\u4e00-\u9fffA-Za-z0-9_])")

FORBIDDEN_BOARD_LINK_RE = re.compile(r"_process/board/(?:rows|closed)/")
MD_LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")

# P1-A: includes `系` and `尺`; matches after start, `;`, `\n`, or `{`; supports `类` & anon `例 :`
DECL_START_RE = re.compile(
    r"(?:^|[;\n{])[ \t]*(?:\[\s*(理|用|向|公)(?:\s*×\s*([本影构]))?\s*\][ \t]*)?"
    r"(律|函|型|构|类|例|系|尺|测|监|愿|读)"
    r"(?:[ \t]+([^\s:({曰\[=;]+)|(?=[ \t]*:))"
)
CHENG_HEADER_RE = re.compile(r"称\s*\[\s*(\d+)\s*\]\s*([^\n{};]+?)\s*曰\s*\{")
GUITU_HEADER_RE = re.compile(
    r"(?:\[\s*([^\]×\s]+)\s*×\s*([^\]\s]+)\s*\]\s*)?归图\s+([^\s{]+)\s*\{"
)
S3_MODAL_RE = re.compile(r"(?<![\u4e00-\u9fffA-Za-z0-9_])([应宜勿欲敢])")

LEAN_ANCHOR_FMT_RE = re.compile(r"^[A-Za-z_«»][A-Za-z0-9_.'«»]*(?:\.[A-Za-z_«»][A-Za-z0-9_.'«»]*)+$")
LEAN_DECL_LINE_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance)\s+([^\s()\[\]{}:]+)"
)


def load_idiom_drift_from_dag(dag_data: dict[str, Any] | None) -> frozenset[str]:
    """Dynamically load canonical `idiom_drift` words from `daoli-glyph-dag.json` (Opus P1-4)."""
    if not isinstance(dag_data, dict):
        return DEFAULT_IDIOM_DRIFT
    compounds = dag_data.get("compounds")
    if not isinstance(compounds, dict):
        return DEFAULT_IDIOM_DRIFT
    idiom_block = compounds.get("idiom_drift")
    if not isinstance(idiom_block, dict):
        return DEFAULT_IDIOM_DRIFT
    examples = idiom_block.get("canonical_examples")
    if not isinstance(examples, list):
        return DEFAULT_IDIOM_DRIFT
    words = {str(item.get("word", "")).strip() for item in examples if isinstance(item, dict) and item.get("word")}
    return frozenset(words) if words else DEFAULT_IDIOM_DRIFT


def scan_wen_comments_checked(text: str) -> tuple[str, list[str]]:
    """Strip `-- ...` and `/* ... */` comments with a single multiline-string-aware scanner (Opus P1), reporting unclosed strings/comments at EOF."""
    out: list[str] = []
    lex_errors: list[str] = []
    n = len(text)
    i = 0
    in_str = False
    escaped = False
    in_line_comment = False
    in_block_comment = False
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
        if in_block_comment:
            if ch == "*" and nxt == "/":
                in_block_comment = False
                out.extend((" ", " "))
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if in_str:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "*":
            in_block_comment = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    if in_str:
        lex_errors.append("E_LEX_UNCLOSED_STRING: unclosed string literal at EOF")
    if in_block_comment:
        lex_errors.append("E_LEX_UNCLOSED_COMMENT: unclosed /* block comment at EOF")
    return "".join(out), lex_errors


def strip_wen_comments(text: str) -> str:
    """Strip `-- ...` and `/* ... */` comments with a single multiline-string-aware scanner (Opus P1)."""
    stripped, _ = scan_wen_comments_checked(text)
    return stripped


def strip_wen_strings_and_comments(text: str) -> str:
    """Strip `--` comments and double-quoted string literals with 1-to-1 character offsets."""
    no_comments = strip_wen_comments(text)
    chars: list[str] = []
    in_str = False
    escaped = False
    for ch in no_comments:
        if escaped:
            escaped = False
            chars.append("\n" if ch == "\n" else " ")
            continue
        if ch == "\\" and in_str:
            escaped = True
            chars.append(" ")
            continue
        if ch == '"':
            in_str = not in_str
            chars.append(" ")
            continue
        if in_str:
            chars.append("\n" if ch == "\n" else " ")
        else:
            chars.append(ch)
    return "".join(chars)


def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean 4 nested `/- ... -/`, `-- ...`, and string literals while keeping newlines."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_str = False
    escaped = False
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
                out.extend((" ", " "))
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if in_str:
            if escaped:
                escaped = False
                out.append("\n" if ch == "\n" else " ")
            elif ch == "\\":
                escaped = True
                out.append(" ")
            elif ch == '"':
                in_str = False
                out.append(" ")
            else:
                out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def build_live_lean_full_decls(repo_root: Path) -> set[str]:
    """Index all live `Namespace.Decl` names under `experiments/integrated-correction/.../lean/`."""
    lean_root = repo_root / LEAN_REL_DIR
    full_decls: set[str] = set()
    if not lean_root.is_dir():
        return full_decls

    for path in lean_root.rglob("*.lean"):
        if ".lake" in path.parts:
            continue
        raw = path.read_text(encoding="utf-8", errors="ignore")
        cleaned = _strip_lean_comments_and_strings(raw)
        stack: list[tuple[str, list[str]]] = []
        for line in cleaned.splitlines():
            s = line.strip()
            if not s:
                continue
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.«»]+)", s)
            if m_ns:
                parts = [p.strip("«»") for p in m_ns.group(1).split(".") if p]
                stack.append(("ns", parts))
                continue
            m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.«»]+))?", s)
            if m_sec:
                parts = [p.strip("«»") for p in m_sec.group(1).split(".") if p] if m_sec.group(1) else []
                stack.append(("sec", parts))
                continue
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.«»]+))?$", s)
            if m_end and stack:
                stack.pop()
                continue
            m_decl = LEAN_DECL_LINE_RE.match(s)
            if m_decl:
                dname = m_decl.group(1).strip("«»")
                ns_parts = [part for kind, parts in stack if kind == "ns" for part in parts]
                full = ".".join(ns_parts + [dname]) if ns_parts else dname
                full_decls.add(full)
    return full_decls


def verify_guitu_lean_anchors(cards: list[dict[str, Any]], repo_root: Path) -> list[str]:
    """Verify every non-empty `归图` anchor is `Namespace.Decl` format and exists in live Lean 4 (Opus P1-1)."""
    lean_root = repo_root / LEAN_REL_DIR
    if not lean_root.is_dir():
        return [f"E_GUITU_ANCHOR_MISSING: live Lean root not found at {lean_root}"]

    full_decls = build_live_lean_full_decls(repo_root)
    errors: list[str] = []
    for card in cards:
        sym = card.get("symbol", "<unknown>")
        for anchor in card.get("anchors") or []:
            if not LEAN_ANCHOR_FMT_RE.match(anchor):
                errors.append(
                    f"E_GUITU_ANCHOR_MISSING: 归图 {sym} anchor {anchor!r} must be a full `Namespace.Decl` identifier"
                )
                continue
            if anchor not in full_decls:
                errors.append(
                    f"E_GUITU_ANCHOR_MISSING: 归图 {sym} anchor {anchor!r} not found in live Lean 4 declarations"
                )
    return errors


def _find_matching_brace(text: str, open_idx: int) -> int:
    """Find index of matching `}` starting from `{` at `open_idx`, or -1."""
    depth = 0
    in_str = False
    escaped = False
    i = open_idx
    while i < len(text):
        ch = text[i]
        if escaped:
            escaped = False
            i += 1
            continue
        if ch == "\\" and in_str:
            escaped = True
            i += 1
            continue
        if ch == '"':
            in_str = not in_str
            i += 1
            continue
        if not in_str:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    return i
        i += 1
    return -1


def check_global_brace_balance(cleaned_text: str) -> list[str]:
    """Check strict brace balance across string-and-comment-stripped `.wen` text."""
    errors: list[str] = []
    depth = 0
    line_no = 1
    for ch in cleaned_text:
        if ch == "\n":
            line_no += 1
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errors.append(f"E_WALL4_STRATA: stray closing brace `}}` at line {line_no}")
                return errors
    if depth != 0:
        errors.append(f"E_WALL4_STRATA: unbalanced braces in .wen specification (unclosed `{{` count={depth})")
    return errors


def extract_cheng_blocks(text: str) -> list[dict[str, Any]]:
    """Extract all `称[k] <Title> 曰 { ... }` blocks from `.wen` text."""
    blocks: list[dict[str, Any]] = []
    for match in CHENG_HEADER_RE.finditer(text):
        level = int(match.group(1))
        title = match.group(2).strip()
        open_idx = match.end() - 1
        close_idx = _find_matching_brace(text, open_idx)
        body = text[open_idx + 1 : close_idx] if close_idx != -1 else text[open_idx + 1 :]
        blocks.append({
            "level": level,
            "title": title,
            "start": match.start(),
            "open_idx": open_idx,
            "close_idx": close_idx,
            "body": body,
        })
    return blocks


def extract_guitu_cards(text: str) -> list[dict[str, Any]]:
    """Extract all `[Reg×Role]? 归图 <Sym> { ... }` cards, ignoring headers inside strings."""
    no_comments = strip_wen_comments(text)
    no_str_no_comments = strip_wen_strings_and_comments(text)
    cards: list[dict[str, Any]] = []
    for match in GUITU_HEADER_RE.finditer(no_str_no_comments):
        reg = match.group(1)
        role = match.group(2)
        symbol = match.group(3)
        open_idx = match.end() - 1
        close_idx = _find_matching_brace(no_str_no_comments, open_idx)
        body = no_comments[open_idx + 1 : close_idx] if close_idx != -1 else no_comments[open_idx + 1 :]
        body_no_str = (
            no_str_no_comments[open_idx + 1 : close_idx]
            if close_idx != -1
            else no_str_no_comments[open_idx + 1 :]
        )
        cards.append({
            "register": reg,
            "role": role,
            "symbol": symbol,
            "start": match.start(),
            "open_idx": open_idx,
            "close_idx": close_idx,
            "body": body,
            "body_no_str": body_no_str,
        })
    return cards


def _parse_guitu_fields(body: str) -> dict[str, str]:
    """Parse semicolon-delimited `key := value ;` assignments in a `归图` block."""
    fields: dict[str, str] = {}
    chunks: list[str] = []
    current: list[str] = []
    in_str = False
    escaped = False
    bracket_depth = 0
    for ch in body:
        if escaped:
            escaped = False
            current.append(ch)
            continue
        if ch == "\\" and in_str:
            escaped = True
            current.append(ch)
            continue
        if ch == '"':
            in_str = not in_str
            current.append(ch)
            continue
        if not in_str:
            if ch in "([{":
                bracket_depth += 1
            elif ch in ")]}" and bracket_depth > 0:
                bracket_depth -= 1
            elif ch == ";" and bracket_depth == 0:
                chunks.append("".join(current).strip())
                current = []
                continue
        current.append(ch)
    tail = "".join(current).strip()
    if tail:
        chunks.append(tail)

    for chunk in chunks:
        if ":=" not in chunk:
            continue
        k, v = chunk.split(":=", 1)
        fields[k.strip()] = v.strip()
    return fields


def _parse_string_list(raw: str) -> list[str] | None:
    """Parse a bracketed list literal like `["a", "b"]` or `[]` without eval."""
    s = raw.strip()
    if not (s.startswith("[") and s.endswith("]")):
        return None
    inner = s[1:-1].strip()
    if not inner:
        return []
    items: list[str] = []
    for m in re.finditer(r'"((?:[^"\\]|\\.)*)"', inner):
        items.append(m.group(1))
    if not items and inner:
        items = [part.strip() for part in inner.split(",") if part.strip()]
    return items


def _is_inline_han_lambda(no_str: str, start_pos: int) -> bool:
    """Return True iff `函` at `start_pos` has top-level (depth-0) `=>` before `:=` or `;` (Probe C)."""
    depth = 0
    i = start_pos
    n = len(no_str)
    while i < n:
        ch = no_str[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            if depth == 0:
                return False
            depth -= 1
        elif depth == 0:
            if ch == ";" or (ch == ":" and i + 1 < n and no_str[i + 1] == "="):
                return False
            if ch == "=" and i + 1 < n and no_str[i + 1] == ">":
                return True
        i += 1
    return False


def _find_decl_end(no_str: str, start_pos: int, max_bound: int) -> int:
    """Terminate non-`证` decls at first depth-0 `;`, and `证` decls when tactics end (Probe A)."""
    depth = 0
    has_proof = False
    i = start_pos
    while i < max_bound:
        ch = no_str[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            if depth == 0:
                return i
            depth -= 1
        elif depth == 0:
            if not has_proof and ch == "证":
                prev_ok = i == start_pos or not (
                    "\u4e00" <= no_str[i - 1] <= "\u9fff" or no_str[i - 1].isalnum() or no_str[i - 1] == "_"
                )
                next_ok = i + 1 >= max_bound or not (
                    "\u4e00" <= no_str[i + 1] <= "\u9fff" or no_str[i + 1].isalnum() or no_str[i + 1] == "_"
                )
                if prev_ok and next_ok:
                    # Only treat `证` as a proof block if preceded by `:=`
                    if ":=" in no_str[start_pos:i]:
                        has_proof = True
            elif ch == ";":
                if not has_proof:
                    return i + 1
                rest = no_str[i + 1 : max_bound].lstrip()
                if not rest or not TACTIC_HEAD_START_RE.match(rest):
                    return i + 1
        i += 1
    return max_bound


def _extract_top_level_decls(text: str) -> list[dict[str, Any]]:
    """Extract declarations stopping cleanly at depth-0 `;` / proof end / next header / `归图` / `}`."""
    no_comments = strip_wen_comments(text)
    no_str = strip_wen_strings_and_comments(text)

    cards = extract_guitu_cards(text)
    guitu_spans = [
        (c["start"], c["close_idx"] + 1 if c["close_idx"] != -1 else len(no_str))
        for c in cards
    ]

    def _in_guitu(pos: int) -> bool:
        return any(s <= pos <= e for s, e in guitu_spans)

    starts: list[tuple[int, str | None, str | None, str, str]] = []
    for m in DECL_START_RE.finditer(no_str):
        match_start = m.start()
        while match_start < m.end() and no_str[match_start] in ";\n{ \t":
            match_start += 1
        if _in_guitu(match_start):
            continue
        reg = m.group(1)
        role = m.group(2)
        kind = m.group(3)
        name = m.group(4) or ("<anon_instance>" if kind == "例" else "<unnamed>")

        if reg is None and kind == "函" and _is_inline_han_lambda(no_str, match_start):
            continue

        starts.append((match_start, reg, role, kind, name))

    boundary_positions = sorted(
        {item[0] for item in starts}
        | {c["start"] for c in cards}
        | {m.start() for m in CHENG_HEADER_RE.finditer(no_str)}
        | {m.start() for m in re.finditer(r"(?m)^[ \t]*卷[零一二三]", no_str)}
    )

    decls: list[dict[str, Any]] = []
    for start_pos, reg, role, kind, name in starts:
        max_bound = len(no_str)
        for bpos in boundary_positions:
            if bpos > start_pos:
                max_bound = bpos
                break
        end_pos = _find_decl_end(no_str, start_pos, max_bound)

        decls.append({
            "start": start_pos,
            "end": end_pos,
            "register": reg,
            "effective_register": reg or "理",
            "role": role,
            "kind": kind,
            "name": name,
            "raw_body": no_comments[start_pos:end_pos],
            "clean_body": no_str[start_pos:end_pos],
        })
    return decls


def _check_unrecognized_top_level_statements(text: str, decls: list[dict[str, Any]]) -> list[str]:
    """Reject unknown declaration heads or pre-declaration non-comment/non-`序`/non-`归图` statements."""
    no_str = strip_wen_strings_and_comments(text)
    chars = list(no_str)

    for m in re.finditer(r"(?m)^\s*序\s*;", no_str):
        for i in range(m.start(), m.end()):
            chars[i] = " "
    for c in extract_guitu_cards(text):
        end_i = c["close_idx"] + 1 if c["close_idx"] != -1 else len(no_str)
        for i in range(c["start"], end_i):
            chars[i] = " "
    for b in extract_cheng_blocks(no_str):
        for i in range(b["start"], b["open_idx"] + 1):
            chars[i] = " "
        if b["close_idx"] != -1:
            m_end = re.match(r"\s*\}\s*;", no_str[b["close_idx"] :])
            end_i = b["close_idx"] + (m_end.end() if m_end else 1)
            for i in range(b["close_idx"], end_i):
                chars[i] = " "
    for d in decls:
        for i in range(d["start"], d["end"]):
            chars[i] = " "

    leftover = "".join(chars)
    errors: list[str] = []
    for line_no, line in enumerate(leftover.splitlines(), start=1):
        stripped = line.strip()
        if stripped and not re.fullmatch(r"[;{}]+", stripped):
            errors.append(
                f"E_FW2_UNKNOWN_DECL: unrecognized declaration head or pre-declaration statement at line {line_no}: {stripped[:60]!r}"
            )
    return errors


def validate_dag_baseline(dag_data: dict[str, Any]) -> list[str]:
    """Verify alignment against `daoli-glyph-dag.json` (`v3.1.0`, `v3.0.0` `W3F1`, or `v2.6.0` baseline)."""
    errors: list[str] = []
    if not isinstance(dag_data, dict):
        return ["dag_data must be a JSON object"]

    schema_ver = str(dag_data.get("schema_version", "2.6.0"))
    roots = dag_data.get("roots")
    derived = dag_data.get("derived")
    ls = dag_data.get("lexical_substrate")
    if not isinstance(roots, list) or not isinstance(derived, list) or not isinstance(ls, dict):
        return ["dag_data missing roots, derived, or lexical_substrate"]

    if "unmapped_yet" not in ls or not str(ls.get("unmapped_yet", "")):
        errors.append("Rule 2 violation: lexical_substrate.unmapped_yet missing or empty")

    root_chars = {str(item.get("char", "")) for item in roots if isinstance(item, dict)}
    derived_chars = {str(item.get("char", "")) for item in derived if isinstance(item, dict)}

    if schema_ver.startswith("2."):
        if len(roots) != 30:
            errors.append(f"expected 30 roots, got {len(roots)}")
        if len(derived) != 223:
            errors.append(f"expected 223 derived entries, got {len(derived)}")

        v25_chars = "".join(
            str(ls.get("structural_relators", ls.get("pure_grammar", "")) if k == "structural_relators" else ls.get(k, ""))
            for k in V25_SUBSTRATE_BUCKETS
        )
        if len(v25_chars) != 54 or len(set(v25_chars)) != 54:
            errors.append(
                f"expected 54 unique v2.5 legacy substrate chars, got len={len(v25_chars)} unique={len(set(v25_chars))}"
            )
        if len(root_chars) != 30:
            errors.append(f"expected 30 distinct root chars, got {len(root_chars)}")
        if len(derived_chars) != 223:
            errors.append(f"expected 223 distinct derived chars, got {len(derived_chars)}")
        legacy_307 = set(v25_chars) | root_chars | derived_chars
        if len(legacy_307) != 307:
            errors.append(f"expected 307 disjoint legacy anchors (30+223+54), got {len(legacy_307)}")
        clean_52 = set(v25_chars) - {"当", "两"}
        if len(clean_52) != 52:
            errors.append(f"expected 52 clean legacy substrate chars, got {len(clean_52)}")
    elif schema_ver.startswith("3.0") or schema_ver.startswith("3.1"):
        is_v31 = schema_ver.startswith("3.1")
        ver_label = "v3.1.0" if is_v31 else "v3.0.0"
        expected_derived = 239 if is_v31 else 247
        expected_substrate = 162 if is_v31 else 154

        if len(roots) != 30 or len(root_chars) != 30:
            errors.append(f"expected 30 distinct roots in {ver_label}, got len={len(roots)} distinct={len(root_chars)}")
        if len(derived) != expected_derived or len(derived_chars) != expected_derived:
            errors.append(
                f"expected {expected_derived} distinct derived in {ver_label}, got len={len(derived)} distinct={len(derived_chars)}"
            )

        if "pure_grammar" in ls:
            errors.append(f"{ver_label} lexical_substrate must replace legacy 'pure_grammar' with 'structural_relators'")
        structural_relators = str(ls.get("structural_relators", ""))
        if len(structural_relators) != 15 or "当" in structural_relators:
            errors.append(
                f"expected structural_relators length 15 without bare `当` in {ver_label}, got len={len(structural_relators)} value={structural_relators!r}"
            )
        if is_v31:
            reg = dag_data.get("structural_operator_registry")
            expected_reg_chars = set(structural_relators) | {"而"}
            if not isinstance(reg, list) or len(reg) != 16:
                errors.append(f"{ver_label} structural_operator_registry must have 16 entries")
            else:
                reg_chars = {str(e.get("char", "")) for e in reg if isinstance(e, dict)}
                if reg_chars != expected_reg_chars:
                    errors.append(f"{ver_label} structural_operator_registry coverage mismatch")
        if ls.get("unmapped_yet") != "如":
            errors.append(f"expected {ver_label} unmapped_yet == '如', got {ls.get('unmapped_yet')!r}")

        v25_chars = "".join(
            str(ls.get("structural_relators", ls.get("pure_grammar", "")) if k == "structural_relators" else ls.get(k, ""))
            for k in V25_SUBSTRATE_BUCKETS
        )
        v26_ext_all = "".join(str(ls.get(k, "")) for k in V26_EXT_BUCKETS)
        substrate_all = v25_chars + v26_ext_all
        if len(substrate_all) != expected_substrate or len(set(substrate_all)) != expected_substrate:
            errors.append(
                f"expected {expected_substrate} unique substrate chars in {ver_label}, "
                f"got len={len(substrate_all)} unique={len(set(substrate_all))}"
            )
        closed_vocab = root_chars | derived_chars | set(substrate_all)
        if len(closed_vocab) != 431:
            errors.append(
                f"expected 431 closed vocabulary chars in {ver_label} (30+{expected_derived}+{expected_substrate}), got {len(closed_vocab)}"
            )

        compounds = dag_data.get("compounds") or {}
        role_entries = (
            roots
            + derived
            + list(compounds.get("reduplicatives") or [])
            + list(compounds.get("structural_compounds") or [])
        )
        roles_seen = {item.get("role") for item in role_entries if isinstance(item, dict)}
        if "map" in roles_seen:
            errors.append(f"{ver_label} schema must retire legacy `role: 'map'` in favor of `'invariant'`")
        if "invariant" not in roles_seen:
            errors.append(f"{ver_label} schema missing `role: 'invariant'` entries")

        cr = dag_data.get("classical_reductions") or {}
        grade_a = cr.get("a_grade_consensus") if isinstance(cr, dict) else []
        fouze = [e for e in (grade_a or []) if isinstance(e, dict) and e.get("source") == "否则"]
        if not fouze:
            errors.append(f"{ver_label} classical_reductions.a_grade_consensus missing `否则`")
        else:
            for e in fouze:
                if "否" in str(e.get("target", "")):
                    errors.append(f"{ver_label} `否则` reduction contains out-of-vocab `否`: {e.get('target')!r}")

        sm = dag_data.get("slot_matrix_189")
        if not isinstance(sm, dict):
            errors.append(f"{ver_label} missing slot_matrix_189")
        else:
            acct = sm.get("slot_accounting") or {}
            expected_acct = {
                "clean_v25_substrate_excl_dang_liang": 52,
                "root_pointers": 8,
                "der_pointers": 34,
                "new_s1": 84,
                "new_num": 6,
                "new_s3_fw2": 5,
                "total_189_slots": 189,
            }
            for k, val in expected_acct.items():
                if acct.get(k) != val:
                    errors.append(f"slot_matrix_189.slot_accounting.{k} expected {val}, got {acct.get(k)!r}")
            ptrs = sm.get("cross_layer_pointers") or {}
            if tuple(ptrs.get("root_pointers_8") or ()) != EXPECTED_ROOT_POINTERS_8:
                errors.append("slot_matrix_189.cross_layer_pointers.root_pointers_8 mismatch")
            if tuple(ptrs.get("der_pointers_34") or ()) != EXPECTED_DER_POINTERS_34:
                errors.append("slot_matrix_189.cross_layer_pointers.der_pointers_34 mismatch")

        clean_52 = (set(v25_chars) | {"当"}) - {"当", "两"}
        if len(clean_52) != 52:
            errors.append(f"expected 52 clean legacy v2.5 substrate chars, got {len(clean_52)}")
    else:
        errors.append(f"unsupported schema_version: {schema_ver!r}")
        return errors

    fw2 = dag_data.get("fw2_dual_guard")
    if not isinstance(fw2, dict):
        errors.append("missing fw2_dual_guard object")
    else:
        entries = fw2.get("entries")
        if not isinstance(entries, list) or len(entries) != 17:
            errors.append(
                f"expected 17 fw2_dual_guard.entries, got {len(entries) if isinstance(entries, list) else 'invalid'}"
            )
        else:
            slot_bases: set[str] = set()
            for entry in entries:
                if not isinstance(entry, dict):
                    errors.append("invalid non-dict entry in fw2_dual_guard.entries")
                    continue
                sid = str(entry.get("slot_id", ""))
                base_sid = re.sub(r"[ab]$", "", sid)
                if base_sid:
                    slot_bases.add(base_sid)
            expected_slots = {f"FW2-{i:02d}" for i in range(1, 17)}
            if slot_bases != expected_slots:
                errors.append(
                    f"FW2 slot coverage mismatch: missing={sorted(expected_slots - slot_bases)} extra={sorted(slot_bases - expected_slots)}"
                )

        if fw2.get("normative_modals_fw2") != "勿应宜欲敢":
            errors.append(f"normative_modals_fw2 mismatch: {fw2.get('normative_modals_fw2')!r}")
        fw2_desc = str(fw2.get("description", ""))
        if "禁词" in fw2_desc or "禁止裸用" in fw2_desc:
            errors.append("fw2_dual_guard.description retains lexical-ban framing")
        if isinstance(entries, list):
            for entry in entries:
                if isinstance(entry, dict):
                    rule_txt = str(entry.get("disambiguation_rule", ""))
                    if "禁词" in rule_txt or "禁止在 Stratum-1 def_expr 裸用" in rule_txt:
                        errors.append(
                            f"fw2_dual_guard[{entry.get('char')!r}] retains lexical-ban framing"
                        )

        dang = fw2.get("dang_three_way_split")
        if not isinstance(dang, dict):
            errors.append("missing fw2_dual_guard.dang_three_way_split")
        else:
            expected_dang = {"iff": "即", "now": "今", "deontic_O": "应"}
            for role_key, target_char in expected_dang.items():
                sub = dang.get(role_key)
                actual = sub.get("replacement") if isinstance(sub, dict) else None
                if actual != target_char:
                    errors.append(f"当 3-way split mismatch for {role_key}: expected {target_char}, got {actual!r}")

    hijack = dag_data.get("domain_hijack_registry")
    if not isinstance(hijack, dict):
        errors.append("missing domain_hijack_registry")
    else:
        h_entries = hijack.get("entries")
        expected_hijack = EXPECTED_HIJACKED_8 if schema_ver.startswith("3.1") else EXPECTED_HIJACKED_9
        if not isinstance(h_entries, list) or len(h_entries) != len(expected_hijack):
            errors.append(
                f"expected {len(expected_hijack)} domain_hijack_registry.entries, "
                f"got {len(h_entries) if isinstance(h_entries, list) else 'invalid'}"
            )
        else:
            found_hijack = {
                str(e.get("hijacked_glyph", "")): str(e.get("canonical_domain_alias", ""))
                for e in h_entries
                if isinstance(e, dict)
            }
            for glyph, alias in expected_hijack.items():
                if found_hijack.get(glyph) != alias:
                    errors.append(
                        f"hijacked glyph {glyph!r} alias mismatch: expected {alias!r}, got {found_hijack.get(glyph)!r}"
                    )
        if schema_ver.startswith("3.1"):
            lib_entries = hijack.get("substrate_liberations")
            if not isinstance(lib_entries, list):
                errors.append("v3.1.0 domain_hijack_registry missing substrate_liberations list")
            else:
                lib_chars = {str(e.get("glyph", "")) for e in lib_entries if isinstance(e, dict)}
                if lib_chars != EXPECTED_LIBERATED_8:
                    errors.append(
                        f"v3.1.0 substrate_liberations mismatch: missing={sorted(EXPECTED_LIBERATED_8 - lib_chars)} "
                        f"extra={sorted(lib_chars - EXPECTED_LIBERATED_8)}"
                    )

    root_8 = set(EXPECTED_ROOT_POINTERS_8)
    if not root_8.issubset(root_chars):
        errors.append(f"missing ROOT pointers from roots: {sorted(root_8 - root_chars)}")

    v26_ext_chars = set("".join(str(ls.get(k, "")) for k in V26_EXT_BUCKETS))
    der_34 = set(EXPECTED_DER_POINTERS_34)
    if schema_ver.startswith("3.1"):
        liberated_der = {"未", "先", "后"}
        der_31 = der_34 - liberated_der
        if not der_31.issubset(derived_chars):
            errors.append(f"missing DER pointers from v3.1.0 derived: {sorted(der_31 - derived_chars)}")
        if not liberated_der.issubset(v26_ext_chars):
            errors.append(f"missing liberated DER pointers from v3.1.0 substrate: {sorted(liberated_der - v26_ext_chars)}")
    elif not der_34.issubset(derived_chars):
        errors.append(f"missing DER pointers from derived: {sorted(der_34 - derived_chars)}")
    new_s1_84 = set(EXPECTED_NEW_S1_84)
    if not new_s1_84.issubset(v26_ext_chars):
        errors.append(f"missing [NEW-S1] 84 chars from v2.6 substrate: {sorted(new_s1_84 - v26_ext_chars)}")

    new_num_6 = set(EXPECTED_NEW_NUM_6)
    num_ext = set(str(ls.get("finite_numerals_extended", "")))
    if not new_num_6.issubset(num_ext):
        errors.append(f"missing [NEW-NUM] 6 chars from finite_numerals_extended: {sorted(new_num_6 - num_ext)}")

    fw2_5 = set(EXPECTED_FW2_5)
    if set(str(ls.get("normative_modals_fw2", ""))) != fw2_5:
        errors.append("normative_modals_fw2 bucket does not equal 勿应宜欲敢")

    buckets = (
        ("clean_52", clean_52),
        ("root_8", root_8),
        ("der_34", der_34),
        ("new_s1_84", new_s1_84),
        ("new_num_6", new_num_6),
        ("fw2_5", fw2_5),
    )
    matrix_189: set[str] = set()
    for name, bset in buckets:
        overlap = matrix_189 & bset
        if overlap:
            errors.append(f"189-slot matrix collision in {name}: {sorted(overlap)}")
        matrix_189 |= bset
    if len(matrix_189) != 189:
        errors.append(f"expected 189-slot matrix union size 189, got {len(matrix_189)}")

    banned = set(str(dag_data.get("banned_nicknames", "")))
    if "莫" in banned:
        errors.append("banned_nicknames must not ban classical `莫`")
    if len(banned) != 13 or set(EXPECTED_BANNED_NICKNAMES) != banned:
        errors.append(
            f"banned_nicknames mismatch: expected 13 Western phonetic nicknames, got {sorted(banned)}"
        )
    banned_collision = matrix_189 & banned
    if banned_collision:
        errors.append(f"189-slot matrix collides with banned_nicknames: {sorted(banned_collision)}")

    return errors


def validate_guitu_cards(
    text: str,
    *,
    repo_root: Path | None = None,
) -> tuple[list[str], list[dict[str, Any]]]:
    """Validate all `归图` cards, live Lean anchors, `P1-B` parameterized `def`, and `卷一`–`卷三` tokens."""
    errors: list[str] = []
    cards = extract_guitu_cards(text)
    parsed_cards: list[dict[str, Any]] = []

    if not cards:
        errors.append("E_GUITU_MISSING: no 归图 cards found in .wen file")
        return errors, parsed_cards

    seen_symbols: set[str] = set()
    for card in cards:
        sym = card["symbol"]
        reg = card["register"]
        role = card["role"]
        if card["close_idx"] == -1:
            errors.append(f"unclosed 归图 card block for {sym}")
            continue
        if reg not in VALID_REGISTERS or role not in VALID_ROLES:
            errors.append(f"归图 {sym}: missing or invalid [Reg×Role] header [{reg}×{role}]")
        if not ROMAN_SYMBOL_RE.match(sym):
            errors.append(
                f"归图 {sym}: primary identifier must be ASCII Roman ^[A-Z][A-Za-z0-9_]*$ (diacritics/native scripts go in native := [...])"
            )
        if sym in seen_symbols:
            errors.append(f"归图 {sym}: duplicate symbol definition")
        seen_symbols.add(sym)

        fields = _parse_guitu_fields(card["body"])
        cluster = fields.get("cluster", "")
        grade = fields.get("grade", "")
        tier = fields.get("tier", "")
        taint = fields.get("taint", "")
        path_kind = fields.get("path", "")

        if cluster not in VALID_CLUSTERS:
            errors.append(f"归图 {sym}: invalid or missing cluster {cluster!r}")
        if grade not in VALID_GRADES:
            errors.append(f"归图 {sym}: invalid or missing grade {grade!r}")
        if tier not in VALID_TIERS:
            errors.append(f"归图 {sym}: invalid or missing tier {tier!r}")
        if taint not in VALID_TAINTS:
            errors.append(f"归图 {sym}: invalid or missing taint {taint!r}")

        if path_kind == "PathA_Expansion":
            def_expr = fields.get("def", "").strip()
            if not def_expr:
                errors.append(f"归图 {sym}: PathA_Expansion requires non-empty `def := ...`")
            elif not def_expr.lstrip().startswith("函"):
                errors.append(
                    f"归图 {sym}: PathA_Expansion `def :=` must start with parameterized `函 ... => ...` (P2-1)"
                )
        elif path_kind == "PathB_DomainStub":
            axioms = _parse_string_list(fields.get("axioms_added", ""))
            if not axioms or not all(a.strip() for a in axioms):
                errors.append(
                    f"归图 {sym}: PathB_DomainStub requires non-empty `axioms_added := [...]` with non-empty strings"
                )
            if not fields.get("countermodel", "").strip():
                errors.append(f"归图 {sym}: PathB_DomainStub requires non-empty `countermodel`")
            if not fields.get("failure_boundary", "").strip():
                errors.append(f"归图 {sym}: PathB_DomainStub requires non-empty `failure_boundary`")
            host_only = fields.get("host_lean_only", "").strip()
            if host_only not in ("true", "false"):
                errors.append(
                    f"归图 {sym}: PathB_DomainStub requires boolean `host_lean_only := true | false`, got {host_only!r}"
                )
        else:
            errors.append(
                f"归图 {sym}: path must be PathA_Expansion or PathB_DomainStub, got {path_kind!r}"
            )

        anchors_raw = fields.get("anchors")
        if anchors_raw is None:
            anchors_raw = fields.get("lean_anchors")
        anchors = _parse_string_list(anchors_raw) if anchors_raw is not None else None
        if anchors is None:
            errors.append(f"归图 {sym}: missing `anchors := [...]` field")
        else:
            if (
                reg in ("向", "公")
                or taint in ("S3", "U")
                or tier in ISOLATED_GUITU_TIERS
            ) and len(anchors) > 0:
                code = "E_READ_IMPORT" if (reg == "公" or taint == "U" or tier in ("界读", "U")) else "E_FW2_SMUGGLE"
                errors.append(
                    f"{code}: 归图 {sym} with reg={reg!r}/tier={tier!r}/taint={taint!r} must have anchors := [], got {anchors!r}"
                )
            if grade == "G5" and taint in ("S1", "S2") and len(anchors) > 0:
                errors.append(
                    f"E_FW2_SMUGGLE: 归图 {sym} with grade='G5' and taint={taint!r} cannot carry non-empty anchors {anchors!r}"
                )

        parsed_cards.append({
            "symbol": sym,
            "register": reg,
            "role": role,
            "taint": taint,
            "tier": tier,
            "grade": grade,
            "fields": fields,
            "anchors": anchors or [],
            "start": card["start"],
            "close_idx": card["close_idx"],
            "body_no_str": card["body_no_str"],
        })

    if repo_root is not None:
        errors.extend(verify_guitu_lean_anchors(parsed_cards, repo_root))

    # Scan non-归图 code (卷一–卷三) for unregistered Roman or diacritic/Devanagari tokens (P2-1 consistent [a-z][A-Za-z0-9_]*)
    no_str = strip_wen_strings_and_comments(text)
    masked = no_str
    for card in sorted(cards, key=lambda c: c["start"], reverse=True):
        end_idx = card["close_idx"] + 1 if card["close_idx"] != -1 else len(masked)
        masked = masked[: card["start"]] + (" " * (end_idx - card["start"])) + masked[end_idx:]

    for m in STANDALONE_FOREIGN_TOKEN_RE.finditer(masked):
        tok = m.group(1)
        if tok.lower() == "dharma":
            errors.append(
                f"E_FW2_DUAL_BARE: `{tok}` cannot be used directly in L0-L2; desugar to `律` or `义`"
            )
            continue
        if tok in BUILTIN_WEN_ROMAN_TOKENS or tok in seen_symbols:
            continue
        if LOWER_BOUND_VAR_RE.match(tok):
            continue
        if NON_ASCII_FOREIGN_CHAR_RE.search(tok):
            errors.append(
                f"E_GUITU_MISSING: non-ASCII / diacritic foreign token `{tok}` must use ASCII Roman identifier via `归图`"
            )
        else:
            errors.append(
                f"E_GUITU_MISSING: unregistered foreign symbol `{tok}` used outside `归图` registration"
            )

    # P2 & P2-1: Check DHARMA_CI_RE / lowercase dharma BEFORE bound-var exemption; no uppercase exemption
    for card in parsed_cards:
        def_expr = card["fields"].get("def", "")
        if not def_expr:
            continue
        def_clean = strip_wen_strings_and_comments(def_expr)
        if DHARMA_CI_RE.search(def_clean):
            errors.append(
                f"E_FW2_DUAL_BARE: 归图 {card['symbol']} `def` uses `Dharma`/`dharma` directly; desugar to `律` or `义`"
            )
        for m in STANDALONE_FOREIGN_TOKEN_RE.finditer(def_clean):
            tok = m.group(1)
            if tok.lower() == "dharma":
                continue
            if tok in BUILTIN_WEN_ROMAN_TOKENS or tok in seen_symbols:
                continue
            if LOWER_BOUND_VAR_RE.match(tok):
                continue
            errors.append(
                f"E_GUITU_MISSING: 归图 {card['symbol']} `def` references unregistered symbol `{tok}`"
            )

    return errors, parsed_cards


def validate_wall4_stratification(text: str) -> list[str]:
    """Enforce Wall 4 L_{n+1} -> L_n stratification, NB8 称[k] brace integrity, and no unstratified self-truth."""
    errors: list[str] = []
    cleaned = strip_wen_strings_and_comments(text)

    errors.extend(check_global_brace_balance(cleaned))

    if "不自谓者" in cleaned:
        errors.append("E_WALL4_STRATA: unstratified self-truth predicate `不自谓者` is forbidden")

    blocks = extract_cheng_blocks(cleaned)
    l0_chars = list(cleaned)
    for blk in blocks:
        end = blk["close_idx"] + 1 if blk["close_idx"] != -1 else len(cleaned)
        for idx in range(blk["start"], end):
            l0_chars[idx] = " "
    l0_text = "".join(l0_chars)

    for m in re.finditer(r"(称|码|真)\s*\[\s*(\d+)\s*\]", l0_text):
        head_tok = m.group(1)
        ref_level = int(m.group(2))
        errors.append(
            f"E_WALL4_STRATA: L0 object level cannot reference `{head_tok}[{ref_level}]` (stratum self/upward reference forbidden)"
        )

    outer_blocks: list[dict[str, Any]] = []
    for blk in sorted(blocks, key=lambda b: b["start"]):
        is_nested = any(
            ob["open_idx"] < blk["start"] and (ob["close_idx"] == -1 or blk["start"] < ob["close_idx"])
            for ob in outer_blocks
        )
        if not is_nested:
            outer_blocks.append(blk)

    for blk in outer_blocks:
        if blk["close_idx"] == -1:
            continue
        after = cleaned[blk["close_idx"] + 1 :]
        m_semi = re.match(r"^\s*;", after)
        if not m_semi:
            errors.append(
                f"E_WALL4_STRATA: 称[{blk['level']}] {blk['title']} closing `}}` must be followed by `;`"
            )
            continue
        rest = after[m_semi.end() :].lstrip()
        if rest and not re.match(r"^(?:称\s*\[\s*\d+\s*\]|卷)", rest):
            snippet = rest.splitlines()[0][:40]
            errors.append(
                f"E_WALL4_STRATA: unexpected token after 称[{blk['level']}] `}} ;` ({snippet!r}); only 称[...], 卷..., or EOF allowed"
            )

    for blk in blocks:
        k = blk["level"]
        title = blk["title"]
        if blk["close_idx"] == -1:
            errors.append(f"E_WALL4_STRATA: unclosed 称[{k}] {title} block")
            continue
        if k < 1:
            errors.append(f"E_WALL4_STRATA: 称[{k}] {title} must have level >= 1")
        body = blk["body"]
        for m in re.finditer(r"(称|码|真)\s*\[\s*(\d+)\s*\]", body):
            head_tok = m.group(1)
            ref_level = int(m.group(2))
            if ref_level >= k:
                errors.append(
                    f"E_WALL4_STRATA: 称[{k}] {title} references {head_tok}[{ref_level}] (>= {k}); only levels < {k} allowed"
                )
    return errors


def _ident_pat(name: str) -> re.Pattern[str]:
    return re.compile(rf"(?<![\u4e00-\u9fffA-Za-z0-9_]){re.escape(name)}(?![\u4e00-\u9fffA-Za-z0-9_])")


def _body_without_decl_head(decl: dict[str, Any]) -> str:
    """Return `clean_body` excluding the declaration's own head/name so self-naming doesn't loop."""
    body = decl["clean_body"]
    name = decl["name"]
    if name in ("<anon_instance>", "<unnamed>"):
        return body
    pos = body.find(name)
    if pos == -1:
        return body
    return body[pos + len(name) :]


def validate_fw2_guards(text: str) -> list[str]:
    """Enforce Firewall 2 (`独 ⊭`), transitive S3/U taint propagation, and multi-fiber context-scoped FW2 guards."""
    errors: list[str] = []
    _, lex_errors = scan_wen_comments_checked(text)
    errors.extend(lex_errors)

    guitu_errors, parsed_cards = validate_guitu_cards(text)
    for err in guitu_errors:
        if err.startswith(("E_FW2_SMUGGLE", "E_READ_IMPORT")):
            errors.append(err)

    decls = _extract_top_level_decls(text)
    errors.extend(_check_unrecognized_top_level_statements(text, decls))

    initial_s3: set[str] = {"生生之向"}
    initial_u: set[str] = {"道可道之读"}

    for card in parsed_cards:
        if card["taint"] == "S3" or card["register"] == "向" or card["tier"] in ("空动", "S3_EmptyDyn"):
            initial_s3.add(card["symbol"])
        if card["taint"] == "U" or card["register"] == "公" or card["tier"] in ("界读", "U"):
            initial_u.add(card["symbol"])

    for decl in decls:
        if decl["kind"] == "愿":
            initial_s3.add(decl["name"])
            if decl["effective_register"] in ("理", "用"):
                errors.append(
                    f"E_FW2_SMUGGLE: 愿 `{decl['name']}` cannot carry S1/S2 register [{decl['effective_register']}]"
                )
            anchor_m = re.search(r"(?:lean_)?anchors\s*:=\s*(\[[^\]]*\])", decl["raw_body"])
            if anchor_m:
                parsed = _parse_string_list(anchor_m.group(1))
                if parsed:
                    errors.append(
                        f"E_FW2_SMUGGLE: 愿 `{decl['name']}` carries non-empty lean_anchors: {parsed!r}"
                    )
        elif decl["kind"] == "读":
            initial_u.add(decl["name"])
            if decl["effective_register"] in ("理", "用", "向"):
                errors.append(
                    f"E_READ_IMPORT: 读 `{decl['name']}` cannot carry non-U register [{decl['effective_register']}]"
                )
        elif decl["name"] not in ("<anon_instance>", "<unnamed>"):
            if decl["effective_register"] == "向":
                initial_s3.add(decl["name"])
            elif decl["effective_register"] == "公":
                initial_u.add(decl["name"])

    # P1-A: Fixed-point transitive taint propagation across declarations and 归图 `def :=`
    s3_symbols = set(initial_s3)
    u_symbols = set(initial_u)
    changed = True
    while changed:
        changed = False
        for decl in decls:
            dname = decl["name"]
            if dname in ("<anon_instance>", "<unnamed>"):
                continue
            rhs = _body_without_decl_head(decl)
            if dname not in u_symbols:
                for u_sym in sorted(u_symbols):
                    if _ident_pat(u_sym).search(rhs):
                        u_symbols.add(dname)
                        changed = True
                        break
            if dname not in s3_symbols:
                rhs_scoped = CONTEXT_CLOSED_FA_OR_S1_MODALS_RE.sub(" ", rhs)
                if "当@应" in rhs or S3_MODAL_RE.search(rhs_scoped):
                    s3_symbols.add(dname)
                    changed = True
                else:
                    for s3_sym in sorted(s3_symbols):
                        if _ident_pat(s3_sym).search(rhs):
                            s3_symbols.add(dname)
                            changed = True
                            break

        for card in parsed_cards:
            sym = card["symbol"]
            def_expr = card["fields"].get("def", "")
            if not def_expr:
                continue
            def_clean = strip_wen_strings_and_comments(def_expr)
            if sym not in u_symbols:
                for u_sym in sorted(u_symbols):
                    if _ident_pat(u_sym).search(def_clean):
                        u_symbols.add(sym)
                        changed = True
                        break
            if sym not in s3_symbols:
                def_scoped = CONTEXT_CLOSED_FA_OR_S1_MODALS_RE.sub(" ", def_clean)
                if "当@应" in def_clean or S3_MODAL_RE.search(def_scoped):
                    s3_symbols.add(sym)
                    changed = True
                else:
                    for s3_sym in sorted(s3_symbols):
                        if _ident_pat(s3_sym).search(def_clean):
                            s3_symbols.add(sym)
                            changed = True
                            break

    # Check 归图 `def :=` expressions for bare/ambiguous `当`, unconditioned S3 modals, and cross-stratum S3/U refs
    for card in parsed_cards:
        def_expr = card["fields"].get("def", "")
        if not def_expr:
            continue
        def_clean = strip_wen_strings_and_comments(def_expr)
        is_s3_card = card["taint"] == "S3" or card["register"] == "向" or card["tier"] in ("空动", "S3_EmptyDyn")
        is_u_card = card["taint"] == "U" or card["register"] == "公" or card["tier"] in ("界读", "U")
        allowed_dang = ALLOWED_SPLIT_DANG_S3_RE if is_s3_card else ALLOWED_SPLIT_DANG_S1_RE
        def_no_dang = allowed_dang.sub("", CONTEXT_CLOSED_DANG_S1_RE.sub(" ", def_clean))
        if "当" in def_no_dang:
            errors.append(
                f"E_FW2_DUAL_BARE: ambiguous/unscoped `当` inside 归图 {card['symbol']} `def :=` (use context-closed S1/S2/法 or explicit split)"
            )
        if not is_s3_card:
            def_scoped = CONTEXT_CLOSED_FA_OR_S1_MODALS_RE.sub(" ", def_clean)
            modal_m = S3_MODAL_RE.search(def_scoped)
            if modal_m:
                errors.append(
                    f"E_FW2_DUAL_BARE: non-S3 归图 {card['symbol']} `def :=` uses unconditioned S3 modal `{modal_m.group(1)}` (P1-A)"
                )
        if DHARMA_CI_RE.search(def_clean):
            errors.append(
                f"E_FW2_DUAL_BARE: 归图 {card['symbol']} `def :=` uses `Dharma`/`dharma` directly; desugar to `律` or `义`"
            )
        if not is_s3_card and not is_u_card:
            for s3_sym in sorted(s3_symbols):
                if s3_sym != card["symbol"] and _ident_pat(s3_sym).search(def_clean):
                    errors.append(
                        f"E_FW2_SMUGGLE: 归图 {card['symbol']} `def :=` references S3 symbol `{s3_sym}`"
                    )
        if not is_u_card:
            for u_sym in sorted(u_symbols):
                if u_sym != card["symbol"] and _ident_pat(u_sym).search(def_clean):
                    errors.append(
                        f"E_READ_IMPORT: 归图 {card['symbol']} `def :=` references U symbol `{u_sym}`"
                    )

    # Check all declarations across `律/函/型/构/类/例/系/尺/测/监` (with optional RegisterHdr defaulting to 理/S1)
    for decl in decls:
        if decl["kind"] not in ("律", "函", "型", "构", "类", "例", "系", "尺", "测", "监"):
            continue
        reg = decl["effective_register"]
        dname = decl["name"]
        rhs = _body_without_decl_head(decl)

        if reg in ("理", "用", "向"):
            for u_sym in sorted(u_symbols):
                if u_sym != dname and _ident_pat(u_sym).search(rhs):
                    errors.append(
                        f"E_READ_IMPORT: [{reg}] {decl['kind']} `{dname}` illegally imports U symbol `{u_sym}`"
                    )

            if DHARMA_CI_RE.search(rhs):
                errors.append(
                    f"E_FW2_DUAL_BARE: [{reg}] {decl['kind']} `{dname}` uses `Dharma`/`dharma` directly; desugar to `律` or `义`"
                )

        if reg in ("理", "用"):
            for s3_sym in sorted(s3_symbols):
                if s3_sym != dname and _ident_pat(s3_sym).search(rhs):
                    errors.append(
                        f"E_FW2_SMUGGLE: [{reg}] {decl['kind']} `{dname}` illegally references S3 symbol `{s3_sym}`"
                    )

            rhs_scoped = CONTEXT_CLOSED_FA_OR_S1_MODALS_RE.sub(" ", rhs)
            modal_m = S3_MODAL_RE.search(rhs_scoped)
            if modal_m:
                errors.append(
                    f"E_FW2_DUAL_BARE: [{reg}] {decl['kind']} `{dname}` uses unconditioned S3 modal `{modal_m.group(1)}` without explicit-Val/S1 fiber scope"
                )

            dang_checked = ALLOWED_SPLIT_DANG_S1_RE.sub("", CONTEXT_CLOSED_DANG_S1_RE.sub(" ", rhs))
            if "当" in dang_checked:
                errors.append(
                    f"E_FW2_DUAL_BARE: [{reg}] {decl['kind']} `{dname}` uses ambiguous/unscoped `当` (require context-closed S1/S2/法 or 当@即/当@今)"
                )
        elif reg == "向":
            dang_checked = ALLOWED_SPLIT_DANG_S3_RE.sub("", CONTEXT_CLOSED_DANG_S1_RE.sub(" ", rhs))
            if "当" in dang_checked:
                errors.append(
                    f"E_FW2_DUAL_BARE: [{reg}] {decl['kind']} `{dname}` uses ambiguous/unscoped `当` (require context-closed form or 当@即/当@今/当@应)"
                )

    # Line-level check for stray ambiguous/unscoped 当 outside declarations & 归图 cards (1-to-1 offsets)
    cleaned = strip_wen_strings_and_comments(text)
    masked_chars = list(cleaned)
    for card in extract_guitu_cards(text):
        if card["close_idx"] != -1:
            for idx in range(card["start"], card["close_idx"] + 1):
                if masked_chars[idx] != "\n":
                    masked_chars[idx] = " "
    without_guitu = "".join(masked_chars)
    s3_spans = [(d["start"], d["end"]) for d in decls if d["effective_register"] == "向"]
    offset = 0
    for line_no, line in enumerate(without_guitu.splitlines(keepends=True), start=1):
        line_start = offset
        line_end = offset + len(line)
        offset = line_end
        in_s3 = any(s < line_end and line_start < e for s, e in s3_spans)
        allowed_re = ALLOWED_SPLIT_DANG_S3_RE if in_s3 else ALLOWED_SPLIT_DANG_S1_RE
        stripped_line = allowed_re.sub("", CONTEXT_CLOSED_DANG_S1_RE.sub(" ", line))
        if "当" in stripped_line:
            errors.append(
                f"E_FW2_DUAL_BARE: ambiguous/unscoped `当` at line {line_no} (require context-closed S1/S2/法 or 当@即/当@今; S3 adds 当@应)"
            )

    return errors


def _normalize_morph_expr(expr: str) -> str:
    """Strip `@Tag`, `[...]`, `{...}`, and `(...)` around/after CJK atoms before split check (NB7/P2-4)."""
    norm = expr
    prev = None
    while prev != norm:
        prev = norm
        norm = re.sub(r"([(\[{])\s*([\u4e00-\u9fff])\s*([)\]}])", r" \2 ", norm)
        norm = re.sub(r"@[^\s▷∘⊗()\[\]{}]+", "", norm)
        norm = re.sub(r"\[[^\[\]\n]*\]", "", norm)
        norm = re.sub(r"\{[^{}\n]*\}", "", norm)
    return norm


def validate_morphology_contract(
    expr: str,
    idiom_registry: set[str] | frozenset[str] | None = None,
) -> list[str]:
    """Reject forced morphological splitting (`▷`, `∘`, `⊗`, `偏正`, `K2精细`) of `idiom_drift` words."""
    errors: list[str] = []
    registry = DEFAULT_IDIOM_DRIFT if idiom_registry is None else idiom_registry
    stripped = strip_wen_strings_and_comments(expr)
    normalized = _normalize_morph_expr(stripped)

    m_whole = SPLIT_OP_RE.match(normalized)
    if m_whole:
        candidate = m_whole.group(1) + m_whole.group(2)
        if candidate in registry:
            errors.append(
                f"E_IDIOM_SPLIT: forced split of idiom_drift compound `{candidate}` in `{stripped.strip()}`"
            )
            return errors

    for m in INLINE_SPLIT_RE.finditer(normalized):
        candidate = m.group(1) + m.group(2)
        if candidate in registry:
            errors.append(
                f"E_IDIOM_SPLIT: forced split of idiom_drift compound `{candidate}` in `{m.group(0)}`"
            )

    for m in PREFIX_SPLIT_RE.finditer(normalized):
        candidate = m.group(1) + m.group(2)
        if candidate in registry:
            errors.append(
                f"E_IDIOM_SPLIT: forced prefix split of idiom_drift compound `{candidate}` in `{m.group(0)}`"
            )

    return errors


_NEGATED_DEADWOOD_RE = re.compile(
    r"(?:never\s+(?:\w+\s+){0,4}?(?:as\s+|for\s+|to\s+)?\"?deadwood\"?"
    r"|not\s+(?:dismissed\s+as\s+|treated\s+as\s+|labeled\s+|called\s+)?\"?deadwood\"?"
    r"|(?:no|zero|anti-)\s*\"?deadwood\"?"
    r"|(?:reject|forbid|forbids|ban|bans|avoid|avoids)\s+[^\n.;]{0,30}?\"?deadwood\"?)"
)


def validate_unmapped_yet_policy(payload: str | dict[str, Any]) -> list[str]:
    """Enforce Rule 2: 0-hit items stay `unmapped_yet`, never deleted or labeled `deadwood`."""
    errors: list[str] = []
    if isinstance(payload, dict):
        ls = payload.get("lexical_substrate")
        if isinstance(ls, dict):
            if "unmapped_yet" not in ls:
                errors.append("Rule 2 violation: `unmapped_yet` field deleted from lexical_substrate")
        elif "unmapped_yet" not in payload:
            errors.append("Rule 2 violation: `unmapped_yet` field missing from schema payload")

        serialized = json.dumps(payload, ensure_ascii=False).lower()
        if '"deadwood"' in serialized or '"delete_unmapped"' in serialized:
            errors.append("Rule 2 violation: payload marks items as `deadwood` or `delete_unmapped`")
        return errors

    text = str(payload)
    if "unmapped_yet" not in text and "依然未知" not in text:
        errors.append("Rule 2 violation: document/spec must explicitly preserve `unmapped_yet` / `依然未知`")

    for line_no, line in enumerate(text.splitlines(), start=1):
        low = line.lower()
        if "deadwood" in low:
            for m in re.finditer(r"deadwood", low):
                window = low[max(0, m.start() - 48) : min(len(low), m.end() + 16)]
                if not _NEGATED_DEADWOOD_RE.search(window):
                    errors.append(
                        f"Rule 2 violation at line {line_no}: affirmative `deadwood` classification is forbidden"
                    )
                    break
    return errors


def validate_wen_text(
    text: str,
    *,
    repo_root: Path | None = None,
    idiom_registry: set[str] | frozenset[str] | None = None,
) -> tuple[list[str], dict[str, Any]]:
    """Validate structural, semantic, Wall 4, FW2, `归图`, and `W3F1` invariants of `.wen` source."""
    errors: list[str] = []
    code, lex_errors = scan_wen_comments_checked(text)
    errors.extend(lex_errors)
    code_no_str = strip_wen_strings_and_comments(text)

    if not re.search(r"(?m)^\s*序\s*;", code):
        errors.append("missing top-level `序 ;` marker")
    for vol in ("卷零", "卷一", "卷二", "卷三"):
        if vol not in text:
            errors.append(f"missing volume marker `{vol}`")

    guitu_errors, guitu_cards = validate_guitu_cards(text, repo_root=repo_root)
    errors.extend(guitu_errors)

    l0_required = (
        ("三域", r"\b三域\b|型\s+三域"),
        ("三角色", r"型\s+三角色"),
        ("依赖层", r"型\s+依赖层"),
        ("三值", r"型\s+三值"),
        ("一脉流", r"构\s+一脉流"),
        ("闭之及", r"律\s+闭之及"),
        ("界盲无全证", r"律\s+界盲无全证"),
        ("验不推常", r"律\s+验不推常"),
        ("律不推义", r"律\s+律不推义"),
        ("愿 生生之向", r"愿\s+生生之向"),
        ("读 道可道之读", r"读\s+道可道之读"),
    )
    for label, pat in l0_required:
        if not re.search(pat, code):
            errors.append(f"卷一 (L0) missing required declaration `{label}`")

    blocks = extract_cheng_blocks(code_no_str)
    l1_blocks = [b for b in blocks if b["level"] == 1]
    l2_blocks = [b for b in blocks if b["level"] == 2 and b["title"] == "解码器派生契约"]

    if not l1_blocks:
        errors.append("卷二 (L1) missing `称[1] <Title> 曰 { ... }` block")
    else:
        l1_body = "\n".join(b["body"] for b in l1_blocks)
        l1_tokens = (
            "簇化", "簇形", "簇关", "簇合", "簇界",
            "G0", "G1", "G2", "G3", "G4", "G5", "G域",
            "虚层A", "动基B0", "动衍B1", "域根C",
            "语法纤维", "声明头", "表达头", "策略头", "域标头", "形态算", "载体位", "元引层",
            "词形树", "习语冻", "归图符", "未映",
            "K1角色", "K2精细", "K3积合", "K4商位", "K5不动", "K6a验门", "K6b义门", "K6c层门",
            "精细非交换", "令式", "对换", "必然框", "及式", "相_sym", "偏正",
            "选项", "存值",
            "污点格", "S1清", "S2验", "S3向", "U读", "污点并",
            "分层合法", "禁同层自指",
        )
        for tok in l1_tokens:
            if tok not in l1_body:
                errors.append(f"卷二 称[1] missing required token `{tok}`")

    if not l2_blocks:
        errors.append("卷三 (L2) missing `称[2] 解码器派生契约 曰 { ... }` block")
    else:
        raw_l2 = [b for b in extract_cheng_blocks(code) if b["level"] == 2 and b["title"] == "解码器派生契约"]
        l2_body = "\n".join(b["body"] for b in raw_l2) if raw_l2 else l2_blocks[0]["body"]
        for tok in ("往返同构律", "存值", "污点单调不失", "独立核验契约"):
            if tok not in l2_body:
                errors.append(f"卷三 称[2] missing required contract token `{tok}`")
        for rcode in REQUIRED_REJECTION_CODES:
            if rcode not in l2_body:
                errors.append(f"卷三 称[2] missing rejection code `{rcode}`")
        if not re.search(r"测\s+三裁判互验", l2_body):
            errors.append("卷三 称[2] missing `测 三裁判互验`")

    errors.extend(validate_wall4_stratification(text))
    errors.extend(validate_fw2_guards(text))
    errors.extend(validate_morphology_contract(text, idiom_registry=idiom_registry))
    errors.extend(validate_unmapped_yet_policy(text))

    deduped_errors = list(dict.fromkeys(errors))
    summary = {
        "guitu_count": len(guitu_cards),
        "guitu_symbols": [c["symbol"] for c in guitu_cards],
        "cheng_blocks": [{"level": b["level"], "title": b["title"]} for b in blocks],
    }
    return deduped_errors, summary


def _strip_markdown_code(text: str) -> str:
    """Strip fenced code blocks and inline code spans before scanning Markdown links."""
    no_fences = re.sub(r"```[\s\S]*?```", "", text)
    return re.sub(r"`[^`\n]*`", "", no_fences)


def _check_relative_markdown_links(doc_name: str, text: str, doc_path: Path | None) -> list[str]:
    """Check relative Markdown links resolve on disk when `doc_path` is provided."""
    if doc_path is None:
        return []
    errors: list[str] = []
    prose = _strip_markdown_code(text)
    for raw_target in MD_LINK_RE.findall(prose):
        target = raw_target.strip()
        if not target or target.startswith(("http://", "https://", "mailto:", "#")):
            continue
        rel = target.split("#", 1)[0].split(" ", 1)[0].strip()
        if not rel:
            continue
        resolved = (doc_path.parent / rel).resolve()
        if not resolved.exists():
            errors.append(f"{doc_name}: broken relative link `{raw_target}` (missing target `{rel}`)")
    return errors


def _norm_ws_pipes(text: str) -> str:
    return re.sub(r"\s+", " ", text.replace("\\|", "|")).strip()


def validate_doc_pair(
    md_text: str,
    zh_text: str,
    *,
    label: str = "DAOLI-WEN-FULL-MAP",
    md_path: Path | None = None,
    zh_path: Path | None = None,
    wen_text: str | None = None,
) -> list[str]:
    """Verify structural completeness, link validity, and board-link hygiene of `.md` and `.zh.md`."""
    errors: list[str] = []
    required_items = (
        ("cluster_hua", ("化",)),
        ("cluster_xing", ("形",)),
        ("cluster_guan", ("关",)),
        ("cluster_he", ("合",)),
        ("cluster_jie", ("界",)),
        ("erlangen_G0_G5", ("G0", "G5")),
        ("fw2_16_17", ("16", "17")),
        ("dang_split", ("即", "今", "应")),
        ("hijack_9", ("退相", "鞅聚", "扰破", "共显", "界隐", "外源", "补开", "对易", "有限实")),
        ("legacy_307", ("307",)),
        ("matrix_189", ("189",)),
        ("c1_c8", ("C1", "C8")),
        ("compound_examples", ("蜂蜜", "蜜蜂", "假如", "如果", "如何", "爱情", "友情", "有情", "无情")),
        ("idiom_drift", ("idiom_drift", "东西", "马上")),
        ("guitu_protocol", ("归图", "Hilbert", "Kraus", "Sunyata", "Dharma")),
        ("four_walls", ("Wall 1", "Wall 2", "Wall 3", "Wall 4")),
        ("m51_m55_contract", ("M5.1", "M5.2", "M5.3", "M5.4", "M5.5")),
        ("rule2_unmapped_yet", ("unmapped_yet", "如")),
        ("w3f1_v3", ("3.0.0", "MinGen11", "Wall 3", "否则")),
    )
    w3f1_generator_groups = (
        ("K_1", "K₁", "K1"),
        ("K_2", "K₂", "K2"),
        ("K_3", "K₃", "K3"),
        ("K_4", "K₄", "K4"),
        ("K_5", "K₅", "K5"),
        ("K_6a", "K₆a", "K6a"),
        ("K_6b", "K₆b", "K6b"),
        ("K_6c", "K₆c", "K6c"),
    )

    for doc_name, text, dpath in (
        (f"{label}.md", md_text, md_path),
        (f"{label}.zh.md", zh_text, zh_path),
    ):
        if not text.strip():
            errors.append(f"{doc_name} is empty")
            continue
        if FORBIDDEN_BOARD_LINK_RE.search(text):
            errors.append(f"{doc_name} contains forbidden link to _process/board/rows/ or _process/board/closed/")
        errors.extend(_check_relative_markdown_links(doc_name, text, dpath))
        for alts in w3f1_generator_groups:
            if not any(tok in text for tok in alts):
                errors.append(f"{doc_name} missing W3F1 generator `{alts[0]}`")
        for req_id, tokens in required_items:
            if req_id == "four_walls":
                has_en_walls = all(t in text for t in tokens)
                has_zh_walls = all(t in text for t in ("验 ⊭", "独 ⊭")) and (
                    ("Wall 3" in text or "可判定墙" in text or "墙三" in text)
                    and ("Wall 4" in text or "自指" in text or "墙四" in text)
                )
                if not (has_en_walls or has_zh_walls):
                    errors.append(f"{doc_name} missing required 4-wall specification")
                continue
            for tok in tokens:
                if tok not in text:
                    errors.append(f"{doc_name} missing `{tok}` ({req_id})")
        errors.extend(validate_unmapped_yet_policy(text))

    if wen_text is not None:
        md_norm = _norm_ws_pipes(md_text)
        zh_norm = _norm_ws_pipes(zh_text)
        for card in extract_guitu_cards(wen_text):
            fields = _parse_guitu_fields(card["body"])
            if fields.get("path") == "PathA_Expansion":
                def_norm = _norm_ws_pipes(fields.get("def", ""))
                if def_norm:
                    if def_norm not in md_norm:
                        errors.append(
                            f"{label}.md: PathA `归图 {card['symbol']}` def out of sync with .wen ({def_norm!r})"
                        )
                    if def_norm not in zh_norm:
                        errors.append(
                            f"{label}.zh.md: PathA `归图 {card['symbol']}` def out of sync with .wen ({def_norm!r})"
                        )

    return errors


def validate_ast_hygiene(paths: list[Path]) -> list[str]:
    """Scan Python files via `ast.parse` ensuring zero `ast.Assert` and zero `float`."""
    errors: list[str] = []
    for path in paths:
        if not path.is_file():
            errors.append(f"AST hygiene target missing: {path}")
            continue
        src = path.read_text(encoding="utf-8")
        try:
            tree = ast.parse(src, filename=str(path))
        except SyntaxError as exc:
            errors.append(f"AST syntax error in {path}: {exc}")
            continue
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                errors.append(f"AST hygiene violation in {path}:{node.lineno}: ast.Assert is forbidden")
            elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                errors.append(f"AST hygiene violation in {path}:{node.lineno}: float literal is forbidden")
            elif isinstance(node, ast.Name) and node.id == "float":
                errors.append(f"AST hygiene violation in {path}:{node.lineno}: `float` reference is forbidden")
    return errors


def run_all_checks(root: Path) -> dict[str, Any]:
    """Run all deterministic M5.0 checks against `root`."""
    errors: list[str] = []
    checks: dict[str, Any] = {}
    idiom_registry: frozenset[str] = DEFAULT_IDIOM_DRIFT

    dag_path = root / DAG_REL_PATH
    if not dag_path.is_file():
        errors.append(f"missing DAG file: {dag_path}")
    else:
        dag_data = json.loads(dag_path.read_text(encoding="utf-8"))
        idiom_registry = load_idiom_drift_from_dag(dag_data)
        dag_errs = validate_dag_baseline(dag_data)
        dag_policy_errs = validate_unmapped_yet_policy(dag_data)
        errors.extend(dag_errs)
        errors.extend(dag_policy_errs)
        checks["dag_baseline"] = {"ok": not (dag_errs or dag_policy_errs), "errors": dag_errs + dag_policy_errs}

    source_path = root / SOURCE_REL_PATH
    if not source_path.is_file() or not source_path.read_text(encoding="utf-8").strip():
        src_errs = [f"missing or empty verbatim source note: {source_path}"]
    else:
        src_errs = []
    errors.extend(src_errs)
    checks["source_archive"] = {"ok": not src_errs, "errors": src_errs}

    wen_text_str: str | None = None
    wen_path = root / WEN_REL_PATH
    if not wen_path.is_file():
        wen_errs = [f"missing .wen specification: {wen_path}"]
        wen_summary: dict[str, Any] = {}
    else:
        wen_text_str = wen_path.read_text(encoding="utf-8")
        wen_errs, wen_summary = validate_wen_text(
            wen_text_str,
            repo_root=root,
            idiom_registry=idiom_registry,
        )
    errors.extend(wen_errs)
    checks["wen_full_map"] = {"ok": not wen_errs, "errors": wen_errs, "summary": wen_summary}

    md_path = root / MD_REL_PATH
    zh_path = root / ZH_MD_REL_PATH
    doc_errs: list[str] = []
    if not md_path.is_file():
        doc_errs.append(f"missing Markdown spec: {md_path}")
    if not zh_path.is_file():
        doc_errs.append(f"missing ZH Markdown spec: {zh_path}")
    if not doc_errs:
        doc_errs = validate_doc_pair(
            md_path.read_text(encoding="utf-8"),
            zh_path.read_text(encoding="utf-8"),
            md_path=md_path,
            zh_path=zh_path,
            wen_text=wen_text_str,
        )
    errors.extend(doc_errs)
    checks["doc_pair"] = {"ok": not doc_errs, "errors": doc_errs}

    ast_targets = [root / SELF_REL_PATH, root / TEST_REL_PATH]
    ast_errs = validate_ast_hygiene(ast_targets)
    errors.extend(ast_errs)
    checks["ast_hygiene"] = {"ok": not ast_errs, "errors": ast_errs}

    return {
        "ok": len(errors) == 0,
        "root": str(root),
        "error_count": len(errors),
        "errors": errors,
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate M5.0 Daoli-Wen 2.0 full map artifacts.")
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT, help="Repository/worktree root path.")
    parser.add_argument("--verify", action="store_true", help="Run full verification suite.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    result = run_all_checks(args.root.resolve())
    if args.json or not args.verify:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        if result["ok"]:
            print(f"OK: M5.0 Daoli-Wen 2.0 full map verified cleanly at {result['root']}")
        else:
            print(f"FAIL ({result['error_count']} errors) at {result['root']}:", file=sys.stderr)
            for err in result["errors"]:
                print(f"  - {err}", file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
