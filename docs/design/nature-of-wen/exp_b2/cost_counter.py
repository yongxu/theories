"""Symmetric STOP-2 cost counter across Python AND Lean for Exp B2.

Pure Python stdlib ONLY (ast + tokenize + Fraction). ZERO bare `assert`,
ZERO float literals, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass, fields, is_dataclass
from fractions import Fraction
import io
from pathlib import Path
import re
import tokenize
from typing import Any


MAX_LINE_LEN = 100
LEAN_DECL_KW_RE = re.compile(
    r"^(?:private\s+|protected\s+|partial\s+|unsafe\s+)*"
    r"(?:def|theorem|lemma|structure|inductive|abbrev|instance)\b"
)


@dataclass(frozen=True)
class LocStats:
    raw_lines: int
    effective_lines: int
    packing_penalty_lines: int
    m_loc: int
    long_lines: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class HygieneReport:
    path: str
    bare_asserts: int
    float_literals: int
    semicolons: int
    forbidden_imports: tuple[str, ...]
    long_lines: tuple[tuple[int, int], ...]


def _collect_excluded_spans(tree: ast.AST) -> tuple[set[int], dict[int, int]]:
    excluded_lines: set[int] = set()
    stmt_counts: dict[int, int] = {}

    def mark_span(node: ast.AST) -> None:
        start = getattr(node, "lineno", None)
        end = getattr(node, "end_lineno", start)
        if start is not None and end is not None:
            for ln in range(start, end + 1):
                excluded_lines.add(ln)

    def check_docstring(body: list[ast.stmt]) -> None:
        if not body:
            return
        first = body[0]
        if (
            isinstance(first, ast.Expr)
            and isinstance(first.value, ast.Constant)
            and isinstance(first.value.value, str)
        ):
            mark_span(first)

    if isinstance(tree, ast.Module):
        check_docstring(tree.body)
    for node in ast.walk(tree):
        if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            check_docstring(node.body)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mark_span(node)
        elif isinstance(node, ast.stmt) and not isinstance(
            node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)
        ):
            ln = getattr(node, "lineno", None)
            if ln is not None and ln not in excluded_lines:
                stmt_counts[ln] = stmt_counts.get(ln, 0) + 1
    return (excluded_lines, stmt_counts)


def count_python_m_loc(
    path: Path,
    line_ranges: tuple[tuple[int, int], ...] | None = None,
) -> LocStats:
    src = path.read_text(encoding="utf-8")
    raw_lines = src.splitlines()
    tree = ast.parse(src, filename=str(path))
    excluded_lines, stmt_counts = _collect_excluded_spans(tree)
    code_lines: set[int] = set()
    semicolon_counts: dict[int, int] = {}
    ignored_tokens = {
        tokenize.COMMENT,
        tokenize.NL,
        tokenize.NEWLINE,
        tokenize.INDENT,
        tokenize.DEDENT,
        tokenize.ENCODING,
        tokenize.ENDMARKER,
    }
    for tok in tokenize.generate_tokens(io.StringIO(src).readline):
        ln = tok.start[0]
        if tok.type not in ignored_tokens and ln not in excluded_lines:
            code_lines.add(ln)
            if tok.type == tokenize.OP and tok.string == ";":
                semicolon_counts[ln] = semicolon_counts.get(ln, 0) + 1

    if line_ranges is not None:
        allowed: set[int] = set()
        for lo, hi in line_ranges:
            allowed.update(range(lo, hi + 1))
        code_lines = {ln for ln in code_lines if ln in allowed}

    penalty = 0
    long_lines: list[tuple[int, int]] = []
    for ln in sorted(code_lines):
        line_text = raw_lines[ln - 1].rstrip("\r\n")
        line_len = len(line_text)
        if line_len > MAX_LINE_LEN:
            long_lines.append((ln, line_len))
            penalty += (line_len - 1) // MAX_LINE_LEN
        extra_stmts = max(0, stmt_counts.get(ln, 1) - 1)
        extra_semi = semicolon_counts.get(ln, 0)
        penalty += max(extra_stmts, extra_semi)

    raw_cnt = (
        len(raw_lines)
        if line_ranges is None
        else sum(hi - lo + 1 for lo, hi in line_ranges)
    )
    eff = len(code_lines)
    return LocStats(
        raw_lines=raw_cnt,
        effective_lines=eff,
        packing_penalty_lines=penalty,
        m_loc=eff + penalty,
        long_lines=tuple(long_lines),
    )


def _strip_lean_comments_keep_strings(src: str) -> str:
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch, nxt = src[i], src[i : i + 2]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
        elif depth > 0:
            if nxt == "/-":
                depth += 1
                out.extend((" ", " "))
                i += 2
                continue
            if nxt == "-/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
        elif nxt == "/-":
            depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        elif nxt == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        else:
            if ch == '"':
                in_str = True
            out.append(ch)
        i += 1
    return "".join(out)


def count_lean_m_loc(path: Path) -> LocStats:
    src = path.read_text(encoding="utf-8")
    raw_lines = src.splitlines()
    clean = _strip_lean_comments_keep_strings(src)
    clean_lines = clean.splitlines()
    eff_lines: list[int] = []
    penalty = 0
    long_lines: list[tuple[int, int]] = []
    for idx, cln in enumerate(clean_lines, start=1):
        stripped = cln.strip()
        if not stripped or stripped.startswith("import "):
            continue
        eff_lines.append(idx)
        raw_len = len(raw_lines[idx - 1].rstrip("\r\n"))
        if raw_len > MAX_LINE_LEN:
            long_lines.append((idx, raw_len))
            penalty += (raw_len - 1) // MAX_LINE_LEN
        semi_cnt = cln.count(";")
        if semi_cnt > 0:
            penalty += semi_cnt
    eff = len(eff_lines)
    return LocStats(
        raw_lines=len(raw_lines),
        effective_lines=eff,
        packing_penalty_lines=penalty,
        m_loc=eff + penalty,
        long_lines=tuple(long_lines),
    )


def count_functions_m_loc(path: Path, func_names: tuple[str, ...]) -> LocStats:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    ranges: list[tuple[int, int]] = []
    wanted = set(func_names)
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name in wanted:
            end_ln = getattr(node, "end_lineno", node.lineno)
            ranges.append((node.lineno, end_ln))
    return count_python_m_loc(path, tuple(ranges))


def count_python_spec_complexity(path: Path) -> dict[str, int]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    ast_nodes = 0
    decision_points = 0
    schema_fields = 0
    decision_types = (
        ast.If, ast.For, ast.AsyncFor, ast.While, ast.Try,
        ast.ExceptHandler, ast.IfExp, ast.BoolOp, ast.comprehension,
    )
    for node in ast.walk(tree):
        ast_nodes += 1
        if isinstance(node, decision_types):
            decision_points += 1
        elif isinstance(node, ast.ClassDef):
            for stmt in node.body:
                if isinstance(stmt, ast.AnnAssign):
                    schema_fields += 1
    return {
        "ast_nodes": ast_nodes,
        "decision_points": decision_points,
        "schema_fields": schema_fields,
        "rule_units": decision_points + schema_fields,
    }


def count_lean_spec_complexity(path: Path) -> dict[str, int]:
    src = path.read_text(encoding="utf-8")
    clean = _strip_lean_comments_keep_strings(src)
    decls = 0
    branches = 0
    json_keys = 0
    for ln in clean.splitlines():
        st = ln.strip()
        if not st or st.startswith("import "):
            continue
        if LEAN_DECL_KW_RE.match(st):
            decls += 1
        if st.startswith("| ") or " if " in f" {st} " or st.startswith("if "):
            branches += 1
        if "match " in st:
            branches += 1
        json_keys += len(re.findall(r'\(\s*"[A-Za-z0-9_]+",\s*', st))
    return {
        "decls": decls,
        "branches": branches,
        "json_keys": json_keys,
        "rule_units": decls + branches + json_keys,
    }


def count_spec_leaf_units(obj: Any) -> int:
    if obj is None:
        return 0
    if isinstance(obj, (bool, int, str, bytes)):
        return 1
    if isinstance(obj, Fraction):
        return 1
    if is_dataclass(obj):
        return sum(count_spec_leaf_units(getattr(obj, f.name)) for f in fields(obj))
    if isinstance(obj, dict):
        if not obj:
            return 1
        return sum(count_spec_leaf_units(v) for v in obj.values())
    if isinstance(obj, (list, tuple, set, frozenset)):
        if not obj:
            return 1
        return sum(count_spec_leaf_units(v) for v in obj)
    return 1


def audit_ast_hygiene(paths: tuple[Path, ...]) -> tuple[HygieneReport, ...]:
    reports: list[HygieneReport] = []
    for p in paths:
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(p))
        asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
        floats = sum(
            1
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, float)
        )
        semis = sum(
            1
            for tok in tokenize.generate_tokens(io.StringIO(src).readline)
            if tok.type == tokenize.OP and tok.string == ";"
        )
        bad_imports: list[str] = []
        for n in ast.walk(tree):
            if isinstance(n, ast.Import):
                for alias in n.names:
                    if alias.name.startswith(("mirror", "wen")):
                        bad_imports.append(alias.name)
            elif isinstance(n, ast.ImportFrom) and n.module:
                if n.module.startswith(("mirror", "wen")):
                    bad_imports.append(n.module)
        loc = count_python_m_loc(p)
        reports.append(
            HygieneReport(
                path=p.name,
                bare_asserts=asserts,
                float_literals=floats,
                semicolons=semis,
                forbidden_imports=tuple(bad_imports),
                long_lines=loc.long_lines,
            )
        )
    return tuple(reports)


def format_fraction(val: Fraction) -> str:
    sign = "-" if val < 0 else ""
    centi = abs(val) * 100
    approx_int = centi.numerator // centi.denominator
    return (
        f"{val.numerator}/{val.denominator} "
        f"(~{sign}{approx_int // 100}.{approx_int % 100:02d}x)"
    )


def compute_stop2_metrics(
    exp_dir: Path,
    phi_export_lean: Path,
    ledger_specs: dict[str, Any],
    phi_specs: dict[str, Any],
) -> dict[str, Any]:
    common_py = exp_dir / "common.py"
    d_ledger_py = exp_dir / "d_ledger.py"
    d_phi_py = exp_dir / "d_phi.py"
    targets_py = exp_dir / "targets.py"

    loc_common = count_python_m_loc(common_py)
    loc_ledger = count_python_m_loc(d_ledger_py)
    loc_phi_py = count_python_m_loc(d_phi_py)
    loc_phi_lean = count_lean_m_loc(phi_export_lean)

    spec_common = count_python_spec_complexity(common_py)
    spec_ledger = count_python_spec_complexity(d_ledger_py)
    spec_phi_py = count_python_spec_complexity(d_phi_py)
    spec_phi_lean = count_lean_spec_complexity(phi_export_lean)

    target_funcs = {
        "T-B1": (("build_ledger_tb1",), ("build_phi_tb1",)),
        "T-B2": (("build_ledger_tb2",), ("build_phi_tb2",)),
        "T-B3": (("build_ledger_tb3",), ("build_phi_tb3",)),
    }
    per_target: dict[str, dict[str, Any]] = {}
    t_loc_ledger = 0
    t_loc_phi = 0
    t_spec_ledger = 0
    t_spec_phi = 0
    for tid, (l_fns, p_fns) in target_funcs.items():
        l_loc = count_functions_m_loc(targets_py, l_fns).m_loc
        p_loc = count_functions_m_loc(targets_py, p_fns).m_loc
        l_kv = count_spec_leaf_units(ledger_specs[tid])
        p_kv = count_spec_leaf_units(phi_specs[tid])
        l_spec = l_loc + l_kv
        p_spec = p_loc + p_kv
        t_loc_ledger += l_loc
        t_loc_phi += p_loc
        t_spec_ledger += l_spec
        t_spec_phi += p_spec
        per_target[tid] = {
            "m_loc_ledger": l_loc,
            "m_loc_phi": p_loc,
            "r_loc": Fraction(p_loc, max(1, l_loc)),
            "m_spec_ledger": l_spec,
            "m_spec_phi": p_spec,
            "r_spec": Fraction(p_spec, max(1, l_spec)),
        }

    phi_eng_loc = loc_phi_py.m_loc + loc_phi_lean.m_loc
    r_loc_engine = Fraction(phi_eng_loc, loc_ledger.m_loc)
    r_loc_with_common = Fraction(
        loc_common.m_loc + phi_eng_loc,
        loc_common.m_loc + loc_ledger.m_loc,
    )
    r_loc_full = Fraction(
        loc_common.m_loc + phi_eng_loc + t_loc_phi,
        loc_common.m_loc + loc_ledger.m_loc + t_loc_ledger,
    )

    phi_eng_rules = spec_phi_py["rule_units"] + spec_phi_lean["rule_units"]
    r_spec_engine = Fraction(phi_eng_rules, spec_ledger["rule_units"])
    r_spec_targets = Fraction(t_spec_phi, t_spec_ledger)
    r_spec_combined = Fraction(
        phi_eng_rules + t_spec_phi,
        spec_ledger["rule_units"] + t_spec_ledger,
    )
    r_spec_with_common = Fraction(
        spec_common["rule_units"] + phi_eng_rules + t_spec_phi,
        spec_common["rule_units"] + spec_ledger["rule_units"] + t_spec_ledger,
    )

    primary_r_loc = r_loc_engine
    primary_r_spec = r_spec_combined
    two_over_3_engine = (primary_r_loc > Fraction(3, 1)) and (primary_r_spec > Fraction(3, 1))
    two_over_3_with_common = (r_loc_with_common > Fraction(3, 1)) and (
        r_spec_with_common > Fraction(3, 1)
    )
    max_r_audit = min(Fraction(3, 1), Fraction(9, 1) - primary_r_loc - primary_r_spec)

    return {
        "common": {
            "m_loc": loc_common.m_loc,
            "ast_nodes": spec_common["ast_nodes"],
            "rule_units": spec_common["rule_units"],
        },
        "engine": {
            "d_ledger_py_m_loc": loc_ledger.m_loc,
            "d_phi_py_m_loc": loc_phi_py.m_loc,
            "phi_export_lean_m_loc": loc_phi_lean.m_loc,
            "d_phi_engine_m_loc": phi_eng_loc,
            "d_ledger_rule_units": spec_ledger["rule_units"],
            "d_phi_py_rule_units": spec_phi_py["rule_units"],
            "phi_export_lean_rule_units": spec_phi_lean["rule_units"],
            "d_phi_engine_rule_units": phi_eng_rules,
            "d_ledger_ast_nodes": spec_ledger["ast_nodes"],
            "d_phi_py_ast_nodes": spec_phi_py["ast_nodes"],
            "phi_export_lean_decls": spec_phi_lean["decls"],
            "phi_export_lean_branches": spec_phi_lean["branches"],
            "phi_export_lean_json_keys": spec_phi_lean["json_keys"],
        },
        "per_target": per_target,
        "totals": {
            "r_loc_engine": r_loc_engine,
            "r_loc_with_common": r_loc_with_common,
            "r_loc_full": r_loc_full,
            "r_spec_engine": r_spec_engine,
            "r_spec_targets": r_spec_targets,
            "r_spec_combined": r_spec_combined,
            "r_spec_with_common": r_spec_with_common,
            "m_audit_ledger": "PENDING_REAL_HUMAN_TIMING",
            "m_audit_phi": "PENDING_REAL_HUMAN_TIMING",
            "r_audit": "PENDING_REAL_HUMAN_TIMING",
            "r_comp": "PENDING_R_AUDIT",
            "two_metrics_over_3x_engine": two_over_3_engine,
            "two_metrics_over_3x_with_common": two_over_3_with_common,
            "stop2_s2b_triggered": two_over_3_engine or two_over_3_with_common,
            "algebraic_r_audit_ceiling_for_3x": max_r_audit,
        },
    }
