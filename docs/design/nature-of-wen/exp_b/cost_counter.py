"""Deterministic STOP-2 cost counter (pure ast + tokenize + Fraction).

Implements `27-v01b-stop2-cost-spec.zh.md` §3.2-§3.3:
- M_LOC: non-blank, non-comment, non-docstring, non-import LOC with <=100 char
  and multi-statement anti-packing enforcement.
- M_SPEC: non-empty spec lines + leaf field/kv units for D-Ledger vs D-Phi.
- M_AUDIT / R_AUDIT: transparently marked PENDING_REAL_HUMAN_TIMING (never fabricated).
"""
from __future__ import annotations

import ast
from dataclasses import dataclass, fields, is_dataclass
from fractions import Fraction
import io
from pathlib import Path
import tokenize
from typing import Any


MAX_LINE_LEN = 100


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
    tok_gen = tokenize.generate_tokens(io.StringIO(src).readline)
    for tok in tok_gen:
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


def count_functions_m_loc(path: Path, func_names: tuple[str, ...]) -> LocStats:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    ranges: list[tuple[int, int]] = []
    wanted = set(func_names)
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name in wanted:
            end_ln = getattr(node, "end_lineno", node.lineno)
            ranges.append((node.lineno, end_ln))
    return count_python_m_loc(path, tuple(ranges))


def count_spec_leaf_units(obj: Any) -> int:
    if obj is None:
        return 0
    if isinstance(obj, (bool, int, str, bytes)):
        return 1
    if isinstance(obj, Fraction):
        return 1
    if is_dataclass(obj):
        total = 0
        for f in fields(obj):
            total += count_spec_leaf_units(getattr(obj, f.name))
        return total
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
    ledger_specs: dict[str, Any],
    phi_specs: dict[str, Any],
) -> dict[str, Any]:
    d_ledger_py = exp_dir / "d_ledger.py"
    d_phi_py = exp_dir / "d_phi.py"
    targets_py = exp_dir / "targets.py"

    eng_ledger = count_python_m_loc(d_ledger_py)
    eng_phi_inc = count_python_m_loc(d_phi_py)

    target_funcs = {
        "T-B1": (("build_ledger_tb1",), ("_tb1_slot", "build_phi_tb1")),
        "T-B2": (("build_ledger_tb2",), ("_tb2_slot", "build_phi_tb2")),
        "T-B3": (("build_ledger_tb3",), ("_tb3_slot", "build_phi_tb3")),
    }
    per_target: dict[str, dict[str, Any]] = {}
    t_loc_ledger = 0
    t_loc_phi_inc = 0
    t_spec_ledger = 0
    t_spec_phi_inc = 0

    for tid, (l_fns, p_fns) in target_funcs.items():
        l_loc = count_functions_m_loc(targets_py, l_fns).m_loc
        p_inc_loc = count_functions_m_loc(targets_py, p_fns).m_loc
        l_kv = count_spec_leaf_units(ledger_specs[tid])
        p_inc_kv = count_spec_leaf_units(phi_specs[tid])
        l_spec = l_loc + l_kv
        p_tot_loc = l_loc + p_inc_loc
        p_tot_spec = l_spec + p_inc_loc + p_inc_kv
        t_loc_ledger += l_loc
        t_loc_phi_inc += p_inc_loc
        t_spec_ledger += l_spec
        t_spec_phi_inc += p_inc_loc + p_inc_kv
        per_target[tid] = {
            "m_loc_ledger": l_loc,
            "m_loc_phi": p_tot_loc,
            "r_loc": Fraction(p_tot_loc, l_loc),
            "m_spec_ledger": l_spec,
            "m_spec_phi": p_tot_spec,
            "r_spec": Fraction(p_tot_spec, l_spec),
            "m_audit": "PENDING_REAL_HUMAN_TIMING",
            "r_audit": "PENDING_REAL_HUMAN_TIMING",
        }

    total_loc_ledger = eng_ledger.m_loc + t_loc_ledger
    total_loc_phi = total_loc_ledger + eng_phi_inc.m_loc + t_loc_phi_inc
    total_spec_ledger = t_spec_ledger
    total_spec_phi = t_spec_ledger + t_spec_phi_inc

    r_loc = Fraction(total_loc_phi, total_loc_ledger)
    r_spec = Fraction(total_spec_phi, total_spec_ledger)

    two_metrics_over_3 = (r_loc > Fraction(3, 1)) and (r_spec > Fraction(3, 1))
    max_r_audit_for_comp = min(Fraction(3, 1), Fraction(9, 1) - r_loc - r_spec)

    return {
        "engine": {
            "d_ledger_m_loc": eng_ledger.m_loc,
            "d_phi_inc_m_loc": eng_phi_inc.m_loc,
            "d_phi_total_m_loc": eng_ledger.m_loc + eng_phi_inc.m_loc,
        },
        "per_target": per_target,
        "totals": {
            "m_loc_ledger": total_loc_ledger,
            "m_loc_phi": total_loc_phi,
            "r_loc": r_loc,
            "m_spec_ledger": total_spec_ledger,
            "m_spec_phi": total_spec_phi,
            "r_spec": r_spec,
            "m_audit_ledger": "PENDING_REAL_HUMAN_TIMING",
            "m_audit_phi": "PENDING_REAL_HUMAN_TIMING",
            "r_audit": "PENDING_REAL_HUMAN_TIMING",
            "r_comp": "PENDING_R_AUDIT",
            "two_metrics_over_3x": two_metrics_over_3,
            "algebraic_r_audit_ceiling_for_3x": max_r_audit_for_comp,
        },
    }
