"""Deterministic math/code verifiers and diversity/coverage metrics (`-B -O` safe).

Provides:
- Brace-balanced ``\\boxed{...}`` extraction and reasoning-trace splitting
- Algebraic/numeric math equivalence (with optional ``sympy`` + exact Fraction fallback)
- ``GSM8K`` answer extraction (``\\boxed{...}`` or ``#### <num>``)
- Isolated subprocess ``MBPP-Sanitized`` code execution (zero in-process ``eval``/``exec``)
- Exact Chen et al. ``pass@k``, 4-gram Jaccard similarity, greedy clustering,
  closed-form hypergeometric ``cov@8``, and ``distinct_4gram_ratio``
"""
from __future__ import annotations

import ast
from collections.abc import Sequence
from fractions import Fraction
import math
import os
import re
import secrets
import subprocess
import sys
import tempfile
from typing import Any

_BOXED_COMMANDS: tuple[str, ...] = ("\\boxed{", "\\fbox{")
_TOKEN_RE: re.Pattern[str] = re.compile(r"[a-z0-9_]+")
_FENCED_PY_RE: re.Pattern[str] = re.compile(
    r"```(?:python|py)?\s*\n(.*?)```",
    flags=re.IGNORECASE | re.DOTALL,
)
_NUMBER_RE: re.Pattern[str] = re.compile(r"[-+]?(?:\d+(?:,\d{3})*(?:\.\d+)?|\.\d+)(?:/\d+)?")


def _find_last_boxed_span(text: str) -> tuple[int, int, str] | None:
    """Return ``(cmd_start, end_inclusive_plus_1, inner_str)`` for the last ``\\boxed{...}``."""
    last_span: tuple[int, int, str] | None = None
    for cmd in _BOXED_COMMANDS:
        idx = 0
        while True:
            pos = text.find(cmd, idx)
            if pos < 0:
                break
            brace_start = pos + len(cmd) - 1
            depth = 0
            cur = brace_start
            n = len(text)
            matched = False
            while cur < n:
                ch = text[cur]
                if ch == "{":
                    depth += 1
                elif ch == "}":
                    depth -= 1
                    if depth == 0:
                        inner = text[brace_start + 1 : cur]
                        cand = (pos, cur + 1, inner)
                        if last_span is None or pos >= last_span[0]:
                            last_span = cand
                        idx = cur + 1
                        matched = True
                        break
                cur += 1
            if not matched:
                idx = pos + len(cmd)
    return last_span


def _find_last_boxed_or_braceless_span(text: str) -> tuple[int, int, str] | None:
    """Return the last braced ``\\boxed{...}`` or braceless ``\\boxed <tok>`` span."""
    braced = _find_last_boxed_span(text)
    braceless: tuple[int, int, str] | None = None
    for m in re.finditer(r"\\(?:boxed|fbox)\s+([^\s$\\{}]+)", text):
        braceless = (m.start(), m.end(), m.group(1).strip())
    if braced is None:
        return braceless
    if braceless is None:
        return braced
    if braceless[0] >= braced[1]:
        return braceless
    return braced


def extract_boxed_answer(text: str) -> str | None:
    """Extract the inner content of the last ``\\boxed{...}`` (or trailing ``\\boxed tok``)."""
    if not text:
        return None
    span = _find_last_boxed_or_braceless_span(text)
    if span is not None:
        return span[2].strip()
    return None


def extract_reasoning_trace(text: str) -> str:
    """Return the reasoning trace preceding the final ``\\boxed`` answer (or full text)."""
    if not text:
        return ""
    span = _find_last_boxed_or_braceless_span(text)
    if span is None:
        return text.strip()
    return text[: span[0]].strip()


def extract_gsm8k_ground_truth(answer_text: str) -> str | None:
    """Extract canonical numeric ground truth after ``####`` in GSM8K."""
    if not answer_text:
        return None
    if "####" in answer_text:
        tail = answer_text.split("####")[-1].strip()
        return tail.replace(",", "").strip()
    return extract_boxed_answer(answer_text)


def extract_gsm8k_prediction(text: str) -> str | None:
    """Extract GSM8K prediction from ``\\boxed{...}`` first, then ``####``, then last number."""
    boxed = extract_boxed_answer(text)
    if boxed is not None:
        return boxed
    if "####" in text:
        tail = text.split("####")[-1].strip()
        nums = _NUMBER_RE.findall(tail)
        if nums:
            return nums[-1].replace(",", "")
        return tail
    nums = _NUMBER_RE.findall(text)
    if nums:
        return nums[-1].replace(",", "")
    return None


def _strip_latex_wrapper_cmds(s: str) -> str:
    out = s.strip()
    out = out.replace("$", "")
    out = out.replace("\\left", "").replace("\\right", "")
    out = out.replace("\\dfrac", "\\frac").replace("\\tfrac", "\\frac")
    out = out.replace("\\!", "").replace("\\,", "").replace("\\;", "").replace("\\:", "")
    # Unwrap \text{...}, \mathrm{...}, \textbf{...}, \mathbf{...}
    for cmd in ("\\text", "\\mathrm", "\\textbf", "\\mathbf", "\\mbox"):
        while True:
            pos = out.find(cmd + "{")
            if pos < 0:
                break
            b_start = pos + len(cmd)
            depth = 0
            cur = b_start
            end_pos = -1
            while cur < len(out):
                if out[cur] == "{":
                    depth += 1
                elif out[cur] == "}":
                    depth -= 1
                    if depth == 0:
                        end_pos = cur
                        break
                cur += 1
            if end_pos < 0:
                break
            inner = out[b_start + 1 : end_pos]
            out = out[:pos] + inner + out[end_pos + 1 :]
    return out


def normalize_math_str(s: str) -> str:
    """Normalize a LaTeX/math answer string for deterministic comparison."""
    out = _strip_latex_wrapper_cmds(s)
    out = out.replace("−", "-").replace("–", "-").replace("±", "\\pm")
    out = out.replace("\\%", "%")
    # Remove thousands commas inside numbers (e.g., 1,234 -> 1234), keep tuple commas
    out = re.sub(r"(?<=\d),(?=\d{3}(?!\d))", "", out)
    # Remove trailing units/punctuation
    out = out.strip().rstrip(".")
    out = re.sub(r"\s+", "", out)
    return out


def _read_braced_arg(expr: str, cur: int) -> tuple[str, int] | None:
    n = len(expr)
    while cur < n and expr[cur].isspace():
        cur += 1
    if cur >= n:
        return None
    if expr[cur] == "{":
        depth = 0
        start = cur + 1
        while cur < n:
            if expr[cur] == "{":
                depth += 1
            elif expr[cur] == "}":
                depth -= 1
                if depth == 0:
                    return expr[start:cur], cur + 1
            cur += 1
        return None
    return expr[cur], cur + 1


def _replace_mixed_numbers(expr: str) -> str:
    """Convert mixed numbers like ``2\\frac{1}{2}`` into ``(2+((1)/(2)))`` before implicit mul."""
    out = expr
    for _ in range(16):
        matched = False
        for m in re.finditer(r"(\d+)\\frac", out):
            start = m.start()
            if start > 0 and out[start - 1] not in "+-*/(,={":
                continue
            arg1 = _read_braced_arg(out, m.end())
            if arg1 is None:
                continue
            arg2 = _read_braced_arg(out, arg1[1])
            if arg2 is None:
                continue
            if not (re.fullmatch(r"\d+", arg1[0].strip()) and re.fullmatch(r"\d+", arg2[0].strip())):
                continue
            rep = f"({m.group(1)}+(({arg1[0]})/({arg2[0]})))"
            out = out[:start] + rep + out[arg2[1] :]
            matched = True
            break
        if not matched:
            break
    return out


def _replace_binom(expr: str) -> str:
    """Convert ``\\binom{n}{k}``, ``\\dbinom``, ``\\tbinom``, and ``{n\\choose k}``."""
    out = expr
    for cmd in ("\\dbinom", "\\tbinom", "\\binom"):
        for _ in range(16):
            pos = out.find(cmd)
            if pos < 0:
                break
            arg1 = _read_braced_arg(out, pos + len(cmd))
            if arg1 is None:
                break
            arg2 = _read_braced_arg(out, arg1[1])
            if arg2 is None:
                break
            rep = f"binomial(({arg1[0]}),({arg2[0]}))"
            out = out[:pos] + rep + out[arg2[1] :]

    for _ in range(16):
        pos = out.find("\\choose")
        if pos < 0:
            break
        # Walk left to matching '{'
        depth = 0
        l_brace = -1
        for i in range(pos - 1, -1, -1):
            if out[i] == "}":
                depth += 1
            elif out[i] == "{":
                if depth == 0:
                    l_brace = i
                    break
                depth -= 1
        # Walk right to matching '}'
        depth = 0
        r_brace = -1
        for i in range(pos + 7, len(out)):
            if out[i] == "{":
                depth += 1
            elif out[i] == "}":
                if depth == 0:
                    r_brace = i
                    break
                depth -= 1
        if l_brace >= 0 and r_brace > pos:
            n_part = out[l_brace + 1 : pos]
            k_part = out[pos + 7 : r_brace]
            rep = f"binomial(({n_part}),({k_part}))"
            out = out[:l_brace] + rep + out[r_brace + 1 :]
        else:
            break
    return out


def _replace_percent(expr: str) -> str:
    """Convert ``x%`` to ``((x)/100)``."""
    out = expr
    for _ in range(16):
        pos = out.find("%")
        if pos < 0:
            break
        if pos == 0:
            out = out[1:]
            continue
        if out[pos - 1] == ")":
            depth = 0
            start = -1
            for i in range(pos - 1, -1, -1):
                if out[i] == ")":
                    depth += 1
                elif out[i] == "(":
                    depth -= 1
                    if depth == 0:
                        start = i
                        break
            if start < 0:
                break
            base = out[start:pos]
        else:
            m = re.search(r"(\d+(?:\.\d+)?)$", out[:pos])
            if not m:
                break
            start = m.start()
            base = m.group(1)
        out = out[:start] + f"(({base})/100)" + out[pos + 1 :]
    return out


def _replace_frac_with_div(expr: str) -> str:
    """Convert nested ``\\frac{a}{b}`` and ``\\frac ab`` into ``((a)/(b))``."""
    out = expr
    for _ in range(16):
        pos = out.find("\\frac")
        if pos < 0:
            break
        cur = pos + 5
        n = len(out)
        parts: list[str] = []
        ok = True
        for _arg in range(2):
            while cur < n and out[cur].isspace():
                cur += 1
            if cur >= n:
                ok = False
                break
            if out[cur] == "{":
                depth = 0
                start = cur + 1
                while cur < n:
                    if out[cur] == "{":
                        depth += 1
                    elif out[cur] == "}":
                        depth -= 1
                        if depth == 0:
                            parts.append(out[start:cur])
                            cur += 1
                            break
                    cur += 1
                else:
                    ok = False
                    break
            else:
                parts.append(out[cur])
                cur += 1
        if not ok or len(parts) != 2:
            break
        rep = f"(({parts[0]})/({parts[1]}))"
        out = out[:pos] + rep + out[cur:]
    return out


def _replace_sqrt(expr: str) -> str:
    """Convert ``\\sqrt{x}`` and ``\\sqrt[n]{x}`` to Python/SymPy expressions."""
    out = expr
    for _ in range(16):
        pos = out.find("\\sqrt")
        if pos < 0:
            break
        cur = pos + 5
        n = len(out)
        root_deg: str | None = None
        if cur < n and out[cur] == "[":
            rb = out.find("]", cur + 1)
            if rb > cur:
                root_deg = out[cur + 1 : rb]
                cur = rb + 1
        if cur < n and out[cur] == "{":
            depth = 0
            start = cur + 1
            end_pos = -1
            while cur < n:
                if out[cur] == "{":
                    depth += 1
                elif out[cur] == "}":
                    depth -= 1
                    if depth == 0:
                        end_pos = cur
                        cur += 1
                        break
                cur += 1
            if end_pos < 0:
                break
            inner = out[start:end_pos]
        elif cur < n:
            inner = out[cur]
            cur += 1
        else:
            break
        if root_deg is not None:
            rep = f"(({inner})**(1/({root_deg})))"
        else:
            rep = f"sqrt({inner})"
        out = out[:pos] + rep + out[cur:]
    return out


def _latex_to_sympy_expr_str(s: str) -> str:
    out = normalize_math_str(s)
    out = _replace_mixed_numbers(out)
    out = _replace_binom(out)
    out = _replace_frac_with_div(out)
    out = _replace_sqrt(out)
    out = _replace_percent(out)
    out = out.replace("\\cdot", "*").replace("\\times", "*").replace("\\div", "/")
    out = out.replace("\\pi", "pi").replace("\\infty", "oo")
    out = out.replace("^", "**")
    out = out.replace("{", "(").replace("}", ")")
    # Insert implicit multiplication between digit and alpha/( or ) and alpha/(
    out = re.sub(r"(\d)([a-zA-Z(])", r"\1*\2", out)
    out = re.sub(r"(\))([a-zA-Z0-9(])", r"\1*\2", out)
    return out


def _try_numeric_eval(norm: str) -> Fraction | float | None:
    if not norm:
        return None
    # Strip trailing x= or y=
    if "=" in norm:
        parts = norm.split("=")
        if len(parts) == 2 and re.fullmatch(r"[a-zA-Z]+", parts[0]):
            norm = parts[1]
    expr_str = _latex_to_sympy_expr_str(norm)
    # Pure fraction, integer/decimal, percentage, or binomial
    if re.fullmatch(r"[-+]?\d+", expr_str):
        return Fraction(int(expr_str), 1)
    if re.fullmatch(r"[-+]?\d+\.\d+", expr_str):
        try:
            return Fraction(expr_str)
        except ValueError:
            pass
    m_pct = re.fullmatch(r"([-+]?)\(\(([-+]?\d+(?:\.\d+)?)\)/100\)", expr_str)
    if m_pct:
        sign = -1 if m_pct.group(1) == "-" else 1
        return sign * Fraction(m_pct.group(2)) / 100
    m_binom = re.fullmatch(r"binomial\(\(([-+]?\d+)\),\(([-+]?\d+)\)\)", expr_str)
    if m_binom:
        n_val = int(m_binom.group(1))
        k_val = int(m_binom.group(2))
        if 0 <= k_val <= n_val <= 200:
            return Fraction(math.comb(n_val, k_val), 1)
    m_mixed = re.fullmatch(r"([-+]?)\((\d+)\+\(\(([-+]?\d+)\)/\(\s*([-+]?\d+)\)\)\)", expr_str)
    if m_mixed:
        sign = -1 if m_mixed.group(1) == "-" else 1
        den = int(m_mixed.group(4))
        if den != 0:
            return sign * (Fraction(int(m_mixed.group(2)), 1) + Fraction(int(m_mixed.group(3)), den))
    m_frac = re.fullmatch(r"([-+]?)\(\(([-+]?\d+)\)/\(\s*([-+]?\d+)\)\)", expr_str)
    if m_frac:
        sign = -1 if m_frac.group(1) == "-" else 1
        den = int(m_frac.group(3))
        if den != 0:
            return sign * Fraction(int(m_frac.group(2)), den)
    m_paren_frac = re.fullmatch(r"([-+]?)\(([-+]?\d+)/([-+]?\d+)\)", expr_str)
    if m_paren_frac:
        sign = -1 if m_paren_frac.group(1) == "-" else 1
        den = int(m_paren_frac.group(3))
        if den != 0:
            return sign * Fraction(int(m_paren_frac.group(2)), den)
    m_plain_frac = re.fullmatch(r"([-+]?\d+)/([-+]?\d+)", expr_str)
    if m_plain_frac:
        den = int(m_plain_frac.group(2))
        if den != 0:
            return Fraction(int(m_plain_frac.group(1)), den)
    return None


def _split_top_level_comma(s: str) -> list[str]:
    items: list[str] = []
    depth = 0
    cur_start = 0
    for idx, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            items.append(s[cur_start:idx])
            cur_start = idx + 1
    items.append(s[cur_start:])
    return items


def _unwrap_outer_bracketed(s: str) -> tuple[str, str, str] | None:
    if len(s) < 2 or s[0] not in "([{" or s[-1] not in ")]}":
        return None
    depth = 0
    for idx, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
            if depth == 0 and idx < len(s) - 1:
                return None
    if depth != 0:
        return None
    return s[0], s[1:-1], s[-1]


def _expand_pm(s: str) -> list[str] | None:
    if "\\pm" not in s:
        return None
    # Strip optional leading var= before expanding
    body = s
    if "=" in body and len(body.split("=")) == 2:
        lhs, rhs = body.split("=")
        if re.fullmatch(r"[a-zA-Z_]+", lhs):
            body = rhs
    cnt = body.count("\\pm")
    if cnt > 2:
        return None
    branches = [body]
    for _ in range(cnt):
        nxt: list[str] = []
        for b in branches:
            pos = b.find("\\pm")
            nxt.append(b[:pos] + "+" + b[pos + 3 :])
            nxt.append(b[:pos] + "-" + b[pos + 3 :])
        branches = nxt
    return branches


def _match_unordered_sets(a_items: Sequence[str], b_items: Sequence[str]) -> bool:
    if len(a_items) != len(b_items):
        return False
    used = [False] * len(b_items)
    for a in a_items:
        found = False
        for j, b in enumerate(b_items):
            if not used[j] and math_answers_equal(a, b, _allow_pm=False):
                used[j] = True
                found = True
                break
        if not found:
            return False
    return True


def _has_huge_exponent(expr_str: str) -> bool:
    # Block large binomial(n, k) calls
    for m in re.finditer(r"\bbinomial\s*\(", expr_str):
        cur = m.end() - 1
        depth = 0
        end_pos = -1
        while cur < len(expr_str):
            if expr_str[cur] == "(":
                depth += 1
            elif expr_str[cur] == ")":
                depth -= 1
                if depth == 0:
                    end_pos = cur
                    break
            cur += 1
        if end_pos < 0:
            return True
        inner = expr_str[m.end() : end_pos]
        parts = _split_top_level_comma(inner)
        if len(parts) == 2 and re.fullmatch(r"\d+", parts[0].strip()) and int(parts[0].strip()) > 500:
            return True

    # Block large or nested factorial(...) calls
    for m in re.finditer(r"\bfactorial\s*\(", expr_str):
        cur = m.end() - 1
        depth = 0
        end_pos = -1
        while cur < len(expr_str):
            if expr_str[cur] == "(":
                depth += 1
            elif expr_str[cur] == ")":
                depth -= 1
                if depth == 0:
                    end_pos = cur
                    break
            cur += 1
        if end_pos < 0:
            return True
        arg = expr_str[m.end() : end_pos].strip()
        if not re.fullmatch(r"\d+", arg) or int(arg) > 50:
            return True

    # Block huge numeric exponents or nested power towers (e.g. 2**(2**9), 2**3**4)
    idx = 0
    while True:
        pos = expr_str.find("**", idx)
        if pos < 0:
            break
        cur = pos + 2
        while cur < len(expr_str) and expr_str[cur].isspace():
            cur += 1
        if cur >= len(expr_str):
            break
        if expr_str[cur] in "+-":
            cur += 1
            while cur < len(expr_str) and expr_str[cur].isspace():
                cur += 1
        if cur >= len(expr_str):
            break
        if expr_str[cur] == "(":
            depth = 0
            start = cur + 1
            end_pos = -1
            while cur < len(expr_str):
                if expr_str[cur] == "(":
                    depth += 1
                elif expr_str[cur] == ")":
                    depth -= 1
                    if depth == 0:
                        end_pos = cur
                        cur += 1
                        break
                cur += 1
            if end_pos < 0:
                return True
            exp_arg = expr_str[start:end_pos]
        else:
            m_tok = re.match(r"[A-Za-z0-9_.]+", expr_str[cur:])
            if not m_tok:
                return True
            exp_arg = m_tok.group(0)
            cur += len(exp_arg)
        if "**" in exp_arg or "factorial" in exp_arg:
            return True
        if expr_str[cur:].lstrip().startswith("**"):
            return True
        if re.fullmatch(r"\d+", exp_arg) and (len(exp_arg) > 3 or int(exp_arg) > 500):
            return True
        idx = pos + 2
    return False


def _sympy_equal(pred_str: str, gold_str: str) -> bool:
    try:
        import sympy  # type: ignore[import-not-found]
    except ImportError:
        return False
    p_expr = _latex_to_sympy_expr_str(pred_str)
    g_expr = _latex_to_sympy_expr_str(gold_str)
    if not p_expr or not g_expr or len(p_expr) > 256 or len(g_expr) > 256:
        return False
    if _has_huge_exponent(p_expr) or _has_huge_exponent(g_expr):
        return False
    # Handle equations like x=5 vs 5
    if "=" in p_expr and "=" not in g_expr and len(p_expr.split("=")) == 2:
        lhs, rhs = p_expr.split("=")
        if re.fullmatch(r"[a-zA-Z_]+", lhs):
            p_expr = rhs
    if "=" in g_expr and "=" not in p_expr and len(g_expr.split("=")) == 2:
        lhs, rhs = g_expr.split("=")
        if re.fullmatch(r"[a-zA-Z_]+", lhs):
            g_expr = rhs
    try:
        ep = sympy.sympify(p_expr)
        eg = sympy.sympify(g_expr)
        if ep == eg:
            return True
        diff = sympy.simplify(ep - eg)
        if diff == 0:
            return True
        try:
            vp = complex(ep.evalf())
            vg = complex(eg.evalf())
            if math.isfinite(vp.real) and math.isfinite(vp.imag) and math.isfinite(vg.real) and math.isfinite(vg.imag):
                scale = max(1.0, abs(vp), abs(vg))
                if abs(vp - vg) <= 1e-6 * scale:
                    return True
        except Exception:
            pass
    except Exception:
        return False
    return False


def math_answers_equal(pred: str | None, gold: str | None, *, _allow_pm: bool = True) -> bool:
    """Return True if ``pred`` and ``gold`` match canonically, numerically, or via SymPy."""
    if pred is None or gold is None:
        return False
    np = normalize_math_str(pred)
    ng = normalize_math_str(gold)
    if not np or not ng:
        return False
    if np == ng:
        return True

    # Expand \pm expressions into branch sets when present
    if _allow_pm and ("\\pm" in np or "\\pm" in ng):
        pm_p = _expand_pm(np)
        pm_g = _expand_pm(ng)
        if pm_p is not None or pm_g is not None:
            def _to_set(raw: str, expanded: list[str] | None) -> list[str]:
                if expanded is not None:
                    return expanded
                u = _unwrap_outer_bracketed(raw)
                inner = u[1] if (u is not None and u[0] == "{" and u[2] == "}") else raw
                return _split_top_level_comma(inner)

            p_set = _to_set(np, pm_p)
            g_set = _to_set(ng, pm_g)
            if len(p_set) > 1 or len(g_set) > 1:
                return _match_unordered_sets(p_set, g_set)

    # Tuple / interval / set comparison (e.g., (3, \pi/2), (1, 2) != [1, 2], {1, 2})
    u_p = _unwrap_outer_bracketed(np)
    u_g = _unwrap_outer_bracketed(ng)
    p_inner = u_p[1] if u_p is not None else np
    g_inner = u_g[1] if u_g is not None else ng
    p_parts = _split_top_level_comma(p_inner)
    g_parts = _split_top_level_comma(g_inner)
    if len(p_parts) > 1 or len(g_parts) > 1:
        if u_p is not None and u_g is not None:
            if (u_p[0], u_p[2]) != (u_g[0], u_g[2]):
                return False
            if len(p_parts) != len(g_parts):
                return False
            if u_p[0] == "{" and u_p[2] == "}":
                return _match_unordered_sets(p_parts, g_parts)
            return all(math_answers_equal(a, b, _allow_pm=_allow_pm) for a, b in zip(p_parts, g_parts))
        if u_p is None and u_g is None and len(p_parts) == len(g_parts):
            return _match_unordered_sets(p_parts, g_parts)
        return False

    fp = _try_numeric_eval(np)
    fg = _try_numeric_eval(ng)
    if isinstance(fp, Fraction) and isinstance(fg, Fraction):
        return fp == fg
    if fp is not None and fg is not None:
        return abs(float(fp) - float(fg)) <= 1e-6 * max(1.0, abs(float(fp)), abs(float(fg)))

    return _sympy_equal(pred, gold)


def verify_math_completion(completion: str, gold_answer: str, *, is_gsm8k: bool = False) -> bool:
    """Verify a single math completion against ``gold_answer``."""
    pred = extract_gsm8k_prediction(completion) if is_gsm8k else extract_boxed_answer(completion)
    return math_answers_equal(pred, gold_answer)


def extract_python_code(text: str) -> str:
    """Extract the last fenced Python block (or fallback code block) from model output."""
    if not text:
        return ""
    matches = _FENCED_PY_RE.findall(text)
    if matches:
        return matches[-1].strip()
    stripped = text.strip()
    if stripped.startswith(("def ", "import ", "from ")):
        return stripped
    return ""


def verify_mbpp_code(
    completion_or_code: str,
    test_imports: Sequence[str],
    test_list: Sequence[str],
    *,
    timeout_s: float = 2.0,
    max_mem_bytes: int = 1024 * 1024 * 1024,
    extract_fenced: bool = True,
) -> bool:
    """Execute candidate Python code against ``test_imports`` + ``test_list`` in an isolated subprocess."""
    code = extract_python_code(completion_or_code) if extract_fenced else completion_or_code.strip()
    if not code or not test_list:
        return False

    sentinel = f"__MBPP_ALL_PASSED_{secrets.token_hex(8)}__"
    lines: list[str] = [
        "try:",
        "    import resource as _res",
        f"    _res.setrlimit(_res.RLIMIT_AS, ({int(max_mem_bytes)}, {int(max_mem_bytes)}))",
        "except Exception:",
        "    pass",
    ]
    for imp in test_imports:
        imp_s = str(imp).strip()
        if imp_s:
            lines.append(imp_s)
    lines.append(code)
    for tst in test_list:
        tst_s = str(tst).strip()
        if tst_s:
            lines.append(tst_s)
    lines.append(f"print({sentinel!r})")
    program = "\n".join(lines) + "\n"

    with tempfile.TemporaryDirectory() as tmpdir:
        script_path = os.path.join(tmpdir, "candidate_check.py")
        with open(script_path, "w", encoding="utf-8") as fh:
            fh.write(program)
        try:
            cp = subprocess.run(
                [sys.executable, "-B", "-I", script_path],
                cwd=tmpdir,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            return cp.returncode == 0 and sentinel in cp.stdout.splitlines()
        except (subprocess.TimeoutExpired, OSError):
            return False


def tokenize_for_ngrams(text: str) -> list[str]:
    """Normalize text into lowercase alphanumeric/underscore tokens for 4-gram overlap."""
    return _TOKEN_RE.findall(text.lower())


def text_4grams(text: str) -> frozenset[tuple[str, str, str, str]]:
    """Return the set of 4-grams over normalized tokens in ``text``."""
    toks = tokenize_for_ngrams(text)
    if len(toks) < 4:
        return frozenset()
    return frozenset(
        (toks[i], toks[i + 1], toks[i + 2], toks[i + 3])
        for i in range(len(toks) - 3)
    )


def jaccard_similarity(
    s_i: frozenset[Any],
    s_j: frozenset[Any],
    *,
    same_index: bool = False,
) -> float:
    """Jaccard similarity with explicit empty-union convention (1.0 if i == j else 0.0)."""
    union_len = len(s_i | s_j)
    if union_len == 0:
        return 1.0 if same_index else 0.0
    return len(s_i & s_j) / union_len


def compute_pass_at_k(n: int, c: int, k: int) -> float:
    """Unbiased Chen et al. ``pass@k = 1 - C(n - c, k) / C(n, k)``."""
    if n <= 0 or k <= 0:
        return 0.0
    if c <= 0:
        return 0.0
    if k > n:
        k = n
    if n - c < k:
        return 1.0
    return 1.0 - (math.comb(n - c, k) / math.comb(n, k))


def cluster_correct_rollouts(
    traces: Sequence[str],
    *,
    jaccard_threshold: float = 0.55,
) -> list[int]:
    """Deterministic greedy clustering of correct rollout traces at 4-gram Jaccard ``>= threshold``."""
    if not traces:
        return []
    rep_sets: list[frozenset[tuple[str, str, str, str]]] = []
    counts: list[int] = []
    for trace in traces:
        gset = text_4grams(trace)
        assigned = False
        for cid, rep in enumerate(rep_sets):
            if jaccard_similarity(gset, rep, same_index=False) >= jaccard_threshold:
                counts[cid] += 1
                assigned = True
                break
        if not assigned:
            rep_sets.append(gset)
            counts.append(1)
    return counts


def compute_cov_at_k(cluster_sizes: Sequence[int], n: int, k: int = 8) -> float:
    """Closed-form hypergeometric expected distinct solution clusters discovered in ``k`` draws."""
    if n <= 0 or k <= 0 or not cluster_sizes:
        return 0.0
    denom = math.comb(n, k) if n >= k else 1
    total = 0.0
    for m in cluster_sizes:
        if m <= 0:
            continue
        if n - m < k:
            total += 1.0
        else:
            total += 1.0 - (math.comb(n - m, k) / denom)
    return total


def distinct_ngram_ratio(texts: Sequence[str], n: int = 4) -> float:
    """Ratio of unique n-grams to total n-grams across all ``texts``."""
    total = 0
    unique: set[tuple[str, ...]] = set()
    for txt in texts:
        toks = tokenize_for_ngrams(txt)
        if len(toks) < n:
            continue
        for i in range(len(toks) - n + 1):
            ng = tuple(toks[i : i + n])
            unique.add(ng)
            total += 1
    if total == 0:
        return 0.0
    return len(unique) / total
