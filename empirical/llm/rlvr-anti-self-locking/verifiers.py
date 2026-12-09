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
    out = out.replace("−", "-").replace("–", "-")
    out = out.replace("\\%", "").replace("%", "")
    # Remove thousands commas inside numbers (e.g., 1,234 -> 1234), keep tuple commas
    out = re.sub(r"(?<=\d),(?=\d{3}(?!\d))", "", out)
    # Remove trailing units/punctuation
    out = out.strip().rstrip(".")
    out = re.sub(r"\s+", "", out)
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
    out = _replace_frac_with_div(out)
    out = _replace_sqrt(out)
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
    # Pure fraction or integer/decimal
    if re.fullmatch(r"[-+]?\d+", expr_str):
        return Fraction(int(expr_str), 1)
    if re.fullmatch(r"[-+]?\d+\.\d+", expr_str):
        try:
            return Fraction(expr_str)
        except ValueError:
            pass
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


def _strip_outer_parens(s: str) -> str:
    if len(s) >= 2 and ((s[0] == "(" and s[-1] == ")") or (s[0] == "[" and s[-1] == "]")):
        depth = 0
        for idx, ch in enumerate(s):
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    return s
        return s[1:-1]
    return s


def _has_huge_exponent(expr_str: str) -> bool:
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


def math_answers_equal(pred: str | None, gold: str | None) -> bool:
    """Return True if ``pred`` and ``gold`` match canonically, numerically, or via SymPy."""
    if pred is None or gold is None:
        return False
    np = normalize_math_str(pred)
    ng = normalize_math_str(gold)
    if not np or not ng:
        return False
    if np == ng:
        return True

    # Tuple / list comparison (e.g., polar coordinates (3, \pi/2))
    sp_np = _strip_outer_parens(np)
    sp_ng = _strip_outer_parens(ng)
    p_parts = _split_top_level_comma(sp_np)
    g_parts = _split_top_level_comma(sp_ng)
    if len(p_parts) > 1 and len(p_parts) == len(g_parts):
        return all(math_answers_equal(a, b) for a, b in zip(p_parts, g_parts))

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
