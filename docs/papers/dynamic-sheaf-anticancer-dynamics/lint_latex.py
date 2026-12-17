#!/usr/bin/env python3
"""Static LaTeX and BibTeX linter for the unified-dynamics-lab preprint.

Checks:
  (a) Balanced braces {}, matching \\begin{env}/\\end{env}, and balanced math delimiters.
  (b) All \\cite* keys resolve in references.bib with zero duplicate BibTeX keys.
  (c) All \\ref/\\eqref/\\autoref/\\cref targets match unique \\label definitions.
  (d) All \\includegraphics and \\input targets exist on disk.
  (e) Zero unescaped bare '_' or numeric '%' outside math mode / URLs / comments.
  (f) Zero CJK characters in any .tex or .bib file (for clean pdflatex/arXiv builds).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

CJK_RE = re.compile(
    r"[\u3000-\u303f\u3040-\u30ff\u3400-\u4dbf\u4e00-\u9fff\uac00-\ud7af\uff00-\uffef]"
)

MATH_ENVS = {
    "equation",
    "equation*",
    "align",
    "align*",
    "gather",
    "gather*",
    "multline",
    "multline*",
    "eqnarray",
    "eqnarray*",
    "flalign",
    "flalign*",
    "alignat",
    "alignat*",
    "math",
    "displaymath",
}

VERBATIM_ENVS = {"verbatim", "verbatim*", "lstlisting", "minted"}

CITE_RE = re.compile(
    r"\\(?:cite|citep|citet|citealp|citealt|citeauthor|citeyear|citenum)\*?"
    r"(?:\s*\[[^\]]*\])*\s*\{([^}]*)\}"
)
LABEL_RE = re.compile(r"\\label\s*\{([^}]*)\}")
REF_RE = re.compile(r"\\(?:eq|auto|page|c|C)?ref\s*\{([^}]*)\}")
INCLUDEGRAPHICS_RE = re.compile(r"\\includegraphics\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}")
INPUT_RE = re.compile(r"\\(?:input|include)\s*\{([^}]*)\}")
BIB_ENTRY_RE = re.compile(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,")
NUMERIC_PERCENT_RE = re.compile(r"(?<!\\)(?:\d+(?:\.\d+)?|\))\s*%")
HARDCODED_SEC_RE = re.compile(r"\bSections?(?:~|\s+)\d+")
BIB_MISSING_BSLASH_ACCENT_RE = re.compile(r"(?<!\\)\{['`^~\"=.]\w\}")


def strip_comments_preserve_lines(text: str) -> str:
    """Replace LaTeX % comments with spaces, preserving line numbers and \\%."""
    out_lines: List[str] = []
    for line in text.splitlines(keepends=False):
        i = 0
        n = len(line)
        comment_idx = None
        while i < n:
            ch = line[i]
            if ch == "\\":
                i += 2
                continue
            if ch == "%":
                comment_idx = i
                break
            i += 1
        if comment_idx is not None:
            out_lines.append(line[:comment_idx])
        else:
            out_lines.append(line)
    return "\n".join(out_lines) + ("\n" if text.endswith("\n") else "")


def check_cjk(path: Path, raw: str, errors: List[str]) -> None:
    for lineno, line in enumerate(raw.splitlines(), start=1):
        m = CJK_RE.search(line)
        if m:
            errors.append(
                f"[CJK] {path.name}:{lineno}: forbidden CJK/fullwidth char {m.group(0)!r}"
            )
        else:
            for ch in line:
                if ord(ch) > 127:
                    errors.append(
                        f"[NON_ASCII] {path.name}:{lineno}: non-ASCII char {ch!r} (U+{ord(ch):04X}); use ASCII/LaTeX escapes"
                    )
                    break


def check_hardcoded_sec_refs(path: Path, clean: str, errors: List[str]) -> None:
    for lineno, line in enumerate(clean.splitlines(), start=1):
        m = HARDCODED_SEC_RE.search(line)
        if m:
            errors.append(
                f"[HARDCODED_SEC_REF] {path.name}:{lineno}: hardcoded {m.group(0)!r}; use \\ref{{...}}"
            )


def _extract_tabular_spec(line: str) -> str | None:
    m = re.search(r"\\begin\s*\{tabular\}\s*\{", line)
    if not m:
        return None
    i = m.end()
    depth = 1
    out: List[str] = []
    while i < len(line) and depth > 0:
        ch = line[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                break
        out.append(ch)
        i += 1
    return "".join(out)


def _count_tabular_cols(spec: str) -> int:
    # Remove balanced @{...}, !{...}, p{...}/m{...}/b{...} properly
    tokens = 0
    i = 0
    n = len(spec)
    while i < n:
        ch = spec[i]
        if ch in ("@", "!") and i + 1 < n and spec[i + 1] == "{":
            i += 2
            depth = 1
            while i < n and depth > 0:
                if spec[i] == "{":
                    depth += 1
                elif spec[i] == "}":
                    depth -= 1
                i += 1
            continue
        if ch in ("p", "m", "b"):
            tokens += 1
            i += 1
            while i < n and spec[i].isspace():
                i += 1
            if i < n and spec[i] == "{":
                i += 1
                depth = 1
                while i < n and depth > 0:
                    if spec[i] == "{":
                        depth += 1
                    elif spec[i] == "}":
                        depth -= 1
                    i += 1
            continue
        if ch in ("l", "c", "r", "X"):
            tokens += 1
        i += 1
    return tokens


def check_tabular_columns(path: Path, clean: str, errors: List[str]) -> None:
    lines = clean.splitlines()
    tab_cols: int | None = None
    row_buf: List[str] = []
    row_start = 0

    def flush_row(line_no: int) -> None:
        nonlocal row_buf
        if tab_cols is None or not row_buf:
            row_buf = []
            return
        row_str = " ".join(row_buf).strip()
        row_buf = []
        if not row_str or row_str in (r"\toprule", r"\midrule", r"\bottomrule"):
            return
        cleaned = re.sub(r"\\(?:toprule|midrule|bottomrule|hline)\b", "", row_str)
        cleaned = re.sub(r"\\(?:cline|cmidrule)(?:\([^)]*\))?\{[^}]*\}", "", cleaned).strip()
        if not cleaned or r"\\" not in cleaned:
            return
        row_body = cleaned.split(r"\\")[0]
        n_amp = len(re.findall(r"(?<!\\)&", row_body))
        mc_spans = [int(x) for x in re.findall(r"\\multicolumn\s*\{(\d+)\}", row_body)]
        eff_cols = n_amp + 1 + sum(k - 1 for k in mc_spans)
        if eff_cols != tab_cols:
            errors.append(
                f"[TABLE_COLS] {path.name}:{line_no}: expected {tab_cols} columns, got {eff_cols} in row"
            )

    for lineno, line in enumerate(lines, start=1):
        spec = _extract_tabular_spec(line)
        if spec is not None:
            tab_cols = _count_tabular_cols(spec)
            row_buf = []
            continue
        if r"\end{tabular}" in line:
            flush_row(lineno)
            tab_cols = None
            continue
        if tab_cols is not None:
            stripped = line.strip()
            if not stripped:
                continue
            if not row_buf:
                row_start = lineno
            row_buf.append(stripped)
            if r"\\" in stripped:
                flush_row(row_start)


def check_numeric_percents(path: Path, raw: str, errors: List[str]) -> None:
    """Catch accidental unescaped % after numbers/parens like '23%' that comment out lines."""
    for lineno, line in enumerate(raw.splitlines(), start=1):
        stripped = line.lstrip()
        if stripped.startswith("%"):
            continue
        # Only inspect outside obvious full-line comments; if a number/% precedes a comment,
        # e.g., '23.0% vs 15%', this flags it.
        m = NUMERIC_PERCENT_RE.search(line)
        if m:
            # Make sure it's not after a genuine comment start earlier on the line
            idx = m.start()
            prefix = line[:idx]
            has_earlier_comment = False
            i = 0
            while i < len(prefix):
                if prefix[i] == "\\":
                    i += 2
                    continue
                if prefix[i] == "%":
                    has_earlier_comment = True
                    break
                i += 1
            if not has_earlier_comment:
                errors.append(
                    f"[UNESCAPED_%] {path.name}:{lineno}: likely unescaped '%' in {m.group(0)!r}"
                )


def mask_arg_commands(text: str) -> str:
    """Mask commands whose brace arguments legally contain underscores or raw text."""
    # Replace \url{...}, \href{...}, \label{...}, \ref{...}, \eqref{...}, \cite*{...},
    # \includegraphics[...]{...}, \input{...}, \bibliography{...}
    patterns = [
        r"\\url\s*\{[^}]*\}",
        r"\\href\s*\{[^}]*\}",
        r"\\label\s*\{[^}]*\}",
        r"\\(?:eq|auto|page|c|C)?ref\s*\{[^}]*\}",
        r"\\(?:cite|citep|citet|citealp|citealt|citeauthor|citeyear|citenum)\*?(?:\s*\[[^\]]*\])*\s*\{[^}]*\}",
        r"\\includegraphics\s*(?:\[[^\]]*\])?\s*\{[^}]*\}",
        r"\\(?:input|include|bibliography|bibliographystyle)\s*\{[^}]*\}",
    ]
    masked = text
    for pat in patterns:
        masked = re.sub(
            pat,
            lambda m: re.sub(r"[^\n]", " ", m.group(0)),
            masked,
        )
    # Also mask \verb<delim>...<delim>
    masked = re.sub(
        r"\\verb\*?([^A-Za-z\s\n])([^\n]*?)\1",
        lambda m: " " * len(m.group(0)),
        masked,
    )
    return masked


def check_tex_structure_and_underscores(
    path: Path, clean_text: str, errors: List[str]
) -> None:
    """Verify balanced {}, \\begin/\\end, math delimiters, and no bare '_' outside math."""
    lines = clean_text.splitlines()
    brace_depth = 0
    env_stack: List[Tuple[str, int]] = []

    # Math state
    in_dollar = False
    dollar_start_line = 0
    in_double_dollar = False
    dd_start_line = 0
    in_paren_math = False
    paren_start_line = 0
    in_bracket_math = False
    bracket_start_line = 0
    verbatim_env: str | None = None

    # Pre-mask command arguments for underscore checking (keep line layout identical)
    underscore_masked_lines = mask_arg_commands(clean_text).splitlines()

    for lineno, line in enumerate(lines, start=1):
        if verbatim_env is not None:
            end_pat = f"\\end{{{verbatim_env}}}"
            if end_pat in line:
                verbatim_env = None
            continue

        # Blank line inside $...$ is invalid in LaTeX
        if line.strip() == "" and in_dollar:
            errors.append(
                f"[MATH_DELIM] {path.name}:{dollar_start_line}: single '$' crosses blank line at line {lineno}"
            )
            in_dollar = False

        # Scan environments on this line
        for m in re.finditer(r"\\(begin|end)\s*\{([^}]+)\}", line):
            kind, env_name = m.group(1), m.group(2).strip()
            if kind == "begin":
                if env_name in VERBATIM_ENVS:
                    verbatim_env = env_name
                    break
                env_stack.append((env_name, lineno))
            else:
                if not env_stack:
                    errors.append(
                        f"[ENV_MISMATCH] {path.name}:{lineno}: unexpected \\end{{{env_name}}}"
                    )
                else:
                    top_env, top_line = env_stack.pop()
                    if top_env != env_name:
                        errors.append(
                            f"[ENV_MISMATCH] {path.name}:{lineno}: \\begin{{{top_env}}} (line {top_line}) closed by \\end{{{env_name}}}"
                        )

        if verbatim_env is not None:
            continue

        in_math_env = any(e in MATH_ENVS for e, _ in env_stack)

        # Token-level scan for braces, math delimiters, and bare underscores
        uline = underscore_masked_lines[lineno - 1] if lineno - 1 < len(underscore_masked_lines) else line
        i = 0
        n = len(line)
        while i < n:
            ch = line[i]
            if ch == "\\":
                if i + 1 < n:
                    nxt = line[i + 1]
                    if nxt == "(":
                        if in_paren_math:
                            errors.append(f"[MATH_DELIM] {path.name}:{lineno}: nested '\\('")
                        in_paren_math = True
                        paren_start_line = lineno
                        i += 2
                        continue
                    if nxt == ")":
                        if not in_paren_math:
                            errors.append(f"[MATH_DELIM] {path.name}:{lineno}: unmatched '\\)'")
                        in_paren_math = False
                        i += 2
                        continue
                    if nxt == "[":
                        if in_bracket_math:
                            errors.append(f"[MATH_DELIM] {path.name}:{lineno}: nested '\\['")
                        in_bracket_math = True
                        bracket_start_line = lineno
                        i += 2
                        continue
                    if nxt == "]":
                        if not in_bracket_math:
                            errors.append(f"[MATH_DELIM] {path.name}:{lineno}: unmatched '\\]'")
                        in_bracket_math = False
                        i += 2
                        continue
                i += 2
                continue

            if ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth -= 1
                if brace_depth < 0:
                    errors.append(f"[BRACE] {path.name}:{lineno}: unmatched closing '}}'")
                    brace_depth = 0
            elif ch == "$":
                if i + 1 < n and line[i + 1] == "$":
                    if in_double_dollar:
                        in_double_dollar = False
                    else:
                        in_double_dollar = True
                        dd_start_line = lineno
                    i += 2
                    continue
                else:
                    if in_dollar:
                        in_dollar = False
                    else:
                        in_dollar = True
                        dollar_start_line = lineno
            elif ch == "_":
                # Check against masked line so \label/\cite/\includegraphics/etc. are ignored
                if i < len(uline) and uline[i] == "_":
                    in_math = (
                        in_dollar
                        or in_double_dollar
                        or in_paren_math
                        or in_bracket_math
                        or in_math_env
                    )
                    if not in_math:
                        errors.append(
                            f"[BARE_UNDERSCORE] {path.name}:{lineno}: unescaped '_' outside math mode"
                        )
            i += 1

    if brace_depth != 0:
        errors.append(
            f"[BRACE] {path.name}: unclosed '{{' at EOF (remaining depth={brace_depth})"
        )
    if env_stack:
        for env_name, env_line in env_stack:
            errors.append(
                f"[ENV_MISMATCH] {path.name}:{env_line}: unclosed \\begin{{{env_name}}}"
            )
    if in_dollar:
        errors.append(f"[MATH_DELIM] {path.name}:{dollar_start_line}: unclosed '$'")
    if in_double_dollar:
        errors.append(f"[MATH_DELIM] {path.name}:{dd_start_line}: unclosed '$$'")
    if in_paren_math:
        errors.append(f"[MATH_DELIM] {path.name}:{paren_start_line}: unclosed '\\('")
    if in_bracket_math:
        errors.append(f"[MATH_DELIM] {path.name}:{bracket_start_line}: unclosed '\\['")


def parse_bibtex(bib_path: Path, errors: List[str]) -> Set[str]:
    if not bib_path.exists():
        errors.append(f"[MISSING_BIB] {bib_path} does not exist")
        return set()
    raw = bib_path.read_text(encoding="utf-8")
    check_cjk(bib_path, raw, errors)

    keys: Set[str] = set()
    for lineno, line in enumerate(raw.splitlines(), start=1):
        m = BIB_ENTRY_RE.match(line.strip())
        if m:
            entry_type = m.group(1).lower()
            key = m.group(2).strip()
            if entry_type in {"string", "preamble", "comment"}:
                continue
            if key in keys:
                errors.append(f"[DUP_BIB_KEY] {bib_path.name}:{lineno}: duplicate key {key!r}")
            keys.add(key)

    # Check overall brace balance in .bib
    depth = 0
    for lineno, line in enumerate(raw.splitlines(), start=1):
        if line.lstrip().startswith("%"):
            continue
        i = 0
        while i < len(line):
            if line[i] == "\\":
                i += 2
                continue
            if line[i] == "{":
                depth += 1
            elif line[i] == "}":
                depth -= 1
                if depth < 0:
                    errors.append(f"[BIB_BRACE] {bib_path.name}:{lineno}: unmatched '}}'")
                    depth = 0
            i += 1
    if depth != 0:
        errors.append(f"[BIB_BRACE] {bib_path.name}: unclosed '{{' at EOF (depth={depth})")

    # Check BibTeX quality: accents, placeholder authors, bare arXiv preprints
    for lineno, line in enumerate(raw.splitlines(), start=1):
        if line.lstrip().startswith("%"):
            continue
        m_acc = BIB_MISSING_BSLASH_ACCENT_RE.search(line)
        if m_acc:
            errors.append(
                f"[BIB_ACCENT] {bib_path.name}:{lineno}: missing backslash in accent {m_acc.group(0)!r}"
            )

    blocks = re.split(r"(?=^@[A-Za-z]+\s*\{)", raw, flags=re.M)
    for b in blocks:
        b = b.strip()
        if not b:
            continue
        m_ent = BIB_ENTRY_RE.match(b)
        if not m_ent:
            continue
        etype, ekey = m_ent.group(1).lower(), m_ent.group(2).strip()
        if etype in {"string", "preamble", "comment"}:
            continue
        if re.search(r"\bauthor\s*=.*\{\{[^}]*\bAuthors\b", b):
            errors.append(f"[BIB_QUALITY] {bib_path.name}: placeholder author in {ekey!r}")
        if re.search(r"journal\s*=\s*\{arXiv preprint\}", b):
            errors.append(f"[BIB_QUALITY] {bib_path.name}: bare 'arXiv preprint' missing arXiv ID in {ekey!r}")
    return keys


def resolve_figure_path(paper_dir: Path, raw_fig: str) -> bool:
    p = paper_dir / raw_fig
    if p.exists():
        return True
    if p.suffix == "":
        for ext in (".pdf", ".png", ".jpg", ".jpeg", ".eps"):
            if (paper_dir / f"{raw_fig}{ext}").exists():
                return True
    return False


def lint_paper(paper_dir: Path) -> Tuple[int, int, Dict[str, int]]:
    errors: List[str] = []
    warnings: List[str] = []

    tex_files = sorted(paper_dir.glob("*.tex"))
    if not tex_files:
        errors.append(f"[NO_TEX] No .tex files found in {paper_dir}")

    bib_path = paper_dir / "references.bib"
    bib_keys = parse_bibtex(bib_path, errors)

    all_labels: Dict[str, Path] = {}
    all_refs: List[Tuple[Path, int, str]] = []
    all_cites: List[Tuple[Path, int, str]] = []
    all_figs: List[Tuple[Path, int, str]] = []
    all_inputs: List[Tuple[Path, int, str]] = []

    for tex_path in tex_files:
        raw = tex_path.read_text(encoding="utf-8")
        check_cjk(tex_path, raw, errors)
        check_numeric_percents(tex_path, raw, errors)
        clean = strip_comments_preserve_lines(raw)
        check_tex_structure_and_underscores(tex_path, clean, errors)
        check_hardcoded_sec_refs(tex_path, clean, errors)
        check_tabular_columns(tex_path, clean, errors)

        for lineno, line in enumerate(clean.splitlines(), start=1):
            for m in LABEL_RE.finditer(line):
                lbl = m.group(1).strip()
                if lbl in all_labels:
                    errors.append(
                        f"[DUP_LABEL] {tex_path.name}:{lineno}: duplicate label {lbl!r} "
                        f"(already in {all_labels[lbl].name})"
                    )
                else:
                    all_labels[lbl] = tex_path

            for m in REF_RE.finditer(line):
                for r in m.group(1).split(","):
                    r_clean = r.strip()
                    if r_clean:
                        all_refs.append((tex_path, lineno, r_clean))

            for m in CITE_RE.finditer(line):
                for c in m.group(1).split(","):
                    c_clean = c.strip()
                    if c_clean:
                        all_cites.append((tex_path, lineno, c_clean))

            for m in INCLUDEGRAPHICS_RE.finditer(line):
                fig = m.group(1).strip()
                if fig:
                    all_figs.append((tex_path, lineno, fig))

            for m in INPUT_RE.finditer(line):
                inp = m.group(1).strip()
                if inp:
                    all_inputs.append((tex_path, lineno, inp))

    for tex_path, lineno, r in all_refs:
        if r not in all_labels:
            errors.append(f"[MISSING_LABEL] {tex_path.name}:{lineno}: undefined ref {r!r}")

    cited_keys: Set[str] = set()
    for tex_path, lineno, c in all_cites:
        cited_keys.add(c)
        if c not in bib_keys:
            errors.append(f"[MISSING_CITE] {tex_path.name}:{lineno}: undefined cite {c!r}")

    for unused in sorted(bib_keys - cited_keys):
        warnings.append(f"[UNUSED_BIB] unused BibTeX key {unused!r}")

    for tex_path, lineno, fig in all_figs:
        if not resolve_figure_path(paper_dir, fig):
            errors.append(f"[MISSING_FIG] {tex_path.name}:{lineno}: missing graphic {fig!r}")

    for tex_path, lineno, inp in all_inputs:
        p = paper_dir / inp
        p_tex = paper_dir / f"{inp}.tex"
        if not p.exists() and not p_tex.exists():
            errors.append(f"[MISSING_INPUT] {tex_path.name}:{lineno}: missing input {inp!r}")

    stats = {
        "tex_files": len(tex_files),
        "bib_keys": len(bib_keys),
        "labels": len(all_labels),
        "refs": len(all_refs),
        "cites": len(all_cites),
        "figures": len(all_figs),
    }

    print(
        f"LaTeX Lint Summary ({paper_dir}): "
        f"{stats['tex_files']} tex, {stats['bib_keys']} bib keys, "
        f"{stats['labels']} labels, {stats['refs']} refs, "
        f"{stats['cites']} cites, {stats['figures']} figures | "
        f"{len(errors)} errors, {len(warnings)} warnings"
    )
    for err in errors:
        print(f"ERROR: {err}", file=sys.stderr)
    for warn in warnings:
        print(f"WARNING: {warn}", file=sys.stderr)

    return len(errors), len(warnings), stats


def main() -> int:
    parser = argparse.ArgumentParser(description="Static LaTeX/BibTeX linter for paper/")
    parser.add_argument(
        "--paper-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to the paper directory containing main.tex and references.bib",
    )
    args = parser.parse_args()
    n_err, n_warn, _ = lint_paper(args.paper_dir.resolve())
    return 0 if (n_err == 0 and n_warn == 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
