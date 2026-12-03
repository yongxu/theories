#!/usr/bin/env python3
"""-O-safe cross-trilogy citation & receipt verifier for Paper 11 (`EA4`: `EA1 + EA2 + EA3`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Verifies live consistency of all 38 anchored theorems (`S1.1`–`S5.8`) across all 3 Lean 4 packages
(`EA1` `AffectiveAttractors`, `EA2` `CognitiveAttractors`, `EA3` `InterconnectedBecoming`):
1. All 3 verification receipts (`affective-attractors-verification.json`,
   `cognitive-attractors-verification.json`, `interconnected-becoming-verification.json`):
   `status == "passed"`, `python_optimize == True`, `frozen_paths_checked_untouched == True`,
   `tampers_checked == True`, `toolchain == EXPECTED_TOOLCHAIN`, per-module
   `authored_theorem_count == len(authored_theorems)`, package `total_authored_theorems` sum,
   all 3 Core modules `authored_union_axioms == []`, all 3 PhaseTransitions modules
   `authored_union_axioms ⊆ STANDARD_AXIOMS`, receipt SHA-256 match against `citations.json`,
   and live SHA-256 of all 6 `.lean` source files;
2. All 6 live `.lean` sources: exact unique declaration kind (`theorem`), exact 1-based line number,
   complete untruncated normalized `header_signature` (preserving string literals; skipping comments
   and nested `let ... :=`), and zero forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`,
   `native_decide`) outside comments/strings;
3. Anti-drift binding of every citation ID `S1.1`–`S5.8` to its pinned `(package, module, full_name)`
   so coordinated manifest+table ID swaps fail hard; exact `[]` vs exact 3-axiom `Std 3` labeling;
4. `paper-zh.md`: exact 38 unique IDs (`S1.1`–`S5.8`) & 38 unique theorem names matching
   `citations.json` and the §8 Audit Table 1-to-1 (including non-empty premise/conclusion cells),
   exact target `.lean` filename + line anchor matching `entry["file"]`, plus full relative-link
   and `#L<line>` declaration-name/ID binding checks across `paper-zh.md`, `README.md`,
   `companion/REFEREE-AUDIT-LOG.md`, and both non-empty bilingual overviews
   `theories/becoming/FROM-AFFECT-TO-LIVING-DANCE{.zh}.md` (rejecting malformed `#L...` fragments
   and valid-but-wrong Lean declaration targets).

Supports both `--strict-lines` (default) and `--gate` (`papers/verify_collection.py` compatible;
emits `"citations_verified"` in JSON stdout).
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
from html import unescape as html_unescape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
import unicodedata
from urllib.parse import unquote

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
PAPER_PATH = HERE / "paper-zh.md"
CITATIONS_PATH = HERE / "citations.json"
AUDIT_LOG_PATH = HERE / "companion/REFEREE-AUDIT-LOG.md"
OVERVIEW_ZH = REPO_ROOT / "theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.zh.md"
OVERVIEW_EN = REPO_ROOT / "theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.md"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
EXPECTED_ROW = "EA4"
STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

PACKAGE_SPECS: dict[str, dict[str, object]] = {
    "EA1": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json",
        "core": "AffectiveAttractorsCore",
        "phase": "AffectiveAttractorsPhaseTransitions",
        "subdir": "affective-attractors",
        "expected_core_theorems": 27,
        "expected_phase_theorems": 10,
        "expected_total_theorems": 37,
    },
    "EA2": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/cognitive-attractors-verification.json",
        "core": "CognitiveAttractorsCore",
        "phase": "CognitiveAttractorsPhaseTransitions",
        "subdir": "cognitive-attractors",
        "expected_core_theorems": 26,
        "expected_phase_theorems": 12,
        "expected_total_theorems": 38,
    },
    "EA3": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/interconnected-becoming-verification.json",
        "core": "InterconnectedBecomingCore",
        "phase": "InterconnectedBecomingPhaseTransitions",
        "subdir": "interconnected-becoming",
        "expected_core_theorems": 28,
        "expected_phase_theorems": 10,
        "expected_total_theorems": 38,
    },
}

# Pinned mapping ID -> (package, module, full_name) preventing coordinated manifest/table ID swaps.
EXPECTED_ANCHOR_BINDING: dict[str, tuple[str, str, str]] = {
    "S1.1": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes"),
    "S1.2": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.affective_mode_bank_sweet_spot"),
    "S1.3": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes"),
    "S1.4": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.guilt_vs_toxic_shame_exact_separation"),
    "S1.5": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss"),
    "S1.6": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.affective_conflict_three_way_zhige_separation"),
    "S1.7": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.empathy_widening_via_standpoint_invariant"),
    "S1.8": ("EA1", "AffectiveAttractorsPhaseTransitions", "AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis"),
    "S1.9": ("EA1", "AffectiveAttractorsPhaseTransitions", "AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy"),
    "S1.10": ("EA1", "AffectiveAttractorsPhaseTransitions", "AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness"),
    "S2.1": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation"),
    "S2.2": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.positional_score_prefers_sabotage_over_mutual_growth"),
    "S2.3": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.emulation_vs_malicious_envy_three_way_separation"),
    "S2.4": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.egocentric_tom0_blinds_false_belief_coordination"),
    "S2.5": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.tom_nesting_depth_sweet_spot"),
    "S2.6": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation"),
    "S2.7": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care"),
    "S2.8": ("EA2", "CognitiveAttractorsPhaseTransitions", "CognitiveAttractorsDynamics.hedonic_ratchet_vs_bounded_sufficiency_dichotomy"),
    "S2.9": ("EA2", "CognitiveAttractorsPhaseTransitions", "CognitiveAttractorsDynamics.red_queen_positional_arms_race_dichotomy"),
    "S2.10": ("EA2", "CognitiveAttractorsPhaseTransitions", "CognitiveAttractorsDynamics.tom_paranoia_spiral_vs_damped_mentalizing_dichotomy"),
    "S3.1": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.non_self_boundary_relativity_and_whole_collapse"),
    "S3.2": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.cognitive_boundary_covers_feeders_and_refutes_blindspot"),
    "S3.3": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.local_tom_vs_causal_interdependence_duality"),
    "S3.4": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.collapse_stasis_dance_three_way_separation"),
    "S3.5": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.coupled_extraction_vs_cooperation_dichotomy"),
    "S3.6": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.monoculture_vs_diverse_dance_phase_transition"),
    "S4.1": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_joy_static_sufficiency_vs_generative_dance"),
    "S4.2": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_costless_envy_sabotage_backfires_under_interdependence"),
    "S4.3": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_paranoia_severs_dance_synchronization"),
    "S4.4": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_nonself_preserves_dancer_vs_martyrdom_burnout"),
    "S5.1": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.causal_dependence_three_way_exhaustive_partition"),
    "S5.2": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.horizon_discount_phase_boundary_iff"),
    "S5.3": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.regime3_uncoupled_and_retired_feeder_limit"),
    "S5.4": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.continuous_downstream_firewall_not_entails"),
    "S5.5": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.regime4_finite_uncoupling_never_certifies_irrelevance"),
    "S5.6": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.exact_seat_of_shengsheng_boundary_invariance"),
    "S5.7": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.interconnected_becoming_complete_picture_master_theorem"),
    "S5.8": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.interconnected_becoming_phase_transitions_master_synthesis"),
}

EXPECTED_IDS: tuple[str, ...] = tuple(EXPECTED_ANCHOR_BINDING.keys())


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER11 VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str, *, strip_strings: bool = True) -> str:
    """Strip Lean line/block comments; optionally preserve string literal contents for header comparison."""
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  " if strip_strings else src[i : i + 2])
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" " if strip_strings else '"')
                i += 1
            else:
                out.append(("\n" if ch == "\n" else " ") if strip_strings else ch)
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_str = True
            out.append(" " if strip_strings else '"')
            i += 1
        else:
            out.append(ch)
            i += 1
    require(depth == 0, "Unclosed block comment in Lean source")
    require(not in_str, "Unclosed string in Lean source")
    return "".join(out)


def find_top_level_assign(text: str) -> int:
    n = len(text)
    depth = 0
    in_let = False
    in_str = False
    i = 0
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if text[i : i + 3] == "let" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")) and (
                i + 3 == n or text[i + 3].isspace()
            ):
                in_let = True
                i += 3
                continue
            if text[i : i + 2] == ":=":
                if in_let:
                    in_let = False
                    i += 2
                    continue
                return i
        i += 1
    return -1


def normalize_header_preserving_strings(text: str) -> str:
    """Collapse whitespace outside string literals while keeping string literal contents verbatim."""
    out: list[str] = []
    in_str = False
    in_ws = False
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
                continue
            out.append(ch)
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            if in_ws and out:
                out.append(" ")
            in_ws = False
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch.isspace():
            in_ws = True
            i += 1
            continue
        if in_ws and out:
            out.append(" ")
        in_ws = False
        out.append(ch)
        i += 1
    return "".join(out).strip()


def _split_source_lines(src: str) -> list[str]:
    """Split source strictly on CRLF/LF newlines (never U+2028/U+0085), without counting a
    trailing EOF newline as an extra line."""
    if not src:
        return []
    norm = src.replace("\r\n", "\n")
    if norm.endswith("\n"):
        norm = norm[:-1]
    return norm.split("\n")


def extract_complete_header_signature(raw_src: str, start_line_1based: int) -> str:
    cleaned_lines = _split_source_lines(strip_lean_comments(raw_src, strip_strings=False))
    buf: list[str] = []
    in_str = False
    next_decl_re = re.compile(r"^(?:theorem|def|structure|inductive|abbrev|end)\b")
    for idx in range(start_line_1based - 1, len(cleaned_lines)):
        line = cleaned_lines[idx]
        if idx > start_line_1based - 1 and not in_str and next_decl_re.match(line):
            break
        buf.append(line)
        i, n = 0, len(line)
        while i < n:
            ch = line[i]
            if in_str:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
            elif ch == '"':
                in_str = True
            i += 1
        if not in_str:
            joined = "\n".join(buf)
            pos = find_top_level_assign(joined)
            if pos != -1:
                header = normalize_header_preserving_strings(joined[:pos])
                require(bool(header) and not header.endswith(":"), f"Truncated header at L{start_line_1based}: {header!r}")
                return header
    raise RuntimeError(f"Could not locate top-level `:=` for declaration at line {start_line_1based}")


def _split_gfm_row(line: str) -> list[str] | None:
    """Split a GFM table row into cells respecting backslash-escaped pipes `\\|` and inline code spans."""
    s = line.strip()
    if "|" not in s:
        return None
    cells: list[str] = []
    buf: list[str] = []
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n and s[i + 1] == "|":
            buf.append("|")
            i += 2
            continue
        if ch == "`":
            j = i
            while j < n and s[j] == "`":
                j += 1
            run = j - i
            k = j
            close = -1
            while k < n:
                if s[k] == "`":
                    m = k
                    while m < n and s[m] == "`":
                        m += 1
                    if m - k == run:
                        close = m
                        break
                    k = m
                    continue
                k += 1
            if close != -1:
                buf.append(s[i:close])
                i = close
                continue
            buf.append(s[i:j])
            i = j
            continue
        if ch == "|":
            cells.append("".join(buf).strip())
            buf = []
            i += 1
            continue
        buf.append(ch)
        i += 1
    cells.append("".join(buf).strip())
    if s.startswith("|") and cells and cells[0] == "":
        cells = cells[1:]
    if s.endswith("|") and not s.endswith(r"\|") and cells and cells[-1] == "":
        cells = cells[:-1]
    return cells if cells else None


_GFM_DELIM_CELL_RE = re.compile(r"^:?-{1,}:?$")
_GFM_THEMATIC_BREAK_RE = re.compile(r"^ {0,3}(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$")


def _leading_columns(line: str) -> int:
    col = 0
    for ch in line:
        if ch == " ":
            col += 1
        elif ch == "\t":
            col += 4 - (col % 4)
        else:
            break
    return col


def _is_gfm_delimiter_row(line: str, expected_cols: int) -> bool:
    if _leading_columns(line) > 3:
        return False
    cells = _split_gfm_row(line)
    return (
        cells is not None
        and len(cells) == expected_cols
        and all(_GFM_DELIM_CELL_RE.fullmatch(c) is not None for c in cells)
    )


def _extract_gfm_tables(visible_text: str) -> list[tuple[list[str], list[list[str]]]]:
    """Extract rendered GFM tables `(header_cells, body_rows)` from block-masked visible Markdown."""
    lines = _split_source_lines(visible_text)
    tables: list[tuple[list[str], list[list[str]]]] = []
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        if _leading_columns(line) <= 3 and line.strip() and i + 1 < n:
            hdr = _split_gfm_row(line)
            if hdr is not None and len(hdr) >= 2 and _is_gfm_delimiter_row(lines[i + 1], len(hdr)):
                ncols = len(hdr)
                body: list[list[str]] = []
                k = i + 2
                while k < n:
                    row_line = lines[k]
                    if not row_line.strip() or _leading_columns(row_line) > 3:
                        break
                    if (
                        _MD_HEADING_RE.match(row_line)
                        or row_line.lstrip(" ").startswith(">")
                        or _GFM_THEMATIC_BREAK_RE.match(row_line)
                    ):
                        break
                    cells = _split_gfm_row(row_line)
                    if cells is None:
                        break
                    if len(cells) < ncols:
                        cells = cells + [""] * (ncols - len(cells))
                    elif len(cells) > ncols:
                        cells = cells[:ncols]
                    body.append(cells)
                    k += 1
                tables.append((hdr, body))
                i = k
                continue
        i += 1
    return tables


def parse_paper_audit_table(paper_text: str) -> dict[str, dict]:
    """Parse rendered GFM §8 Audit Table rows from block-masked visible Markdown, validating the
    GFM header+delimiter structure and extracting the actual rendered hyperlink inside cell 4 of
    each corresponding row."""
    visible_text = _mask_fences_and_comments(paper_text)
    ref_defs = _extract_ref_defs(paper_text)
    if re.search(r"^ {0,3}## ", visible_text, re.M):
        section = re.search(
            r"^ {0,3}## 8\. [^\n]*Audit Table[^\n]*\n(.*?)(?=^ {0,3}## |\Z)",
            visible_text,
            re.M | re.S,
        )
        require(section is not None, "Missing visible paper section 8 Audit Table")
        visible_text = section.group(1)

    tables = _extract_gfm_tables(visible_text)
    require(bool(tables), "Missing rendered GFM table in section 8 Audit Table")

    rows: dict[str, dict] = {}
    for _hdr, body in tables:
        for cells in body:
            if len(cells) != 6:
                continue
            cid = _rendered_label(cells[0])
            if not re.fullmatch(r"S\d+\.\d+", cid):
                continue
            pkg = _rendered_label(cells[1])
            require(re.fullmatch(r"EA[123]", pkg) is not None, f"Malformed citation row in section 8 (package {pkg!r}): {cells}")
            full_name = _rendered_label(cells[2])
            require(bool(full_name), f"Malformed citation row in section 8 (empty name): {cells}")
            ax_label = _rendered_label(cells[3])
            require(bool(ax_label), f"Malformed citation row in section 8 (empty axioms): {cells}")
            src_links = _iter_rendered_links(cells[4], extra_ref_defs=ref_defs)
            require(
                len(src_links) == 1,
                f"Expected exactly 1 rendered hyperlink in §8 row {cid} source cell, got {len(src_links)}: {cells[4]!r}",
            )
            raw_link_label, link_href = src_links[0]
            link_text = _rendered_label(raw_link_label)
            summary = _rendered_label(cells[5])
            require(cid not in rows, f"Duplicate ID {cid} in paper §8 Audit Table")
            require(bool(summary.strip()), f"Empty summary cell in §8 row {cid}")
            line_m = re.search(r"#L(\d+)$", link_href)
            require(line_m is not None, f"Missing #L<line> anchor in §8 row {cid}: {link_href}")
            rows[cid] = {
                "package": pkg,
                "full_name": full_name,
                "ax_label": ax_label,
                "link_text": link_text,
                "link_href": link_href,
                "line": int(line_m.group(1)),
                "summary": summary.strip(),
            }
    return rows


_MD_HEADING_RE = re.compile(r"^ {0,3}(#{1,6})(?:[ \t]+(.*?))?(?:[ \t]+#+)?[ \t]*$")
_MD_ANCHOR_ATTR_RE = re.compile(r"""<[A-Za-z][^>]*?\s(?:id|name)\s*=\s*(["'])([^"']+)\1""")
_LIST_MARKER_RE = re.compile(r"^([ \t]*)((?:[-*+]|\d{1,9}[.)]))([ \t]+|$)")


_RAW_HTML_OPEN_RE = re.compile(r"^<(pre|script|style|textarea)(?:[ \t>]|$)", re.I)


def _fence_mask(text: str) -> str:
    """Blank fenced code blocks, CommonMark indented code blocks (4+ leading columns outside
    list continuation bodies and paragraph continuations), and CommonMark Type-1 raw HTML blocks
    (`<pre>`, `<script>`, `<style>`, `<textarea>`) while preserving offsets and LF newlines."""
    out = list(text)
    fence: str | None = None
    raw_html_end_re: re.Pattern[str] | None = None
    in_indented_code = False
    indented_base = 4
    can_start_indented = True
    list_content_col: int | None = None

    for lm in re.finditer(r"[^\n]*\n|[^\n]+", text):
        pos, end = lm.start(), lm.end()
        raw_line = lm.group(0)
        line = raw_line[:-1] if raw_line.endswith("\n") else raw_line
        if line.endswith("\r"):
            line = line[:-1]
        indent = _leading_columns(line)
        stripped = line.lstrip(" \t")
        blank = False

        if raw_html_end_re is not None:
            blank = True
            if raw_html_end_re.search(line):
                raw_html_end_re = None
                can_start_indented = True
        elif fence is not None:
            blank = True
            if indent <= 3:
                m_close = re.match(r"(`{3,}|~{3,})", stripped)
                if (
                    m_close
                    and m_close.group(1)[0] == fence[0]
                    and len(m_close.group(1)) >= len(fence)
                    and not stripped[len(m_close.group(1)) :].strip()
                ):
                    fence = None
                    can_start_indented = True
        elif in_indented_code:
            if not stripped:
                blank = False
            elif indent >= indented_base:
                blank = True
            else:
                in_indented_code = False

        if raw_html_end_re is None and fence is None and not in_indented_code and not blank:
            if not stripped:
                can_start_indented = True
            else:
                if indent == 0 and not _LIST_MARKER_RE.match(line):
                    list_content_col = None
                threshold = (
                    list_content_col + 4
                    if (list_content_col is not None and indent >= list_content_col)
                    else 4
                )
                m_raw = _RAW_HTML_OPEN_RE.match(stripped) if indent <= 3 else None
                if can_start_indented and indent >= threshold:
                    in_indented_code = True
                    indented_base = threshold
                    blank = True
                elif m_raw is not None:
                    tag_name = m_raw.group(1).lower()
                    end_re = re.compile(rf"</{tag_name}>", re.I)
                    blank = True
                    if not end_re.search(line):
                        raw_html_end_re = end_re
                    else:
                        can_start_indented = True
                elif indent <= 3 and re.match(r"(`{3,}|~{3,})", stripped):
                    m_open = re.match(r"(`{3,}|~{3,})", stripped)
                    if m_open is not None and not (m_open.group(1)[0] == "`" and "`" in stripped[len(m_open.group(1)) :]):
                        fence = m_open.group(1)
                        blank = True
                        can_start_indented = True
                    else:
                        can_start_indented = False
                elif _MD_HEADING_RE.match(line) or _GFM_THEMATIC_BREAK_RE.match(line):
                    list_content_col = None
                    can_start_indented = True
                else:
                    lm_match = _LIST_MARKER_RE.match(line)
                    max_list_indent = (list_content_col + 3) if list_content_col is not None else 3
                    if lm_match is not None and indent <= max_list_indent:
                        marker_end = _leading_columns(lm_match.group(1)) + len(lm_match.group(2))
                        after_spaces = lm_match.group(3)
                        if after_spaces:
                            pad = _leading_columns(lm_match.group(1) + lm_match.group(2) + after_spaces) - marker_end
                            list_content_col = marker_end + (1 if pad >= 5 else pad)
                        else:
                            list_content_col = marker_end + 1
                        can_start_indented = not stripped[len(lm_match.group(2)) :].strip()
                    else:
                        can_start_indented = False

        if blank:
            for i in range(pos, end):
                if out[i] != "\n":
                    out[i] = " "
    return "".join(out)


def _code_mask(text: str) -> str:
    """Blank both fenced code blocks and inline code spans (matching `tools/research/moves.py`)."""
    masked = _fence_mask(text)
    runs = [(m.start(), m.end()) for m in re.finditer(r"`+", masked)]
    by_length: dict[int, list[int]] = defaultdict(list)
    for k, (a, b) in enumerate(runs):
        by_length[b - a].append(k)
    position = {k: i for ks in by_length.values() for i, k in enumerate(ks)}
    result, k, done = list(masked), 0, -1
    while k < len(runs):
        a, b = runs[k]
        if a < done:
            k += 1
            continue
        same = by_length[b - a]
        i = position[k] + 1
        while i < len(same) and runs[same[i]][0] < done:
            i += 1
        if i < len(same) and "\n\n" not in masked[b : runs[same[i]][0]]:
            end = runs[same[i]][1]
            for x in range(a, end):
                if result[x] != "\n":
                    result[x] = " "
            done = end
        k += 1
    return "".join(result)


def _slug_text(heading: str) -> str:
    heading = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    heading = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    heading = re.sub(r"\[([^\]]*)\]\[[^\]]*\]", r"\1", heading)
    heading = re.sub(r"<[^>]*>", "", heading)
    heading = heading.replace("`", "")
    heading = re.sub(r"(?<![\w])[*_]+|[*_]+(?![\w])", "", heading)
    heading = re.sub(r"&(?:[a-zA-Z]+|#\d+);", "", heading)
    return heading


def _github_slug(heading: str) -> str:
    text = _slug_text(heading).strip().lower()
    kept = "".join(
        c
        for c in text
        if c in " -" or unicodedata.category(c)[0] in "LMN" or unicodedata.category(c) == "Pc"
    )
    return kept.replace(" ", "-")


_HTML_ENTITY_RE = re.compile(r"&(?:[A-Za-z][A-Za-z0-9]{1,31}|#\d{1,7}|#[xX][0-9A-Fa-f]{1,6});")
_INLINE_HTML_TAG_RE = re.compile(r"<!--.*?-->|</?[A-Za-z][A-Za-z0-9-]*(?:\s+[^<>]*)?/?>", re.S)


def _rendered_label(label: str) -> str:
    """Render a CommonMark+GFM inline label to its visible plain text:
    - preserves code spans verbatim (stripping CommonMark single leading/trailing pad spaces);
    - unescapes backslash ASCII punctuation and HTML character references outside code spans;
    - strips HTML tags/comments outside code spans;
    - resolves CommonMark `*`/`_` and GFM `~` emphasis delimiters (including intraword `S5.**7**`)
      while keeping intraword `_` in Lean identifiers (`real_thm`) intact."""
    tokens: list[list] = []  # ["lit", str] or ["delim", ch, cur_cnt, orig_cnt, can_open, can_close]
    i, n = 0, len(label)
    while i < n:
        ch = label[i]
        if ch == "`":
            j = i
            while j < n and label[j] == "`":
                j += 1
            run_len = j - i
            k = j
            close_start = -1
            while k < n:
                if label[k] == "`":
                    m = k
                    while m < n and label[m] == "`":
                        m += 1
                    if m - k == run_len:
                        close_start = k
                        break
                    k = m
                    continue
                k += 1
            if close_start != -1:
                inner = label[j:close_start].replace("\n", " ")
                if len(inner) >= 2 and inner[0] == " " and inner[-1] == " " and inner.strip(" "):
                    inner = inner[1:-1]
                tokens.append(["lit", inner])
                i = close_start + run_len
                continue
            tokens.append(["lit", label[i:j]])
            i = j
            continue
        if ch == "\\" and i + 1 < n and label[i + 1] in "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~":
            tokens.append(["lit", label[i + 1]])
            i += 2
            continue
        if ch == "<":
            tm = _INLINE_HTML_TAG_RE.match(label, i)
            if tm is not None:
                i = tm.end()
                continue
        if ch == "&":
            em = _HTML_ENTITY_RE.match(label, i)
            if em is not None:
                tokens.append(["lit", html_unescape(em.group(0))])
                i = em.end()
                continue
        if ch in ("*", "_", "~"):
            j = i
            while j < n and label[j] == ch:
                j += 1
            cnt = j - i
            before = label[i - 1] if i > 0 else "\n"
            after = label[j] if j < n else "\n"
            b_ws = before.isspace()
            a_ws = after.isspace()
            b_p = (not b_ws) and (unicodedata.category(before)[0] in "PS")
            a_p = (not a_ws) and (unicodedata.category(after)[0] in "PS")
            left_flank = (not a_ws) and ((not a_p) or b_ws or b_p)
            right_flank = (not b_ws) and ((not b_p) or a_ws or a_p)
            if ch == "_":
                can_open = left_flank and ((not right_flank) or b_p)
                can_close = right_flank and ((not left_flank) or a_p)
            else:
                can_open = left_flank
                can_close = right_flank
            tokens.append(["delim", ch, cnt, cnt, can_open, can_close])
            i = j
            continue
        tokens.append(["lit", ch])
        i += 1

    # CommonMark emphasis / GFM strikethrough delimiter matching
    for idx, tok in enumerate(tokens):
        if tok[0] != "delim":
            continue
        while tok[2] > 0 and tok[5]:  # cur_cnt > 0 and can_close
            ch = tok[1]
            opener_idx = -1
            for k in range(idx - 1, -1, -1):
                cand = tokens[k]
                if cand[0] != "delim" or cand[1] != ch or cand[2] <= 0 or not cand[4]:
                    continue
                if ch == "~":
                    if cand[2] != tok[2] or tok[2] > 2:
                        continue
                elif (cand[4] and cand[5]) or (tok[4] and tok[5]):
                    if (cand[3] + tok[3]) % 3 == 0 and not (cand[3] % 3 == 0 and tok[3] % 3 == 0):
                        continue
                opener_idx = k
                break
            if opener_idx == -1:
                break
            opener = tokens[opener_idx]
            use = tok[2] if ch == "~" else (2 if (opener[2] >= 2 and tok[2] >= 2) else 1)
            opener[2] -= use
            tok[2] -= use
            for mid in range(opener_idx + 1, idx):
                if tokens[mid][0] == "delim":
                    tokens[mid][4] = False
                    tokens[mid][5] = False

    parts = []
    for tok in tokens:
        if tok[0] == "lit":
            parts.append(tok[1])
        elif tok[2] > 0:
            parts.append(tok[1] * tok[2])
    return "".join(parts).strip()


def _mask_fences_and_comments(text: str) -> str:
    """Blank fenced code blocks and real HTML comments in CommonMark left-to-right precedence
    order, keeping inline code spans visible so literal `<!--` inside inline code never blanks
    subsequent headings or table rows."""
    fenced = _fence_mask(text)
    out = list(fenced)
    i, n = 0, len(fenced)
    while i < n:
        if fenced[i] == "`":
            j = i
            while j < n and fenced[j] == "`":
                j += 1
            run_len = j - i
            k = j
            close_end = -1
            while k < n:
                if fenced[k : k + 2] == "\n\n":
                    break
                if fenced[k] == "`":
                    m = k
                    while m < n and fenced[m] == "`":
                        m += 1
                    if m - k == run_len:
                        close_end = m
                        break
                    k = m
                    continue
                k += 1
            i = close_end if close_end != -1 else j
            continue
        if fenced[i : i + 4] == "<!--":
            end = fenced.find("-->", i + 4)
            stop = (end + 3) if end != -1 else n
            for x in range(i, stop):
                if out[x] != "\n":
                    out[x] = " "
            i = stop
            continue
        i += 1
    return "".join(out)


def _non_rendered_mask(text: str) -> str:
    """Blank fenced code blocks, then scan left-to-right to blank inline code spans and HTML
    comments in CommonMark precedence order while preserving offsets and newlines."""
    fenced = _fence_mask(text)
    out = list(fenced)
    i, n = 0, len(fenced)
    while i < n:
        if fenced[i : i + 4] == "<!--":
            end = fenced.find("-->", i + 4)
            stop = (end + 3) if end != -1 else n
            for x in range(i, stop):
                if out[x] != "\n":
                    out[x] = " "
            i = stop
            continue
        if fenced[i] == "`":
            j = i
            while j < n and fenced[j] == "`":
                j += 1
            run_len = j - i
            k = j
            close_end = -1
            while k < n:
                if fenced[k : k + 2] == "\n\n":
                    break
                if fenced[k] == "`":
                    m = k
                    while m < n and fenced[m] == "`":
                        m += 1
                    if m - k == run_len:
                        close_end = m
                        break
                    k = m
                    continue
                k += 1
            if close_end != -1:
                for x in range(i, close_end):
                    if out[x] != "\n":
                        out[x] = " "
                i = close_end
                continue
            i = j
            continue
        i += 1
    return "".join(out)


def _norm_ref_label(label: str) -> str:
    return re.sub(r"\s+", " ", label.strip()).casefold()


_REF_DEF_RE = re.compile(
    r"""^ {0,3}\[([^\]\n]+)\]:[ \t]*(?:\n[ \t]*)?(?:<([^>\n]+)>|(\S+))(?:[ \t]+(?:"[^"\n]*"|'[^'\n]*'|\([^)\n]*\)))?[ \t]*$""",
    re.M,
)


def _parse_inline_dest(text: str, start_after_lparen: int) -> tuple[str, int] | None:
    """Parse `(dest [title])` starting immediately after `(`. Returns `(unescaped_dest, close_paren_idx)` or None."""
    n = len(text)
    k = start_after_lparen
    while k < n and text[k] in " \t\n":
        k += 1
    if k >= n:
        return None
    if text[k] == "<":
        k += 1
        dest_start = k
        while k < n and text[k] not in ">\n":
            if text[k] == "\\" and k + 1 < n:
                k += 2
                continue
            k += 1
        if k >= n or text[k] != ">":
            return None
        dest = text[dest_start:k]
        k += 1
    else:
        dest_start = k
        pdepth = 0
        while k < n and text[k] not in " \t\n":
            if text[k] == "\\" and k + 1 < n:
                k += 2
                continue
            if text[k] == "(":
                pdepth += 1
            elif text[k] == ")":
                if pdepth == 0:
                    break
                pdepth -= 1
            k += 1
        dest = text[dest_start:k]
    if not dest:
        return None
    while k < n and text[k] in " \t\n":
        k += 1
    if k < n and text[k] in ('"', "'", "("):
        delim = ")" if text[k] == "(" else text[k]
        k += 1
        while k < n and text[k] != delim:
            if text[k] == "\\" and k + 1 < n:
                k += 2
                continue
            k += 1
        if k >= n or text[k] != delim:
            return None
        k += 1
        while k < n and text[k] in " \t\n":
            k += 1
    if k >= n or text[k] != ")":
        return None
    dest = html_unescape(re.sub(r"\\([!\"#$%&'()*+,\-./:;<=>?@\[\\\]^_`{|}~])", r"\1", dest))
    return dest, k


def _find_matching_rbracket(scan_masked: str, open_bracket: int) -> int:
    """Find matching `]` for `[` at `open_bracket` within the same paragraph, or -1."""
    n = len(scan_masked)
    depth = 0
    j = open_bracket + 1
    while j < n:
        if j > open_bracket + 1 and scan_masked[j] == "\n" and scan_masked[j - 1] == "\n":
            return -1
        ch = scan_masked[j]
        if ch == "[" and scan_masked[j - 1] != "\\":
            depth += 1
        elif ch == "]" and scan_masked[j - 1] != "\\":
            if depth == 0:
                return j
            depth -= 1
        j += 1
    return -1


class _HTMLAnchorExtractor(HTMLParser):
    """Stdlib HTML5 attribute parser for `<a>` elements: reads ONLY exact `href` (never `data-href`)
    and slices visible inner text from the original source using line/column offsets."""

    def __init__(self, raw_text: str, line_starts: list[int], is_consumed_fn) -> None:
        super().__init__(convert_charrefs=False)
        self._raw = raw_text
        self._line_starts = line_starts
        self._is_consumed = is_consumed_fn
        self._active: tuple[int, int, str] | None = None
        self.anchors: list[tuple[int, str, str]] = []

    def _offset(self) -> int:
        ln, col = self.getpos()
        return self._line_starts[ln - 1] + col

    def _flush_active(self, end_off: int) -> None:
        if self._active is None:
            return
        start_off, inner_start, href = self._active
        inner_raw = self._raw[inner_start:end_off]
        self.anchors.append((start_off, inner_raw, href))
        self._active = None

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag.lower() != "a":
            return
        start_off = self._offset()
        if self._active is not None:
            self._flush_active(start_off)
        if self._is_consumed(start_off):
            return
        href: str | None = None
        for attr_name, attr_val in attrs:
            if attr_name.lower() == "href" and attr_val is not None:
                # HTMLParser has ALREADY entity-decoded attribute values once; do NOT decode again.
                href = attr_val.strip()
                break
        if href:
            raw_tag = self.get_starttag_text() or ""
            self._active = (start_off, start_off + len(raw_tag), href)

    def handle_endtag(self, tag: str) -> None:
        if tag.lower() != "a" or self._active is None:
            return
        self._flush_active(self._offset())

    def close(self) -> None:
        super().close()
        if self._active is not None:
            self._flush_active(len(self._raw))


def _extract_ref_defs(text: str) -> dict[str, str]:
    """Extract CommonMark reference-link definitions outside code blocks, inline code, and comments."""
    masked = _non_rendered_mask(text)
    ref_defs: dict[str, str] = {}
    for m in _REF_DEF_RE.finditer(masked):
        raw_key = text[m.start(1) : m.end(1)]
        norm_key = _norm_ref_label(raw_key)
        dest_grp = 2 if m.group(2) is not None else 3
        raw_dest = html_unescape(
            re.sub(r"\\([!\"#$%&'()*+,\-./:;<=>?@\[\\\]^_`{|}~])", r"\1", text[m.start(dest_grp) : m.end(dest_grp)])
        )
        if norm_key and norm_key not in ref_defs:
            ref_defs[norm_key] = raw_dest
    return ref_defs


def _iter_rendered_links(text: str, *, extra_ref_defs: dict[str, str] | None = None) -> list[tuple[str, str]]:
    """Extract rendered Markdown & HTML hyperlink nodes `(raw_label, destination)` outside fenced
    code blocks, indented code blocks, inline code spans, and HTML comments:
    - consumes ALL Markdown images (`![...](...)`, `![...][ref]`, `![...][]`, `![...]`) first so
      neither image alt text nor image reference keys are ever mistaken for hyperlinks;
    - parses inline links `[label](dest "title")` with `<dest>` and balanced parens;
    - resolves full `[label][ref]`, collapsed `[label][]`, and shortcut `[label]` reference links;
    - extracts HTML `<a href="...">inner</a>` via stdlib `HTMLParser` (exact `href` only)."""
    masked = _non_rendered_mask(text)
    ref_defs: dict[str, str] = dict(extra_ref_defs) if extra_ref_defs else {}
    ref_def_spans: list[tuple[int, int]] = []
    for m in _REF_DEF_RE.finditer(masked):
        raw_key = text[m.start(1) : m.end(1)]
        norm_key = _norm_ref_label(raw_key)
        dest_grp = 2 if m.group(2) is not None else 3
        raw_dest = html_unescape(
            re.sub(r"\\([!\"#$%&'()*+,\-./:;<=>?@\[\\\]^_`{|}~])", r"\1", text[m.start(dest_grp) : m.end(dest_grp)])
        )
        if norm_key and norm_key not in ref_defs:
            ref_defs[norm_key] = raw_dest
        ref_def_spans.append((m.start(), m.end()))

    scan_chars = list(masked)
    for a, b in ref_def_spans:
        for i in range(a, b):
            if scan_chars[i] != "\n":
                scan_chars[i] = " "
    scan_masked = "".join(scan_chars)
    n = len(scan_masked)

    found: list[tuple[int, str, str]] = []
    consumed: list[tuple[int, int]] = []

    def is_consumed(idx: int) -> bool:
        return any(a <= idx < b for a, b in consumed)

    # 0. Consume ALL Markdown images (`![alt](dest)`, `![alt][ref]`, `![alt][]`, `![alt]`)
    i = 0
    while i < n:
        if scan_masked[i : i + 2] == "![" and (i == 0 or scan_masked[i - 1] != "\\"):
            close_idx = _find_matching_rbracket(scan_masked, i + 1)
            if close_idx != -1:
                if close_idx + 1 < n and scan_masked[close_idx + 1] == "(":
                    parsed = _parse_inline_dest(text, close_idx + 2)
                    if parsed is not None:
                        _dest, end_paren = parsed
                        consumed.append((i, end_paren + 1))
                        i = end_paren + 1
                        continue
                if close_idx + 1 < n and scan_masked[close_idx + 1] == "[":
                    r_end = _find_matching_rbracket(scan_masked, close_idx + 1)
                    if r_end != -1:
                        raw_alt = text[i + 2 : close_idx]
                        raw_ref = text[close_idx + 2 : r_end]
                        key = _norm_ref_label(raw_alt if not raw_ref.strip() else raw_ref)
                        if key in ref_defs:
                            consumed.append((i, r_end + 1))
                            i = r_end + 1
                            continue
                raw_alt = text[i + 2 : close_idx]
                if _norm_ref_label(raw_alt) in ref_defs:
                    consumed.append((i, close_idx + 1))
                    i = close_idx + 1
                    continue
        i += 1

    # 1. Inline hyperlinks `[label](dest ...)` (excluding already-consumed images)
    pos = 0
    while True:
        close_idx = scan_masked.find("](", pos)
        if close_idx == -1:
            break
        pos = close_idx + 2
        if is_consumed(close_idx):
            continue
        depth = 0
        open_idx = -1
        j = close_idx - 1
        while j >= 0:
            if j > 0 and scan_masked[j] == "\n" and scan_masked[j - 1] == "\n":
                break
            ch = scan_masked[j]
            if ch == "]" and (j == 0 or scan_masked[j - 1] != "\\"):
                depth += 1
            elif ch == "[" and (j == 0 or scan_masked[j - 1] != "\\"):
                if depth == 0:
                    open_idx = j
                    break
                depth -= 1
            j -= 1
        if open_idx == -1 or is_consumed(open_idx):
            continue
        if open_idx > 0 and scan_masked[open_idx - 1] == "!" and (open_idx == 1 or scan_masked[open_idx - 2] != "\\"):
            continue
        parsed = _parse_inline_dest(text, close_idx + 2)
        if parsed is None:
            continue
        dest, end_paren = parsed
        raw_label = text[open_idx + 1 : close_idx]
        found.append((open_idx, raw_label, dest))
        consumed.append((open_idx, end_paren + 1))
        pos = end_paren + 1

    # 2. Reference-style hyperlinks `[label][ref]`, `[label][]`, and shortcut `[label]`
    if ref_defs:
        i = 0
        while i < n:
            if scan_masked[i] != "[" or (i > 0 and scan_masked[i - 1] == "\\") or is_consumed(i):
                i += 1
                continue
            if i > 0 and scan_masked[i - 1] == "!" and (i == 1 or scan_masked[i - 2] != "\\"):
                i += 1
                continue
            close_idx = _find_matching_rbracket(scan_masked, i)
            if close_idx == -1 or is_consumed(close_idx):
                i += 1
                continue
            raw_label = text[i + 1 : close_idx]
            if close_idx + 1 < n and scan_masked[close_idx + 1] == "[":
                r_end = _find_matching_rbracket(scan_masked, close_idx + 1)
                if r_end != -1 and not is_consumed(r_end):
                    raw_ref = text[close_idx + 2 : r_end]
                    key = _norm_ref_label(raw_label if not raw_ref.strip() else raw_ref)
                    if key in ref_defs:
                        found.append((i, raw_label, ref_defs[key]))
                        consumed.append((i, r_end + 1))
                        i = r_end + 1
                        continue
            key = _norm_ref_label(raw_label)
            if key in ref_defs and not (close_idx + 1 < n and scan_masked[close_idx + 1] == "("):
                found.append((i, raw_label, ref_defs[key]))
                consumed.append((i, close_idx + 1))
                i = close_idx + 1
                continue
            i += 1

    # 3. Rendered HTML `<a href="...">inner</a>` via stdlib HTMLParser (exact `href` attribute only)
    line_starts = [0]
    for idx_ch, ch in enumerate(scan_masked):
        if ch == "\n":
            line_starts.append(idx_ch + 1)
    extractor = _HTMLAnchorExtractor(text, line_starts, is_consumed)
    extractor.feed(scan_masked)
    extractor.close()
    found.extend(extractor.anchors)

    found.sort(key=lambda item: item[0])
    return [(lbl, dest) for _off, lbl, dest in found]


def _extract_md_anchors(md_text: str) -> set[str]:
    """Extract GitHub heading anchors (ATX/setext with `-1`, `-2` duplicate suffixes, preserving
    visible inline-code text in headings and never letting literal `<!--` inside inline code hide
    later headings) and HTML ids outside YAML front matter, code, and HTML comments."""
    visible = _mask_fences_and_comments(md_text)
    lines = _split_source_lines(visible)
    start = 0
    if lines and lines[0].strip() == "---":
        for k in range(1, len(lines)):
            if lines[k].strip() in ("---", "..."):
                start = k + 1
                break
    found: set[str] = set()
    counts: dict[str, int] = {}

    def add(heading: str) -> None:
        slug = _github_slug(heading)
        if not slug:
            return
        n = counts.get(slug, 0)
        counts[slug] = n + 1
        found.add(slug if not n else f"{slug}-{n}")

    previous = ""
    for k in range(start, len(lines)):
        line = lines[k]
        m = _MD_HEADING_RE.match(line)
        if m:
            add(m.group(2) or "")
            previous = ""
            continue
        if (
            previous.strip()
            and re.match(r"^ {0,3}(=+|-+)[ \t]*$", line)
            and not re.match(r"^ {0,3}([-*+]|\d+[.)])\s", previous)
            and not previous.lstrip().startswith(("|", ">"))
            and not _MD_HEADING_RE.match(previous)
        ):
            add(previous.strip())
            previous = ""
            continue
        previous = line
    body_non_rendered_masked = _non_rendered_mask("\n".join(lines[start:]))
    found |= {m.group(2) for m in _MD_ANCHOR_ATTR_RE.finditer(body_non_rendered_masked)}
    return found


_LEAN_DECL_RE = re.compile(
    r"^(?:(?:noncomputable|private|protected|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|def|structure|inductive|abbrev|class|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_LEAN_NS_RE = re.compile(r"^(namespace|end)\s+([A-Za-z_][A-Za-z0-9_'.]*)")


def _parse_lean_file_decls(raw_src: str) -> dict[int, tuple[str, str]]:
    """Map 1-based declaration line numbers in `raw_src` to `(short_name, qualified_full_name)`."""
    lines = _split_source_lines(strip_lean_comments(raw_src, strip_strings=True))
    ns: list[str] = []
    out: dict[int, tuple[str, str]] = {}
    for idx, line in enumerate(lines, start=1):
        nm = _LEAN_NS_RE.match(line)
        if nm:
            parts = nm.group(2).split(".")
            if nm.group(1) == "namespace":
                ns.extend(parts)
            elif len(parts) <= len(ns) and ns[-len(parts) :] == parts:
                del ns[-len(parts) :]
            continue
        m = _LEAN_DECL_RE.match(line)
        if m:
            raw_name = m.group(1)
            short_name = raw_name.split(".")[-1]
            full_name = ".".join(ns + [raw_name]) if ns else raw_name
            out[idx] = (short_name, full_name)
    return out


def build_lean_decl_index(
    sources: dict[tuple[str, str], str],
    receipts_data: dict[str, dict],
    lean_root: Path,
) -> dict[str, set[tuple[Path, int]]]:
    """Index every Lean declaration (including `noncomputable`/`private`/`protected` modifiers)
    across all loaded `.lean` sources by BOTH short name and qualified name (including dotted
    suffixes) -> set of canonical `(resolved_path, 1based_line)` pairs."""
    decl_index: dict[str, set[tuple[Path, int]]] = defaultdict(set)
    for (pkg, mod_key), raw in sources.items():
        fpath = (lean_root / receipts_data[pkg]["modules"][mod_key]["file"]).resolve()
        for ln, (short_name, full_name) in _parse_lean_file_decls(raw).items():
            decl_index[short_name].add((fpath, ln))
            parts = full_name.split(".")
            for k in range(len(parts) - 1):
                decl_index[".".join(parts[k:])].add((fpath, ln))
    return dict(decl_index)


def verify_markdown_links(
    md_path: Path,
    by_id: dict[str, dict] | None = None,
    lean_root: Path | None = None,
    *,
    decl_index: dict[str, set[tuple[Path, int]]] | None = None,
    min_lean_links: int = 0,
) -> int:
    """Verify every rendered hyperlink node and `#L...` / `#heading` anchor in `md_path`:
    - ignores fenced code blocks, inline code spans, HTML comments, and Markdown images (inline & ref);
    - resolves inline links (including optional titles), reference-style links, and HTML `<a>` tags
      via stdlib `HTMLParser` (exact `href` attribute only);
    - binds recognized citation-ID (`S#.#`), `File.lean#L...`, and indexed Lean declaration labels
      (including `noncomputable def` and namespace-qualified names) BEFORE destination-syntax
      branches, requiring exact canonical `.lean#L<line>` targeting;
    - validates both internal and cross-file `.md#fragment` anchors and CRLF/LF bounds-checked
      `#L<n>` / `#L<a>-L<b>` line ranges."""
    text = md_path.read_text(encoding="utf-8")
    require(bool(text.strip()), f"Empty markdown document: {md_path.name}")
    md_cache: dict[Path, tuple[set[str], int]] = {
        md_path.resolve(): (_extract_md_anchors(text), len(_split_source_lines(text)))
    }
    lean_decl_cache: dict[Path, tuple[int, dict[int, tuple[str, str]]]] = {}
    known_decls: dict[str, set[tuple[Path, int]]] = {}
    if decl_index is not None:
        for k, v in decl_index.items():
            known_decls[k] = set(v)
    if by_id is not None and lean_root is not None:
        for entry in by_id.values():
            if "full_name" in entry and "file" in entry and "line" in entry:
                loc = ((lean_root / entry["file"]).resolve(), int(entry["line"]))
                full_name = entry["full_name"]
                short = full_name.split(".")[-1]
                known_decls.setdefault(short, set()).add(loc)
                known_decls.setdefault(full_name, set()).add(loc)

    def get_lean_decls(target_path: Path) -> tuple[int, dict[int, tuple[str, str]]]:
        resolved = target_path.resolve()
        if resolved not in lean_decl_cache:
            raw_lean = resolved.read_text(encoding="utf-8")
            lean_decl_cache[resolved] = (len(_split_source_lines(raw_lean)), _parse_lean_file_decls(raw_lean))
        return lean_decl_cache[resolved]

    def check_md_fragment(target_path: Path, raw_frag: str, raw_href: str) -> None:
        wanted = unquote(raw_frag)
        resolved = target_path.resolve()
        if resolved not in md_cache:
            target_text = resolved.read_text(encoding="utf-8")
            md_cache[resolved] = (_extract_md_anchors(target_text), len(_split_source_lines(target_text)))
        anchors, total_lines = md_cache[resolved]
        line_m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", wanted)
        if line_m is not None:
            start_ln = int(line_m.group(1))
            end_ln = int(line_m.group(2)) if line_m.group(2) is not None else start_ln
            ok = 1 <= start_ln <= end_ln <= total_lines
        else:
            ok = bool(wanted) and (wanted in anchors or wanted.lower() in anchors)
        require(ok, f"Broken markdown anchor {raw_href} in {md_path.name}")

    checked = 0
    validated_lean_decl_links = 0
    for label, raw_href in _iter_rendered_links(text):
        rendered = _rendered_label(label)
        is_cid_label = bool(re.fullmatch(r"S\d+\.\d+", rendered))
        is_file_line_label = bool(re.fullmatch(r"[A-Za-z0-9_.-]+\.lean#L\d+", rendered))
        is_ident_label = bool(
            not is_cid_label
            and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", rendered)
            and not rendered.endswith(".lean")
        )
        has_ns = "." in rendered
        short_candidate = rendered.split(".")[-1] if is_ident_label else ""
        is_known_decl_label = bool(
            is_ident_label and (rendered in known_decls or short_candidate in known_decls)
        )

        is_external = raw_href.lower().startswith(("http://", "https://", "mailto:"))
        if is_cid_label and by_id is not None:
            require(
                not is_external and not raw_href.startswith("#"),
                f"Citation ID link [{label}]({raw_href}) in {md_path.name} must target its pinned .lean#L<line> file",
            )
        if is_file_line_label:
            require(
                not is_external and not raw_href.startswith("#"),
                f"Lean file-line link [{label}]({raw_href}) in {md_path.name} must target a .lean#L<line> file",
            )
        if is_known_decl_label:
            require(
                not is_external and not raw_href.startswith("#"),
                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} must target its canonical .lean#L<line> source",
            )

        if is_external:
            continue
        if raw_href.startswith("#"):
            check_md_fragment(md_path, raw_href[1:], raw_href)
            checked += 1
            continue
        if "#" in raw_href:
            rel, frag = raw_href.split("#", 1)
        else:
            rel, frag = raw_href, ""
        target = (md_path.parent / rel).resolve()
        require(target.exists(), f"Broken relative link in {md_path.name}: {raw_href}")
        checked += 1

        if is_cid_label and by_id is not None:
            require(
                target.suffix == ".lean" and bool(frag),
                f"Citation ID link [{label}]({raw_href}) in {md_path.name} must target its pinned .lean#L<line> file",
            )
        if is_file_line_label:
            require(
                target.suffix == ".lean" and bool(frag),
                f"Lean file-line link [{label}]({raw_href}) in {md_path.name} must target a .lean#L<line> file",
            )
        if is_known_decl_label:
            require(
                target.suffix == ".lean" and bool(frag),
                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} must target its canonical .lean#L<line> source",
            )

        if target.suffix == ".md" and frag:
            check_md_fragment(target, frag, raw_href)
        elif target.suffix == ".lean":
            if not frag:
                require(
                    not (is_cid_label or is_ident_label or is_file_line_label),
                    f"Missing #L<line> anchor on Lean link [{label}]({raw_href}) in {md_path.name}",
                )
            else:
                require(
                    re.fullmatch(r"L\d+", frag) is not None,
                    f"Malformed Lean line fragment in {md_path.name}: {raw_href}",
                )
                ln = int(frag[1:])
                total_lean_lines, decl_map = get_lean_decls(target)
                require(1 <= ln <= total_lean_lines, f"Line anchor out of bounds in {md_path.name}: {raw_href}")
                require(
                    ln in decl_map,
                    f"Lean anchor {raw_href} in {md_path.name} does not land on a declaration",
                )
                actual_short, actual_full = decl_map[ln]
                if is_cid_label:
                    if by_id is not None:
                        require(rendered in by_id, f"Unknown citation ID link {rendered} in {md_path.name}")
                        entry = by_id[rendered]
                        if lean_root is not None:
                            expected_target = (lean_root / entry["file"]).resolve()
                            require(
                                target == expected_target,
                                f"Citation link {rendered} in {md_path.name} points to wrong file {target} != {expected_target}",
                            )
                        require(
                            ln == int(entry["line"]),
                            f"Citation link {rendered} in {md_path.name} points to wrong line L{ln} != L{entry['line']}",
                        )
                    validated_lean_decl_links += 1
                elif is_file_line_label:
                    require(
                        rendered == f"{target.name}#L{ln}",
                        f"Lean file-line link [{label}]({raw_href}) in {md_path.name} mismatches {target.name}#L{ln}",
                    )
                    validated_lean_decl_links += 1
                elif is_ident_label:
                    if has_ns:
                        require(
                            actual_full == rendered or actual_full.endswith("." + rendered),
                            f"Lean link [{label}]({raw_href}) in {md_path.name} lands on {actual_full!r}, expected {rendered!r}",
                        )
                        if rendered in known_decls:
                            require(
                                (target, ln) in known_decls[rendered],
                                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} does not match canonical declaration location",
                            )
                    else:
                        require(
                            actual_short == short_candidate,
                            f"Lean link [{label}]({raw_href}) in {md_path.name} lands on {actual_short!r}, expected {short_candidate!r}",
                        )
                        if short_candidate in known_decls:
                            require(
                                (target, ln) in known_decls[short_candidate],
                                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} does not match canonical declaration location",
                            )
                    validated_lean_decl_links += 1
    require(
        validated_lean_decl_links >= min_lean_links,
        f"Too few validated Lean declaration links in {md_path.name}: {validated_lean_decl_links} < {min_lean_links}",
    )
    return checked


def axiom_tag_for(axs: list[str]) -> str:
    if axs == []:
        return "[]"
    require(
        set(axs) == STANDARD_AXIOMS,
        f"Unexpected non-empty axiom subset for Std 3 label (expected exact 3 standard axioms): {axs}",
    )
    return "Std 3"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict-lines", action="store_true", default=True)
    ap.add_argument("--gate", action="store_true", default=False)
    _args = ap.parse_args(argv)

    require(CITATIONS_PATH.exists(), f"Missing citations {CITATIONS_PATH}")
    require(PAPER_PATH.exists(), f"Missing paper {PAPER_PATH}")
    require((HERE / "README.md").exists(), "Missing README.md")
    require(AUDIT_LOG_PATH.exists(), "Missing companion/REFEREE-AUDIT-LOG.md")
    require(OVERVIEW_ZH.exists(), f"Missing bilingual overview {OVERVIEW_ZH}")
    require(OVERVIEW_EN.exists(), f"Missing bilingual overview {OVERVIEW_EN}")

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(citations.get("toolchain") == EXPECTED_TOOLCHAIN,
            f"citations.json toolchain mismatch: {citations.get('toolchain')!r} != {EXPECTED_TOOLCHAIN!r}")
    require(citations.get("row") == EXPECTED_ROW,
            f"citations.json row mismatch: {citations.get('row')!r} != {EXPECTED_ROW!r}")
    require(set(citations.get("receipts", {}).keys()) == set(PACKAGE_SPECS.keys()),
            "citations.json must bind exactly EA1, EA2, EA3 receipts")

    receipts_data: dict[str, dict] = {}
    sources: dict[tuple[str, str], str] = {}
    receipt_shas: dict[str, str] = {}

    for pkg, spec in PACKAGE_SPECS.items():
        rrel = str(spec["receipt"])
        rpath = REPO_ROOT / rrel
        require(rpath.exists(), f"Missing receipt for {pkg}: {rpath}")
        live_rsha = sha256_file(rpath)
        receipt_shas[pkg] = live_rsha

        cit_rec = citations["receipts"][pkg]
        require(cit_rec.get("receipt_file") == rrel, f"citations.json receipt_file mismatch for {pkg}")
        require(cit_rec.get("receipt_sha256") == live_rsha, f"citations.json receipt_sha256 drift for {pkg}")

        rec = json.loads(rpath.read_text(encoding="utf-8"))
        require(rec.get("status") == "passed", f"{pkg} receipt status != passed")
        require(rec.get("toolchain") == EXPECTED_TOOLCHAIN,
                f"{pkg} receipt toolchain mismatch: {rec.get('toolchain')!r}")
        require(rec.get("python_optimize") is True, f"{pkg} receipt not generated under -O")
        require(rec.get("frozen_paths_checked_untouched") is True, f"{pkg} receipt missing frozen_paths_checked_untouched")
        require(rec.get("tampers_checked") is True, f"{pkg} receipt missing tampers_checked")

        core_key = str(spec["core"])
        phase_key = str(spec["phase"])
        subdir = str(spec["subdir"])
        require(set(rec["modules"]) == {core_key, phase_key}, f"{pkg} receipt module set mismatch")

        core_mod = rec["modules"][core_key]
        phase_mod = rec["modules"][phase_key]
        require(
            core_mod.get("authored_theorem_count") == len(core_mod.get("authored_theorems", {}))
            and core_mod["authored_theorem_count"] == spec["expected_core_theorems"],
            f"{pkg} Core theorem count mismatch",
        )
        require(
            phase_mod.get("authored_theorem_count") == len(phase_mod.get("authored_theorems", {}))
            and phase_mod["authored_theorem_count"] == spec["expected_phase_theorems"],
            f"{pkg} PhaseTransitions theorem count mismatch",
        )
        require(
            rec.get("total_authored_theorems") == core_mod["authored_theorem_count"] + phase_mod["authored_theorem_count"]
            and rec.get("total_authored_theorems") == spec["expected_total_theorems"],
            f"{pkg} total theorem count mismatch",
        )
        require(cit_rec.get("total_authored_theorems") == spec["expected_total_theorems"],
                f"citations.json theorem count mismatch for {pkg}")

        require(core_mod["authored_union_axioms"] == [],
                f"{pkg} Core authored axioms non-empty: {core_mod['authored_union_axioms']}")
        require(
            set(phase_mod["authored_union_axioms"]).issubset(STANDARD_AXIOMS),
            f"{pkg} PhaseTransitions non-standard axioms: {phase_mod['authored_union_axioms']}",
        )

        for mod_key in (core_key, phase_key):
            mod_info = rec["modules"][mod_key]
            require(mod_info["file"] == f"{subdir}/{mod_key}.lean", f"Unexpected source path for {pkg}/{mod_key}")
            fpath = LEAN_ROOT / mod_info["file"]
            require(fpath.exists(), f"Missing Lean file {fpath}")
            live_sha = sha256_file(fpath)
            require(live_sha == mod_info["sha256"], f"SHA-256 drift in {pkg}/{mod_key}")
            raw = fpath.read_text(encoding="utf-8")
            cleaned = strip_lean_comments(raw, strip_strings=True)
            for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bunsafe\b", r"\bnative_decide\b"):
                require(re.search(bad, cleaned) is None, f"Forbidden token {bad} in {fpath.name}")
            sources[(pkg, mod_key)] = raw

        receipts_data[pkg] = rec

    entries = citations["anchors"]
    require(len(entries) == len(EXPECTED_IDS), f"Expected {len(EXPECTED_IDS)} anchors, got {len(entries)}")

    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    by_id: dict[str, dict] = {}
    for entry in entries:
        cid = entry["id"]
        pkg = entry["package"]
        mod_key = entry["module"]
        full_name = entry["full_name"]
        require(cid in EXPECTED_ANCHOR_BINDING, f"Unexpected citation id {cid}")
        require(
            (pkg, mod_key, full_name) == EXPECTED_ANCHOR_BINDING[cid],
            f"ID binding drift for {cid}: got {(pkg, mod_key, full_name)}, expected {EXPECTED_ANCHOR_BINDING[cid]}",
        )
        require(type(entry["line"]) is int, f"Non-integer line for {cid}")
        line_no = entry["line"]
        require(entry.get("kind") == "theorem", f"Declaration kind mismatch for {cid}")
        require((pkg, mod_key) in sources, f"Unknown package/module for {cid}: {pkg}/{mod_key}")
        require(cid not in seen_ids, f"Duplicate citation id {cid}")
        require(full_name not in seen_names, f"Duplicate theorem name {full_name}")
        seen_ids.add(cid)
        seen_names.add(full_name)
        by_id[cid] = entry

        mod_info = receipts_data[pkg]["modules"][mod_key]
        require(entry["file"] == mod_info["file"], f"Citation file mismatch for {cid}")
        require(full_name in mod_info["authored_theorems"], f"{full_name} missing from receipt {pkg}/{mod_key}")
        receipt_axs = mod_info["authored_theorems"][full_name]
        require(entry["axioms"] == receipt_axs, f"Axiom mismatch for {cid} ({full_name})")

        raw = sources[(pkg, mod_key)]
        raw_lines = _split_source_lines(strip_lean_comments(raw, strip_strings=True))
        short = full_name.split(".")[-1]
        require(1 <= line_no <= len(raw_lines), f"Line out of bounds for {cid}")
        require(
            re.match(rf"^theorem\s+{re.escape(short)}(?=$|\s|[:({{])", raw_lines[line_no - 1]) is not None,
            f"Line {line_no} does not declare theorem {short}: {raw_lines[line_no - 1]!r}",
        )
        declarations = re.findall(rf"^theorem\s+{re.escape(short)}(?=$|\s|[:({{])", strip_lean_comments(raw, strip_strings=True), re.M)
        require(len(declarations) == 1, f"Expected one declaration of {full_name}")
        live_sig = extract_complete_header_signature(raw, line_no)
        require(
            live_sig == entry["header_signature"],
            f"Header signature mismatch for {cid}:\n  expected: {entry['header_signature']}\n  live:     {live_sig}",
        )

    require(seen_ids == set(EXPECTED_IDS), f"Citation ID set mismatch: {sorted(seen_ids ^ set(EXPECTED_IDS))}")

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    table_rows = parse_paper_audit_table(paper_text)
    require(
        set(table_rows.keys()) == set(EXPECTED_IDS),
        f"Paper §8 Audit Table ID mismatch: {sorted(set(table_rows.keys()) ^ set(EXPECTED_IDS))}",
    )
    for cid, entry in by_id.items():
        row = table_rows[cid]
        mod_info = receipts_data[entry["package"]]["modules"][entry["module"]]
        require(row["package"] == entry["package"], f"§8 package mismatch for {cid}")
        require(row["full_name"] == entry["full_name"], f"§8 name mismatch for {cid}")
        require(row["line"] == int(entry["line"]), f"§8 line mismatch for {cid}: {row['line']} != {entry['line']}")
        expected_ax_tag = axiom_tag_for(entry["axioms"])
        require(row["ax_label"] == expected_ax_tag, f"§8 axiom label mismatch for {cid}: {row['ax_label']} != {expected_ax_tag}")
        require(
            row["link_text"] == f"{Path(entry['file']).name}#L{entry['line']}",
            f"§8 source label mismatch for {cid}",
        )
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = (HERE / rel_target).resolve()
        expected_target = (LEAN_ROOT / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§8 link target does not exist for {cid}: {resolved_target}")
        require(
            resolved_target == expected_target,
            f"§8 target file mismatch for {cid}: {resolved_target} != {expected_target}",
        )

    # Double-lock §8: verify all 38 pinned links are actually rendered hyperlinks inside §8 itself.
    visible_paper = _mask_fences_and_comments(paper_text)
    sec8_match = re.search(r"^## 8\. [^\n]*Audit Table[^\n]*\n(.*?)(?=^## |\Z)", visible_paper, re.M | re.S)
    require(sec8_match is not None, "Missing visible section 8 Audit Table")
    sec8_rendered = set()
    for lbl, href in _iter_rendered_links(sec8_match.group(1)):
        if "#" in href and not href.lower().startswith(("http://", "https://", "mailto:")):
            rel_p, frag_p = href.split("#", 1)
            sec8_rendered.add((_rendered_label(lbl), (HERE / rel_p).resolve(), frag_p))
    for cid, entry in by_id.items():
        expected_tuple = (
            f"{Path(entry['file']).name}#L{entry['line']}",
            (LEAN_ROOT / entry["file"]).resolve(),
            f"L{entry['line']}",
        )
        require(
            expected_tuple in sec8_rendered,
            f"§8 rendered hyperlink missing for {cid}: expected {expected_tuple[0]}",
        )

    decl_index = build_lean_decl_index(sources, receipts_data, LEAN_ROOT)
    links_checked = {
        "paper_zh": verify_markdown_links(PAPER_PATH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=38),
        "readme": verify_markdown_links(HERE / "README.md", by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index),
        "audit_log": verify_markdown_links(AUDIT_LOG_PATH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index),
        "overview_zh": verify_markdown_links(OVERVIEW_ZH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=20),
        "overview_en": verify_markdown_links(OVERVIEW_EN, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=20),
    }

    print(json.dumps({
        "status": "passed",
        "python_optimize": not __debug__,
        "citations_verified": len(entries),
        "verified_anchors": len(entries),
        "zero_axiom_anchors": sum(1 for e in entries if e["axioms"] == []),
        "mathlib_std3_anchors": sum(1 for e in entries if e["axioms"] != []),
        "trilogy_total_theorems": sum(int(spec["expected_total_theorems"]) for spec in PACKAGE_SPECS.values()),
        "receipt_sha256": receipt_shas,
        "relative_links_verified": links_checked,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
