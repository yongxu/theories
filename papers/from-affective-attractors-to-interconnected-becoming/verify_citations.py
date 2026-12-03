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
4. Single-parse canonical CommonMark+GFM document verification across Paper 11's 5 controlled
   documents (`paper-zh.md`, `README.md`, `companion/REFEREE-AUDIT-LOG.md`, and both bilingual
   overviews `theories/becoming/FROM-AFFECT-TO-LIVING-DANCE{.zh}.md`):
   - restricts controlled manuscripts to an unambiguous canonical inline-Markdown subset outside
     fenced & inline code spans (rejecting raw HTML tags/comments, HTML character entities,
     reference-style link definitions, Markdown images, indented code blocks, unclosed fences,
     and backslash-escaped Markdown markup punctuation so parser-differential citation smuggling
     fails hard);
   - recursively parses YAML front matter, blockquotes, lists, fenced code blocks, headings
     (resetting section context on level <= 2 and matching rendered heading text), and GFM §4.10
     tables (strict `\|` splitting matching `cmark-gfm` / `markdown-it-py`, unconditional `## 8.`
     heading, binding every row's cell-4 hyperlink);
   - label-first canonical binding of citation IDs, `File.lean#L...` labels, and all 255 modifier-
     & namespace-aware Lean declarations across all 6 `.lean` sources regardless of destination syntax.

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
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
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


# --------------------------------------------------------------------------- Lean parsing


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


# ------------------------------------------------------- Single-Parse CommonMark + GFM engine


_MD_ATX_RE = re.compile(r"^ {0,3}(#{1,6})(?:[ \t]+(.*?))?(?:[ \t]+#+)?[ \t]*$")
_MD_SETEXT_RE = re.compile(r"^ {0,3}(=+|-+)[ \t]*$")
_MD_THEMATIC_RE = re.compile(r"^ {0,3}(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$")
_MD_LIST_RE = re.compile(r"^([ \t]*)((?:[-*+]|[0-9]{1,9}[.)]))([ \t]+|$)")
_MD_FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

# CommonMark §4.6 HTML Block Types 1–7
_HTML_TYPE1_OPEN_RE = re.compile(r"^ {0,3}<(pre|script|style|textarea)(?:[ \t>]|$)", re.I)
_HTML_TYPE2_OPEN_RE = re.compile(r"^ {0,3}<!--")
_HTML_TYPE3_OPEN_RE = re.compile(r"^ {0,3}<\?")
_HTML_TYPE4_OPEN_RE = re.compile(r"^ {0,3}<![A-Z]")
_HTML_TYPE5_OPEN_RE = re.compile(r"^ {0,3}<!\[CDATA\[")
_HTML_TYPE6_TAGS = (
    "address|article|aside|base|basefont|blockquote|body|caption|center|col|colgroup|"
    "dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|frame|frameset|"
    "h1|h2|h3|h4|h5|h6|head|header|hr|html|iframe|legend|li|link|main|menu|menuitem|nav|"
    "noframes|ol|optgroup|option|p|param|search|section|summary|table|tbody|td|tfoot|th|"
    "thead|title|tr|track|ul"
)
_HTML_TYPE6_OPEN_RE = re.compile(rf"^ {{0,3}}</?(?:{_HTML_TYPE6_TAGS})(?:[ \t>]|/>|$)", re.I)
_HTML_ATTR_SPEC = r"""(?:\s+[A-Za-z_:][A-Za-z0-9_.:-]*(?:\s*=\s*(?:[^\s"'=<>`]+|'[^']*'|"[^"]*"))?)"""
_HTML_OPEN_TAG_RE = rf"<[A-Za-z][A-Za-z0-9-]*{_HTML_ATTR_SPEC}*\s*/?>"
_HTML_CLOSE_TAG_RE = r"</[A-Za-z][A-Za-z0-9-]*\s*>"
_HTML_TYPE7_OPEN_RE = re.compile(rf"^ {{0,3}}(?:{_HTML_OPEN_TAG_RE}|{_HTML_CLOSE_TAG_RE})[ \t]*$")

_INLINE_HTML_TAG_RE = re.compile(
    rf"<!--.*?-->|{_HTML_CLOSE_TAG_RE}|{_HTML_OPEN_TAG_RE}",
    re.S,
)
_HTML_ENTITY_RE = re.compile(r"&(?:[A-Za-z][A-Za-z0-9]{1,31}|#[0-9]{1,7}|#[xX][0-9A-Fa-f]{1,6});")
_ASCII_PUNCT = "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~"
_GFM_DELIM_CELL_RE = re.compile(r"^:?-{1,}:?$")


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


def _strip_columns(line: str, cols: int) -> str:
    """Strip up to `cols` leading visual columns (expanding tabs to multiples of 4)."""
    col = 0
    i = 0
    n = len(line)
    while i < n and col < cols:
        ch = line[i]
        if ch == " ":
            col += 1
            i += 1
        elif ch == "\t":
            tab_w = 4 - (col % 4)
            if col + tab_w > cols:
                rem = (col + tab_w) - cols
                return (" " * rem) + line[i + 1 :]
            col += tab_w
            i += 1
        else:
            break
    return line[i:]


def _strip_bq_prefix(line: str) -> str:
    """Strip one CommonMark blockquote marker `^ {0,3}>[ \\t]?` preserving remaining tab alignment."""
    col = 0
    i = 0
    n = len(line)
    while i < n and col < 3 and line[i] == " ":
        col += 1
        i += 1
    if i >= n or line[i] != ">":
        return line
    col += 1
    i += 1
    if i < n:
        if line[i] == " ":
            i += 1
        elif line[i] == "\t":
            tab_w = 4 - (col % 4)
            return (" " * (tab_w - 1)) + line[i + 1 :]
    return line[i:]


def _unescape_md_dest(raw: str) -> str:
    out: list[str] = []
    i, n = 0, len(raw)
    while i < n:
        if raw[i] == "\\" and i + 1 < n and raw[i + 1] in _ASCII_PUNCT:
            out.append(raw[i + 1])
            i += 2
            continue
        if raw[i] == "&":
            em = _HTML_ENTITY_RE.match(raw, i)
            if em is not None:
                out.append(html_unescape(em.group(0)))
                i = em.end()
                continue
        out.append(raw[i])
        i += 1
    return "".join(out)


def _norm_ref_label(label: str) -> str:
    return re.sub(r"\s+", " ", label.strip()).casefold()


def _is_escaped(text: str, idx: int) -> bool:
    """Return True iff `text[idx]` is preceded by an odd number of backslashes."""
    bs = 0
    k = idx - 1
    while k >= 0 and text[k] == "\\":
        bs += 1
        k -= 1
    return (bs % 2) == 1


def _is_ascii_blank(line: str) -> bool:
    """CommonMark blank line: contains ONLY ASCII spaces and tabs (never U+00A0 NBSP)."""
    return line.strip(" \t") == ""


def _split_gfm_row(line: str) -> list[str] | None:
    """Split a GFM §4.10 table row strictly on `|` BEFORE inline code spans, matching `cmark-gfm`
    and `markdown-it-py` (ASCII space/tab trimming ONLY; any immediately preceding `\\` escapes `|`)."""
    s = line.strip(" \t")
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
        if ch == "|":
            cells.append("".join(buf).strip(" \t"))
            buf = []
            i += 1
            continue
        buf.append(ch)
        i += 1
    cells.append("".join(buf).strip(" \t"))
    if s.startswith("|") and cells and cells[0] == "":
        cells = cells[1:]
    if s.endswith("|") and not s.endswith(r"\|") and cells and cells[-1] == "":
        cells = cells[:-1]
    return cells if cells else None


def _split_gfm_raw_cells(line: str) -> list[str] | None:
    """Split a GFM §4.10 table row on unescaped `|` while preserving `\\|` verbatim inside each
    cell (ASCII space/tab trimming ONLY) so strict canonical validation checks every cell
    independently without letting code spans cross cell boundaries."""
    s = line.strip(" \t")
    if "|" not in s:
        return None
    cells: list[str] = []
    buf: list[str] = []
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n and s[i + 1] == "|":
            buf.append(r"\|")
            i += 2
            continue
        if ch == "|":
            cells.append("".join(buf).strip(" \t"))
            buf = []
            i += 1
            continue
        buf.append(ch)
        i += 1
    cells.append("".join(buf).strip(" \t"))
    if s.startswith("|") and cells and cells[0] == "":
        cells = cells[1:]
    if s.endswith("|") and not s.endswith(r"\|") and cells and cells[-1] == "":
        cells = cells[:-1]
    return cells if cells else None


def _is_gfm_delimiter_row(line: str, expected_cols: int) -> bool:
    if _leading_columns(line) > 3:
        return False
    cells = _split_gfm_row(line)
    return (
        cells is not None
        and len(cells) == expected_cols
        and all(_GFM_DELIM_CELL_RE.fullmatch(c) is not None for c in cells)
    )


def _match_open_fence(line: str) -> tuple[str, int] | None:
    if _leading_columns(line) > 3:
        return None
    m = _MD_FENCE_RE.match(line)
    if m is None:
        return None
    seq, info = m.group(1), m.group(2)
    if seq[0] == "`" and "`" in info:
        return None
    return seq[0], len(seq)


def _is_close_fence(line: str, fence_char: str, min_len: int) -> bool:
    if _leading_columns(line) > 3:
        return False
    s = line.lstrip(" ")
    if not s or s[0] != fence_char:
        return False
    j = 0
    while j < len(s) and s[j] == fence_char:
        j += 1
    return j >= min_len and _is_ascii_blank(s[j:])


def _try_parse_ref_def(lines: list[str], start: int) -> tuple[str, str, int] | None:
    """Parse a CommonMark §4.7 link reference definition starting at `lines[start]`.
    Returns `(normalized_key, destination, next_line_idx)` or None."""
    if _leading_columns(lines[start]) > 3:
        return None
    first = lines[start].lstrip(" ")
    if not first.startswith("["):
        return None

    # Accumulate label across lines until unescaped `]:` (no blank lines, no unescaped `[`/`]`).
    lbl_parts: list[str] = []
    idx = start
    pos = len(lines[start]) - len(first) + 1
    found_colon = False
    while idx < len(lines):
        cur = lines[idx]
        if idx > start and _is_ascii_blank(cur):
            return None
        i = pos
        while i < len(cur):
            ch = cur[i]
            if ch == "\\" and i + 1 < len(cur):
                lbl_parts.append(cur[i : i + 2])
                i += 2
                continue
            if ch == "[":
                return None
            if ch == "]":
                if i + 1 < len(cur) and cur[i + 1] == ":":
                    pos = i + 2
                    found_colon = True
                    break
                return None
            lbl_parts.append(ch)
            i += 1
        if found_colon:
            break
        lbl_parts.append(" ")
        idx += 1
        pos = 0
    if not found_colon:
        return None
    raw_label = "".join(lbl_parts)
    if _is_ascii_blank(raw_label):
        return None

    # Optional spaces/tabs, optional single newline before destination.
    rest = lines[idx][pos:].lstrip(" \t")
    dest_line_idx = idx
    if not rest:
        if idx + 1 >= len(lines) or _is_ascii_blank(lines[idx + 1]):
            return None
        dest_line_idx = idx + 1
        rest = lines[dest_line_idx].lstrip(" \t")

    # Parse `<dest>` (may be empty `<>`) or bare destination.
    if rest.startswith("<"):
        k = 1
        while k < len(rest) and rest[k] not in ">\n":
            if rest[k] == "\\" and k + 1 < len(rest):
                k += 2
                continue
            k += 1
        if k >= len(rest) or rest[k] != ">":
            return None
        raw_dest = rest[1:k]
        after_dest = rest[k + 1 :]
    else:
        k = 0
        pdepth = 0
        while k < len(rest) and rest[k] not in " \t":
            if rest[k] == "\\" and k + 1 < len(rest):
                k += 2
                continue
            if rest[k] == "(":
                pdepth += 1
            elif rest[k] == ")":
                if pdepth == 0:
                    return None
                pdepth -= 1
            k += 1
        if k == 0 or pdepth != 0:
            return None
        raw_dest = rest[:k]
        after_dest = rest[k:]

    def scan_title(t_start_idx: int, t_first_str: str) -> int | None:
        """Scan a single- or multi-line CommonMark §4.7 reference title. Returns closing line idx
        (inclusive) if valid with only trailing whitespace on the closing line, else None."""
        t = t_first_str.lstrip(" \t")
        if not t or t[0] not in ('"', "'", "("):
            return None
        open_c = t[0]
        close_c = ")" if open_c == "(" else open_c
        cur_idx = t_start_idx
        cur_s = t[1:]
        while cur_idx < len(lines):
            if cur_idx > t_start_idx and _is_ascii_blank(lines[cur_idx]):
                return None
            pos_t = 0
            while pos_t < len(cur_s):
                ch_t = cur_s[pos_t]
                if ch_t == "\\" and pos_t + 1 < len(cur_s):
                    pos_t += 2
                    continue
                if open_c == "(" and ch_t == "(":
                    return None
                if ch_t == close_c:
                    if not _is_ascii_blank(cur_s[pos_t + 1 :]):
                        return None
                    return cur_idx
                pos_t += 1
            cur_idx += 1
            if cur_idx < len(lines):
                cur_s = lines[cur_idx]
        return None

    # Validate optional single- or multi-line title on same line (or next line).
    next_idx = dest_line_idx + 1
    if not _is_ascii_blank(after_dest):
        if after_dest[0] not in " \t":
            return None
        end_t = scan_title(dest_line_idx, after_dest)
        if end_t is None:
            return None
        next_idx = end_t + 1
    elif next_idx < len(lines) and not _is_ascii_blank(lines[next_idx]):
        end_t = scan_title(next_idx, lines[next_idx])
        if end_t is not None:
            next_idx = end_t + 1

    return _norm_ref_label(raw_label), _unescape_md_dest(raw_dest), next_idx


def _list_marker_kind(marker: str) -> str:
    return marker if marker in ("-", "*", "+") else marker[-1]


def _extract_list_marker(line: str) -> tuple[str, int, str] | None:
    """If `line` opens a CommonMark list item at indent <= 3, return
    `(marker_kind, content_col, first_body)` per §5.2; else None."""
    if _leading_columns(line) > 3:
        return None
    lm = _MD_LIST_RE.match(line)
    if lm is None:
        return None
    marker_end = _leading_columns(lm.group(1)) + len(lm.group(2))
    after = lm.group(3)
    rest_after = line[lm.end() :]
    if after and not _is_ascii_blank(rest_after):
        col = marker_end
        expanded_after: list[str] = []
        for ch in after:
            if ch == " ":
                expanded_after.append(" ")
                col += 1
            elif ch == "\t":
                tw = 4 - (col % 4)
                expanded_after.append(" " * tw)
                col += tw
        pad = col - marker_end
        content_col = marker_end + (1 if pad >= 5 else pad)
        first_body = "".join(expanded_after)[content_col - marker_end :] + rest_after
    else:
        content_col = marker_end + 1
        first_body = ""
    return _list_marker_kind(lm.group(2)), content_col, first_body


def _starts_single_line_interrupt(line: str) -> bool:
    if _is_ascii_blank(line):
        return True
    ind = _leading_columns(line)
    if ind <= 3:
        if line.lstrip(" ").startswith(">"):
            return True
        if _match_open_fence(line) is not None:
            return True
        if _MD_ATX_RE.match(line) or _MD_THEMATIC_RE.match(line):
            return True
        if (
            _HTML_TYPE1_OPEN_RE.match(line)
            or _HTML_TYPE2_OPEN_RE.match(line)
            or _HTML_TYPE3_OPEN_RE.match(line)
            or _HTML_TYPE4_OPEN_RE.match(line)
            or _HTML_TYPE5_OPEN_RE.match(line)
            or _HTML_TYPE6_OPEN_RE.match(line)
        ):
            return True
        lm = _MD_LIST_RE.match(line)
        if lm is not None and (lm.group(2) in ("-", "*", "+") or lm.group(2) in ("1.", "1)")):
            if not _is_ascii_blank(line[lm.end() :]):
                return True
    return False


def _starts_paragraph_interrupt(
    lines: list[str],
    idx: int,
    lazy_flags: list[bool] | None = None,
) -> bool:
    line = lines[idx]
    if _starts_single_line_interrupt(line):
        return True
    if _leading_columns(line) <= 3 and idx + 1 < len(lines):
        if lazy_flags is None or (not lazy_flags[idx] and not lazy_flags[idx + 1]):
            hdr = _split_gfm_row(line)
            if hdr is not None and len(hdr) >= 2 and _is_gfm_delimiter_row(lines[idx + 1], len(hdr)):
                return True
    return False


class _ContainerTipState:
    """O(1)-per-line incremental open-block tracker for a blockquote or list item container.
    Eliminates quadratic/exponential prefix reparsing while accurately distinguishing lazy
    continuation lines (which never form GFM tables, Setext headings, or fences) from genuine
    structural container lines."""

    def __init__(self) -> None:
        self.containers: list[list] = []
        self.leaf: tuple | None = None

    def is_open_para(self) -> bool:
        return self.leaf is not None and self.leaf[0] == "para"

    def feed(self, s: str, *, is_lazy: bool = False) -> None:
        if is_lazy:
            if self.leaf is not None and self.leaf[0] == "para":
                self.leaf = ("para", self.leaf[1] + 1, self.leaf[2])
            return

        # 1. Match existing nested containers from outer to inner.
        matched = 0
        rem = s
        for frame in self.containers:
            kind = frame[0]
            if kind == "bq":
                if _leading_columns(rem) <= 3 and rem.lstrip(" ").startswith(">"):
                    rem = _strip_bq_prefix(rem)
                    matched += 1
                    continue
                break
            else:  # ("list", list_kind, content_col, empty_first)
                if _is_ascii_blank(rem):
                    if frame[3]:
                        break
                    matched += 1
                    continue
                if _leading_columns(rem) >= frame[2]:
                    rem = _strip_columns(rem, frame[2])
                    frame[3] = False
                    matched += 1
                    continue
                break

        if matched < len(self.containers):
            unmatched_first = self.containers[matched]
            is_sibling = False
            if unmatched_first[0] == "list" and _leading_columns(rem) <= 3:
                lm = _MD_LIST_RE.match(rem)
                if lm is not None and _list_marker_kind(lm.group(2)) == unmatched_first[1]:
                    is_sibling = True
            if (
                self.is_open_para()
                and not _is_ascii_blank(rem)
                and not is_sibling
                and not _starts_single_line_interrupt(rem)
            ):
                self.leaf = ("para", self.leaf[1] + 1, self.leaf[2])
                return
            self.containers = self.containers[:matched]
            self.leaf = None

        # 2. Advance currently open leaf block at the matched container depth.
        if self.leaf is not None:
            lkind = self.leaf[0]
            if lkind == "fence":
                if _is_close_fence(rem, self.leaf[1], self.leaf[2]):
                    self.leaf = None
                return
            if lkind == "html_end":
                if self.leaf[1].search(rem):
                    self.leaf = None
                return
            if lkind == "html_substr":
                if self.leaf[1] in rem:
                    self.leaf = None
                return
            if lkind == "html_blank":
                if _is_ascii_blank(rem):
                    self.leaf = None
                return
            if lkind == "indented":
                if _is_ascii_blank(rem) or _leading_columns(rem) >= 4:
                    return
                self.leaf = None
            elif lkind == "table":
                if (
                    _is_ascii_blank(rem)
                    or _leading_columns(rem) > 3
                    or _starts_single_line_interrupt(rem)
                    or _MD_LIST_RE.match(rem) is not None
                    or _split_gfm_row(rem) is None
                ):
                    self.leaf = None
                else:
                    return
            elif lkind == "para":
                if _is_ascii_blank(rem):
                    self.leaf = None
                    return
                if _MD_SETEXT_RE.match(rem):
                    self.leaf = None
                    return
                if self.leaf[1] == 1:
                    hdr = _split_gfm_row(self.leaf[2])
                    if hdr is not None and len(hdr) >= 2 and _is_gfm_delimiter_row(rem, len(hdr)):
                        self.leaf = ("table", len(hdr))
                        return
                if _starts_single_line_interrupt(rem):
                    self.leaf = None
                else:
                    self.leaf = ("para", self.leaf[1] + 1, self.leaf[2])
                    return

        # 3. Open any nested containers (`>` or list markers) then the new leaf block.
        if _is_ascii_blank(rem):
            return
        while True:
            if _leading_columns(rem) <= 3 and rem.lstrip(" ").startswith(">"):
                self.containers.append(["bq"])
                rem = _strip_bq_prefix(rem)
                continue
            lm_info = _extract_list_marker(rem)
            if lm_info is not None:
                lkind, ccol, fbody = lm_info
                self.containers.append(["list", lkind, ccol, _is_ascii_blank(fbody)])
                rem = fbody
                continue
            break

        if _is_ascii_blank(rem):
            self.leaf = None
            return
        if _leading_columns(rem) >= 4:
            self.leaf = ("indented",)
            return
        fence = _match_open_fence(rem)
        if fence is not None:
            self.leaf = ("fence", fence[0], fence[1])
            return
        m_t1 = _HTML_TYPE1_OPEN_RE.match(rem)
        if m_t1 is not None:
            end_re = re.compile(rf"</{m_t1.group(1).lower()}>", re.I)
            self.leaf = None if end_re.search(rem) else ("html_end", end_re)
            return
        if _HTML_TYPE2_OPEN_RE.match(rem):
            self.leaf = None if "-->" in rem else ("html_substr", "-->")
            return
        if _HTML_TYPE3_OPEN_RE.match(rem):
            self.leaf = None if "?>" in rem else ("html_substr", "?>")
            return
        if _HTML_TYPE4_OPEN_RE.match(rem):
            self.leaf = None if ">" in rem else ("html_substr", ">")
            return
        if _HTML_TYPE5_OPEN_RE.match(rem):
            self.leaf = None if "]]>" in rem else ("html_substr", "]]>")
            return
        if _HTML_TYPE6_OPEN_RE.match(rem) or _HTML_TYPE7_OPEN_RE.match(rem):
            self.leaf = ("html_blank",)
            return
        if _MD_ATX_RE.match(rem) or _MD_THEMATIC_RE.match(rem):
            self.leaf = None
            return
        if _try_parse_ref_def([rem], 0) is not None:
            self.leaf = None
            return
        self.leaf = ("para", 1, rem)


def _parse_blocks(
    lines: list[str],
    ref_defs: dict[str, str],
    *,
    lazy_flags: list[bool] | None = None,
    lazy_seen: list[str] | None = None,
    top_level: bool = False,
    allow_front_matter: bool = False,
) -> list[dict]:
    """Recursive CommonMark + GFM block parser producing rendered AST blocks and collecting
    document-wide link reference definitions (including inside blockquotes and lists) in linear
    time with explicit `lazy_flags` tracking."""
    blocks: list[dict] = []
    i, n = 0, len(lines)
    if lazy_flags is None:
        lazy_flags = [False] * n

    # Skip YAML front matter ONLY when explicitly allowed (`not strict_canonical`) and delimited
    # strictly at column 0 (`lines[0] == "---"`, closing `lines[k] in ("---", "...")` with zero indent).
    if top_level and allow_front_matter and n > 0 and lines[0] == "---":
        for k in range(1, n):
            if lines[k] in ("---", "..."):
                i = k + 1
                break

    while i < n:
        line = lines[i]
        if _is_ascii_blank(line):
            i += 1
            continue

        ind = _leading_columns(line)

        # 1. Indented code block (4+ leading columns at block start)
        if ind >= 4:
            k = i + 1
            while k < n and (_is_ascii_blank(lines[k]) or _leading_columns(lines[k]) >= 4):
                k += 1
            blocks.append({"kind": "code_block", "subkind": "indented"})
            i = k
            continue

        # 2. Blockquote container (`^ {0,3}>`) — O(1)-per-line incremental open-paragraph tracking!
        if line.lstrip(" ").startswith(">"):
            bq_lines: list[str] = []
            bq_lazy: list[bool] = []
            tip = _ContainerTipState()
            k = i
            while k < n:
                cur = lines[k]
                cur_outer_lazy = lazy_flags[k]
                if not cur_outer_lazy and _leading_columns(cur) <= 3 and cur.lstrip(" ").startswith(">"):
                    stripped = _strip_bq_prefix(cur)
                    bq_lines.append(stripped)
                    bq_lazy.append(False)
                    tip.feed(stripped, is_lazy=False)
                    k += 1
                    continue
                if (
                    not _is_ascii_blank(cur)
                    and (cur_outer_lazy or not _starts_paragraph_interrupt(lines, k, lazy_flags))
                    and tip.is_open_para()
                ):
                    bq_lines.append(cur)
                    bq_lazy.append(True)
                    tip.feed(cur, is_lazy=True)
                    if lazy_seen is not None:
                        lazy_seen.append(cur)
                    k += 1
                    continue
                break
            blocks.extend(
                _parse_blocks(
                    bq_lines,
                    ref_defs,
                    lazy_flags=bq_lazy,
                    lazy_seen=lazy_seen,
                    top_level=False,
                )
            )
            i = k
            continue

        # 3. Fenced code block
        fence = _match_open_fence(line)
        if fence is not None:
            fchar, flen = fence
            k = i + 1
            while k < n and not _is_close_fence(lines[k], fchar, flen):
                k += 1
            blocks.append({"kind": "code_block", "subkind": "fenced" if k < n else "unclosed_fence"})
            i = (k + 1) if k < n else n
            continue

        # 4. CommonMark §4.6 HTML Blocks Types 1–7
        m_t1 = _HTML_TYPE1_OPEN_RE.match(line)
        if m_t1 is not None:
            tag = m_t1.group(1).lower()
            end_re = re.compile(rf"</{tag}>", re.I)
            chunk = [line]
            k = i
            while not end_re.search(lines[k]) and k + 1 < n:
                k += 1
                chunk.append(lines[k])
            raw_joined = "\n".join(chunk)
            if tag == "pre":
                blocks.append({"kind": "html_raw", "text": raw_joined})
            else:
                blocks.append({"kind": "html_opaque", "text": raw_joined})
                m_end = end_re.search(lines[k])
                if m_end is not None and not _is_ascii_blank(lines[k][m_end.end() :]):
                    blocks.append({"kind": "html_raw", "text": lines[k][m_end.end() :]})
            i = k + 1
            continue

        if _HTML_TYPE2_OPEN_RE.match(line):
            chunk = [line]
            k = i
            while "-->" not in lines[k] and k + 1 < n:
                k += 1
                chunk.append(lines[k])
            # Emit as `html_raw` so `_extract_html_only` blanks the comment itself while still
            # inspecting any live HTML (`<a href=...>`) appearing after `-->` on the closing line.
            blocks.append({"kind": "html_raw", "text": "\n".join(chunk)})
            i = k + 1
            continue

        if _HTML_TYPE3_OPEN_RE.match(line):
            k = i
            while "?>" not in lines[k] and k + 1 < n:
                k += 1
            blocks.append({"kind": "html_opaque"})
            i = k + 1
            continue

        if _HTML_TYPE4_OPEN_RE.match(line):
            k = i
            while ">" not in lines[k] and k + 1 < n:
                k += 1
            blocks.append({"kind": "html_opaque"})
            i = k + 1
            continue

        if _HTML_TYPE5_OPEN_RE.match(line):
            k = i
            while "]]>" not in lines[k] and k + 1 < n:
                k += 1
            blocks.append({"kind": "html_opaque"})
            i = k + 1
            continue

        if _HTML_TYPE6_OPEN_RE.match(line) or _HTML_TYPE7_OPEN_RE.match(line):
            chunk = [line]
            k = i + 1
            while k < n and not _is_ascii_blank(lines[k]):
                chunk.append(lines[k])
                k += 1
            blocks.append({"kind": "html_raw", "text": "\n".join(chunk)})
            i = k
            continue

        # 5. ATX heading
        m_atx = _MD_ATX_RE.match(line)
        if m_atx is not None:
            blocks.append({"kind": "heading", "level": len(m_atx.group(1)), "text": (m_atx.group(2) or "").strip(" \t")})
            i += 1
            continue

        # 6. Thematic break
        if _MD_THEMATIC_RE.match(line):
            blocks.append({"kind": "hr"})
            i += 1
            continue

        # 7. List item container (`- `, `* `, `+ `, `1. `, `1) `) — O(1)-per-line incremental open-paragraph tracking!
        lm_info = _extract_list_marker(line)
        if lm_info is not None:
            open_list_kind, content_col, first_body = lm_info
            item_lines = [first_body]
            item_lazy = [False]
            tip = _ContainerTipState()
            tip.feed(first_body, is_lazy=False)
            k = i + 1
            while k < n:
                cur = lines[k]
                cur_outer_lazy = lazy_flags[k]
                if not cur_outer_lazy and _is_ascii_blank(cur):
                    # CommonMark §5.2 Rule 3: an item starting with a blank line ends at a second blank line.
                    if len(item_lines) == 1 and _is_ascii_blank(item_lines[0]):
                        break
                    # Include blank line only if another indented line of this item follows.
                    m_next = k + 1
                    while m_next < n and not lazy_flags[m_next] and _is_ascii_blank(lines[m_next]):
                        m_next += 1
                    if m_next < n and not lazy_flags[m_next] and _leading_columns(lines[m_next]) >= content_col:
                        item_lines.append("")
                        item_lazy.append(False)
                        tip.feed("", is_lazy=False)
                        k += 1
                        continue
                    break
                if not cur_outer_lazy and _leading_columns(cur) >= content_col:
                    stripped = _strip_columns(cur, content_col)
                    item_lines.append(stripped)
                    item_lazy.append(False)
                    tip.feed(stripped, is_lazy=False)
                    k += 1
                    continue
                cur_lm = None if cur_outer_lazy else _MD_LIST_RE.match(cur)
                is_sibling = (
                    cur_lm is not None
                    and _leading_columns(cur) <= 3
                    and _list_marker_kind(cur_lm.group(2)) == open_list_kind
                )
                if (
                    not _is_ascii_blank(cur)
                    and (cur_outer_lazy or (not is_sibling and not _starts_paragraph_interrupt(lines, k, lazy_flags)))
                    and tip.is_open_para()
                ):
                    stripped_lazy = cur.lstrip(" ")
                    item_lines.append(stripped_lazy)
                    item_lazy.append(True)
                    tip.feed(stripped_lazy, is_lazy=True)
                    if lazy_seen is not None:
                        lazy_seen.append(cur)
                    k += 1
                    continue
                break
            blocks.extend(
                _parse_blocks(
                    item_lines,
                    ref_defs,
                    lazy_flags=item_lazy,
                    lazy_seen=lazy_seen,
                    top_level=False,
                )
            )
            i = k
            continue

        # 8. Link reference definition (`[label]: dest [title]`)
        ref_parsed = _try_parse_ref_def(lines, i) if not lazy_flags[i] else None
        if ref_parsed is not None and not any(lazy_flags[j] for j in range(i, ref_parsed[2])):
            rkey, rdest, next_i = ref_parsed
            if rkey not in ref_defs:
                ref_defs[rkey] = rdest
            i = next_i
            continue

        # 9. GFM §4.10 Table (`header` + matching delimiter row — never formed by lazy continuation lines!)
        if i + 1 < n and not lazy_flags[i] and not lazy_flags[i + 1]:
            hdr = _split_gfm_row(line)
            if hdr is not None and len(hdr) >= 2 and _is_gfm_delimiter_row(lines[i + 1], len(hdr)):
                ncols = len(hdr)
                body_rows: list[list[str]] = []
                raw_table_lines = [line, lines[i + 1]]
                k = i + 2
                while k < n:
                    rline = lines[k]
                    if lazy_flags[k] or _is_ascii_blank(rline) or _leading_columns(rline) > 3:
                        break
                    if (
                        rline.lstrip(" ").startswith(">")
                        or _match_open_fence(rline) is not None
                        or _MD_ATX_RE.match(rline)
                        or _MD_THEMATIC_RE.match(rline)
                        or _MD_LIST_RE.match(rline) is not None
                        or _HTML_TYPE1_OPEN_RE.match(rline)
                        or _HTML_TYPE2_OPEN_RE.match(rline)
                        or _HTML_TYPE3_OPEN_RE.match(rline)
                        or _HTML_TYPE4_OPEN_RE.match(rline)
                        or _HTML_TYPE5_OPEN_RE.match(rline)
                        or _HTML_TYPE6_OPEN_RE.match(rline)
                    ):
                        break
                    cells = _split_gfm_row(rline)
                    if cells is None:
                        break
                    if len(cells) < ncols:
                        cells = cells + [""] * (ncols - len(cells))
                    elif len(cells) > ncols:
                        cells = cells[:ncols]
                    raw_table_lines.append(rline)
                    body_rows.append(cells)
                    k += 1
                blocks.append({"kind": "gfm_table", "header": hdr, "rows": body_rows, "raw_lines": raw_table_lines})
                i = k
                continue

        # 10. Paragraph or Setext heading (lazy continuation lines stay literal text — never Setext underlines!)
        para_lines = [line]
        k = i + 1
        setext_level: int | None = None
        while k < n:
            cur = lines[k]
            if _is_ascii_blank(cur):
                break
            if not lazy_flags[k]:
                sm = _MD_SETEXT_RE.match(cur)
                if sm is not None:
                    setext_level = 1 if sm.group(1)[0] == "=" else 2
                    k += 1
                    break
                if _starts_paragraph_interrupt(lines, k, lazy_flags):
                    break
            para_lines.append(cur)
            k += 1
        if setext_level is not None:
            blocks.append({"kind": "heading", "level": setext_level, "text": " ".join(x.strip(" \t") for x in para_lines)})
        else:
            blocks.append({"kind": "paragraph", "text": "\n".join(para_lines)})
        i = k

    return blocks


_AUTOLINK_RE = re.compile(r"<(?:[A-Za-z][A-Za-z0-9+.-]{1,31}:[^\s<>]*|[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*)>")


def _inline_non_rendered_mask(text: str, *, mask_html_tags: bool = False) -> str:
    """Mask inline code spans (respecting backslash-escaped opening backticks per CommonMark §6.1,
    and skipping valid inline link destination/title spans `](...)` so a backtick inside a link
    title cannot pair with a backtick after the link), inline HTML comments, and optionally inline
    HTML tags & autolinks in left-to-right CommonMark precedence order."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text[i] == "\\" and i + 1 < n and text[i + 1] in _ASCII_PUNCT:
            i += 2
            continue
        if text[i : i + 2] == "](":
            parsed = _parse_inline_dest(text, i + 2)
            if parsed is not None:
                i = parsed[1] + 1
                continue
        if text[i : i + 4] == "<!--":
            end = text.find("-->", i + 4)
            stop = (end + 3) if end != -1 else n
            for x in range(i, stop):
                if out[x] != "\n":
                    out[x] = " "
            i = stop
            continue
        if text[i] == "`":
            j = i
            while j < n and text[j] == "`":
                j += 1
            run_len = j - i
            k = j
            close_end = -1
            while k < n:
                if text[k] == "`":
                    m = k
                    while m < n and text[m] == "`":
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
        if mask_html_tags and text[i] == "<":
            tm = _INLINE_HTML_TAG_RE.match(text, i) or _AUTOLINK_RE.match(text, i)
            if tm is not None:
                for x in range(i, tm.end()):
                    if out[x] != "\n":
                        out[x] = " "
                i = tm.end()
                continue
        i += 1
    return "".join(out)


def _rendered_label(label: str) -> str:
    """Render a CommonMark+GFM inline label to its visible plain text:
    - preserves code spans verbatim (stripping CommonMark single pad spaces);
    - unescapes backslash ASCII punctuation and HTML character references outside code spans;
    - strips HTML tags (including quoted attributes containing `>`) and HTML comments outside code;
    - resolves CommonMark §6.2 `*`/`_` and GFM `~` emphasis delimiters (including intraword
      `S5.**7**`) while keeping intraword `_` in Lean identifiers (`real_thm`) intact."""
    tokens: list[list] = []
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
        if ch == "\\" and i + 1 < n and label[i + 1] in _ASCII_PUNCT:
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

    for idx, tok in enumerate(tokens):
        if tok[0] != "delim":
            continue
        while tok[2] > 0 and tok[5]:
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


def _github_slug(heading: str) -> str:
    # Remove link/image destinations first, then render visible inline text.
    h = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    h = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", h)
    h = re.sub(r"\[([^\]]*)\]\[[^\]]*\]", r"\1", h)
    text = _rendered_label(h).lower()
    kept = "".join(
        c
        for c in text
        if c in " -" or unicodedata.category(c)[0] in "LMN" or unicodedata.category(c) == "Pc"
    )
    return kept.replace(" ", "-")


def _parse_inline_dest(text: str, start_after_lparen: int) -> tuple[str, int] | None:
    """Parse `(dest [title])` starting after `(`. Allows empty destinations `()` and `(<>)`."""
    n = len(text)
    k = start_after_lparen
    while k < n and text[k] in " \t\n":
        k += 1
    if k >= n:
        return None
    if text[k] == ")":
        return "", k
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
    ws_before_title = False
    while k < n and text[k] in " \t\n":
        ws_before_title = True
        k += 1
    if k < n and text[k] in ('"', "'", "("):
        if not ws_before_title:
            return None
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
    return _unescape_md_dest(dest), k


def _find_matching_rbracket(scan_masked: str, open_bracket: int) -> int:
    n = len(scan_masked)
    depth = 0
    j = open_bracket + 1
    while j < n:
        ch = scan_masked[j]
        if ch == "[" and not _is_escaped(scan_masked, j):
            depth += 1
        elif ch == "]" and not _is_escaped(scan_masked, j):
            if depth == 0:
                return j
            depth -= 1
        j += 1
    return -1


class _HTMLAnchorAndIdExtractor(HTMLParser):
    """Stdlib HTML5 attribute parser extracting exact `href` on `<a>` (including empty `""`, never
    `data-href`, never double-decoding) and exact `id` on any tag / legacy `name` ONLY on `<a>`."""

    def __init__(self, raw_text: str, line_starts: list[int], is_consumed_fn) -> None:
        super().__init__(convert_charrefs=False)
        self._raw = raw_text
        self._line_starts = line_starts
        self._is_consumed = is_consumed_fn
        self._active: tuple[int, int, str] | None = None
        self.anchors: list[tuple[int, str, str]] = []
        self.ids: set[str] = set()

    def _offset(self) -> int:
        ln, col = self.getpos()
        return self._line_starts[ln - 1] + col

    def _flush_active(self, end_off: int) -> None:
        if self._active is None:
            return
        start_off, inner_start, href = self._active
        self.anchors.append((start_off, self._raw[inner_start:end_off], href))
        self._active = None

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        start_off = self._offset()
        t_low = tag.lower()
        for attr_name, attr_val in attrs:
            aname = attr_name.lower()
            if aname == "id" and attr_val:
                self.ids.add(attr_val)
            elif aname == "name" and t_low == "a" and attr_val:
                self.ids.add(attr_val)
        if t_low != "a":
            return
        if self._active is not None:
            self._flush_active(start_off)
        if self._is_consumed(start_off):
            return
        href: str | None = None
        for attr_name, attr_val in attrs:
            if attr_name.lower() == "href" and attr_val is not None:
                # HTMLParser has already decoded character refs in `attrs` once; do NOT decode again.
                href = attr_val.strip()
                break
        if href is not None:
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


def _extract_html_only(raw_html: str) -> tuple[list[tuple[str, str]], set[str]]:
    """Extract raw HTML `<a>` hyperlinks and `id`/`a[name]` attributes from an HTML block (ignoring HTML comments)."""
    masked = re.sub(
        r"<!--.*?-->|<!--.*\Z",
        lambda m: "".join("\n" if ch == "\n" else " " for ch in m.group(0)),
        raw_html,
        flags=re.S,
    )
    line_starts = [0]
    for idx_ch, ch in enumerate(masked):
        if ch == "\n":
            line_starts.append(idx_ch + 1)
    ext = _HTMLAnchorAndIdExtractor(raw_html, line_starts, lambda _off: False)
    ext.feed(masked)
    ext.close()
    return [(lbl, dest) for _off, lbl, dest in ext.anchors], ext.ids


def _extract_inline_links_and_ids(
    chunk: str,
    ref_defs: dict[str, str],
) -> tuple[list[tuple[str, str]], set[str]]:
    """Extract rendered Markdown hyperlinks, HTML `<a>` tags, and HTML `id`/`a[name]` attrs from an
    inline Markdown chunk (paragraph, heading, or GFM table cell), masking inline HTML tags/autolinks
    during Markdown link scans and respecting exact backslash parity."""
    html_masked = _inline_non_rendered_mask(chunk, mask_html_tags=False)
    scan_masked = _inline_non_rendered_mask(chunk, mask_html_tags=True)
    n = len(scan_masked)
    found: list[tuple[int, str, str]] = []
    consumed: list[tuple[int, int]] = []

    def is_consumed(idx: int) -> bool:
        return any(a <= idx < b for a, b in consumed)

    # 0. Consume ALL Markdown images (`![alt](dest)`, `![alt][ref]`, `![alt][]`, `![alt]`)
    i = 0
    while i < n:
        if scan_masked[i : i + 2] == "![" and not _is_escaped(scan_masked, i):
            close_idx = _find_matching_rbracket(scan_masked, i + 1)
            if close_idx != -1:
                if close_idx + 1 < n and scan_masked[close_idx + 1] == "(":
                    parsed = _parse_inline_dest(chunk, close_idx + 2)
                    if parsed is not None:
                        consumed.append((i, parsed[1] + 1))
                        i = parsed[1] + 1
                        continue
                if close_idx + 1 < n and scan_masked[close_idx + 1] == "[":
                    r_end = _find_matching_rbracket(scan_masked, close_idx + 1)
                    if r_end != -1:
                        raw_alt = chunk[i + 2 : close_idx]
                        raw_ref = chunk[close_idx + 2 : r_end]
                        key = _norm_ref_label(raw_alt if not raw_ref.strip() else raw_ref)
                        if key in ref_defs:
                            consumed.append((i, r_end + 1))
                            i = r_end + 1
                            continue
                if _norm_ref_label(chunk[i + 2 : close_idx]) in ref_defs:
                    consumed.append((i, close_idx + 1))
                    i = close_idx + 1
                    continue
        i += 1

    # 1. Inline hyperlinks `[label](dest [title])` (including empty `()`)
    pos = 0
    while True:
        close_idx = scan_masked.find("](", pos)
        if close_idx == -1:
            break
        pos = close_idx + 2
        if is_consumed(close_idx) or _is_escaped(scan_masked, close_idx):
            continue
        depth = 0
        open_idx = -1
        j = close_idx - 1
        while j >= 0:
            ch = scan_masked[j]
            if ch == "]" and not _is_escaped(scan_masked, j):
                depth += 1
            elif ch == "[" and not _is_escaped(scan_masked, j):
                if depth == 0:
                    open_idx = j
                    break
                depth -= 1
            j -= 1
        if open_idx == -1 or is_consumed(open_idx):
            continue
        if open_idx > 0 and scan_masked[open_idx - 1] == "!" and not _is_escaped(scan_masked, open_idx - 1):
            continue
        parsed = _parse_inline_dest(chunk, close_idx + 2)
        if parsed is None:
            continue
        dest, end_paren = parsed
        found.append((open_idx, chunk[open_idx + 1 : close_idx], dest))
        consumed.append((open_idx, end_paren + 1))
        pos = end_paren + 1

    # 2. Reference-style hyperlinks `[label][ref]`, `[label][]`, and shortcut `[label]`
    if ref_defs:
        i = 0
        while i < n:
            if scan_masked[i] != "[" or _is_escaped(scan_masked, i) or is_consumed(i):
                i += 1
                continue
            if i > 0 and scan_masked[i - 1] == "!" and not _is_escaped(scan_masked, i - 1):
                i += 1
                continue
            close_idx = _find_matching_rbracket(scan_masked, i)
            if close_idx == -1 or is_consumed(close_idx):
                i += 1
                continue
            raw_label = chunk[i + 1 : close_idx]
            if close_idx + 1 < n and scan_masked[close_idx + 1] == "[":
                r_end = _find_matching_rbracket(scan_masked, close_idx + 1)
                if r_end != -1 and not is_consumed(r_end):
                    raw_ref = chunk[close_idx + 2 : r_end]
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

    # 3. Raw HTML `<a>` and `id`/`a[name]` outside inline code/comments
    line_starts = [0]
    for idx_ch, ch in enumerate(html_masked):
        if ch == "\n":
            line_starts.append(idx_ch + 1)
    ext = _HTMLAnchorAndIdExtractor(chunk, line_starts, is_consumed)
    ext.feed(html_masked)
    ext.close()
    found.extend(ext.anchors)

    found.sort(key=lambda item: item[0])
    return [(lbl, dest) for _off, lbl, dest in found], ext.ids


_CANONICAL_HTML_RE = re.compile(
    r"<!--|-->|<!\[|<\?|<![A-Z]|</?[A-Za-z][A-Za-z0-9-]*(?:[\s/>]|$)|<[A-Za-z][A-Za-z0-9+.-]*:",
)
_CANONICAL_REF_LINE_RE = re.compile(r"^ {0,3}\[[^\]\n]+\]:", re.M)
_DISALLOWED_UNICODE_WS = frozenset("\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u200b\u2028\u2029\u202f\u205f\ufeff\u0085\x0b\x0c")


def _rendered_heading_text(htext: str, ref_defs: dict[str, str]) -> str:
    """Render visible plain text of a Markdown heading, discarding link destinations and tooltips."""
    scan_masked = _inline_non_rendered_mask(htext, mask_html_tags=True)
    # Replace every inline link `[label](dest [title])` with its label only (outermost/leftmost).
    out_parts: list[str] = []
    n = len(htext)
    pos = 0
    cursor = 0
    while True:
        close_idx = scan_masked.find("](", pos)
        if close_idx == -1:
            break
        pos = close_idx + 2
        if _is_escaped(scan_masked, close_idx):
            continue
        depth = 0
        open_idx = -1
        j = close_idx - 1
        while j >= cursor:
            ch = scan_masked[j]
            if ch == "]" and not _is_escaped(scan_masked, j):
                depth += 1
            elif ch == "[" and not _is_escaped(scan_masked, j):
                if depth == 0:
                    open_idx = j
                    break
                depth -= 1
            j -= 1
        if open_idx == -1:
            continue
        parsed = _parse_inline_dest(htext, close_idx + 2)
        if parsed is None:
            continue
        _dest, end_paren = parsed
        is_img = open_idx > 0 and scan_masked[open_idx - 1] == "!" and not _is_escaped(scan_masked, open_idx - 1)
        out_parts.append(htext[cursor : (open_idx - 1 if is_img else open_idx)])
        out_parts.append(htext[open_idx + 1 : close_idx])
        cursor = end_paren + 1
        pos = cursor
    out_parts.append(htext[cursor:n])
    collapsed = "".join(out_parts)
    # Also collapse full/collapsed reference links `[label][ref]` if present (under strict_canonical=False).
    if ref_defs:
        collapsed = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", r"\1", collapsed)
    return _rendered_label(collapsed)


def _check_canonical_inline(chunk: str, doc_name: str) -> None:
    """Enforce the unambiguous canonical inline-Markdown subset outside inline code spans:
    forbids backslash-escaped Markdown punctuation, non-ASCII layout whitespace (NBSP/U+2028/etc.),
    raw HTML tags/comments/URI+email autolinks, HTML character entities, Markdown images, link
    titles / `<dest>` / backticks inside `](...)`, and reference-link definitions."""
    outside_parts: list[str] = []
    i, n = 0, len(chunk)
    while i < n:
        ch = chunk[i]
        if ch in _DISALLOWED_UNICODE_WS:
            require(False, f"Disallowed Unicode whitespace {ch!r} in {doc_name}")
        if ch == "\\" and i + 1 < n and chunk[i + 1] in _ASCII_PUNCT and chunk[i + 1] not in "{}$%,;":
            require(False, f"Disallowed Markdown backslash escape {chunk[i : i + 2]!r} in {doc_name}")
        if chunk[i : i + 2] == "](":
            # In canonical subset, inline link destinations MUST be bare paths/URLs with NO `<dest>`,
            # NO link titles, NO whitespace (ASCII or Unicode), NO backslashes, NO quotes, NO control
            # chars, and NO backticks inside `](...)`!
            k = i + 2
            pdepth = 0
            while k < n:
                c_dest = chunk[k]
                if c_dest == "(":
                    pdepth += 1
                elif c_dest == ")":
                    if pdepth == 0:
                        break
                    pdepth -= 1
                elif (
                    c_dest in _DISALLOWED_UNICODE_WS
                    or c_dest.isspace()
                    or c_dest in "<>\"'`\\"
                    or ord(c_dest) < 0x20
                    or ord(c_dest) == 0x7F
                ):
                    require(
                        False,
                        f"Disallowed link title, whitespace, escape, angle-bracket destination, or backtick in link target in {doc_name}: {chunk[i : min(n, i + 40)]!r}",
                    )
                k += 1
            outside_parts.append(chunk[i : min(n, k + 1)])
            i = min(n, k + 1)
            continue
        if ch == "`":
            j = i
            while j < n and chunk[j] == "`":
                j += 1
            run_len = j - i
            k = j
            close_end = -1
            while k < n:
                if chunk[k] == "`":
                    m = k
                    while m < n and chunk[m] == "`":
                        m += 1
                    if m - k == run_len:
                        close_end = m
                        break
                    k = m
                    continue
                k += 1
            if close_end != -1:
                outside_parts.append(" ")
                i = close_end
                continue
            outside_parts.append(chunk[i:j])
            i = j
            continue
        outside_parts.append(ch)
        i += 1
    prose = "".join(outside_parts)
    m_html = _CANONICAL_HTML_RE.search(prose)
    if m_html is not None:
        require(False, f"Disallowed raw HTML/comment/autolink {m_html.group(0)!r} outside code spans in {doc_name}")
    m_auto = _AUTOLINK_RE.search(prose)
    if m_auto is not None:
        require(False, f"Disallowed autolink {m_auto.group(0)!r} outside code spans in {doc_name}")
    m_ent = _HTML_ENTITY_RE.search(prose)
    if m_ent is not None:
        require(False, f"Disallowed HTML character entity {m_ent.group(0)!r} outside code spans in {doc_name}")
    require("![" not in prose, f"Disallowed Markdown image syntax '![' outside code spans in {doc_name}")
    m_ref = _CANONICAL_REF_LINE_RE.search(prose)
    if m_ref is not None:
        require(False, f"Disallowed reference-link definition {m_ref.group(0)!r} outside code spans in {doc_name}")


def parse_markdown_document(
    md_text: str,
    *,
    strict_canonical: bool = True,
    doc_name: str = "<markdown>",
) -> dict:
    """Single-parse CommonMark + GFM representation of `md_text`, providing consistent rendered
    headings, anchors, document-wide references, hyperlinks, and section-tagged GFM tables.
    When `strict_canonical=True` (default for Paper 11's 5 controlled documents), enforces the
    unambiguous canonical inline-Markdown subset outside fenced and inline code spans."""
    lines = _split_source_lines(md_text)
    if strict_canonical and lines:
        first_trimmed = lines[0].rstrip(" \t")
        if first_trimmed in ("---", "+++"):
            require(False, f"Disallowed YAML/TOML front matter / leading {first_trimmed!r} in {doc_name}")
    ref_defs: dict[str, str] = {}
    lazy_seen: list[str] = []
    blocks = _parse_blocks(
        lines,
        ref_defs,
        lazy_seen=lazy_seen,
        top_level=True,
        allow_front_matter=not strict_canonical,
    )

    if strict_canonical:
        require(not ref_defs, f"Disallowed reference-link definitions in {doc_name}: {sorted(ref_defs)}")
        if lazy_seen:
            require(
                False,
                f"Disallowed lazy continuation line in blockquote/list in {doc_name}: {lazy_seen[0]!r}",
            )

    anchors: set[str] = set()
    slug_counts: dict[str, int] = {}
    headings: list[tuple[int, str]] = []
    links: list[tuple[str, str]] = []
    section_tables: list[dict] = []
    current_h2: str | None = None

    for blk in blocks:
        kind = blk["kind"]
        if kind == "code_block":
            if strict_canonical:
                subkind = blk.get("subkind", "fenced")
                require(subkind != "indented", f"Disallowed indented code block in {doc_name} (use fenced code)")
                require(subkind != "unclosed_fence", f"Unclosed fenced code block in {doc_name}")
            continue
        if kind in ("html_raw", "html_opaque", "html_comment"):
            if strict_canonical:
                require(False, f"Disallowed raw HTML / HTML comment block ({kind}) in {doc_name}")
            if kind == "html_raw":
                h_links, h_ids = _extract_html_only(blk["text"])
                links.extend(h_links)
                anchors |= h_ids
            continue
        if kind == "heading":
            lvl = blk["level"]
            htext = blk["text"]
            if strict_canonical:
                _check_canonical_inline(htext, doc_name)
            rendered_h = _rendered_heading_text(htext, ref_defs)
            headings.append((lvl, rendered_h))
            if lvl <= 2:
                current_h2 = rendered_h if lvl == 2 else None
            slug = _github_slug(htext)
            if slug:
                cnt = slug_counts.get(slug, 0)
                slug_counts[slug] = cnt + 1
                anchors.add(slug if not cnt else f"{slug}-{cnt}")
            h_links, h_ids = _extract_inline_links_and_ids(htext, ref_defs)
            links.extend(h_links)
            anchors |= h_ids
        elif kind == "paragraph":
            if strict_canonical:
                _check_canonical_inline(blk["text"], doc_name)
            p_links, p_ids = _extract_inline_links_and_ids(blk["text"], ref_defs)
            links.extend(p_links)
            anchors |= p_ids
        elif kind == "gfm_table":
            if strict_canonical:
                for raw_ln in blk.get("raw_lines", []):
                    for ch in raw_ln:
                        if ch in _DISALLOWED_UNICODE_WS:
                            require(False, f"Disallowed Unicode whitespace {ch!r} in GFM table in {doc_name}")
                    require(r"\|" not in raw_ln, f"Disallowed Markdown backslash escape '\\\\|' in GFM table in {doc_name}")
                    raw_cells = _split_gfm_raw_cells(raw_ln)
                    require(raw_cells is not None, f"Malformed GFM table row in {doc_name}: {raw_ln!r}")
                    for raw_cell in raw_cells:
                        _check_canonical_inline(raw_cell, doc_name)
            parsed_rows: list[list[tuple[str, list[tuple[str, str]]]]] = []
            for hcell in blk["header"]:
                if strict_canonical:
                    _check_canonical_inline(hcell, doc_name)
                c_links, c_ids = _extract_inline_links_and_ids(hcell, ref_defs)
                links.extend(c_links)
                anchors |= c_ids
            for row in blk["rows"]:
                parsed_row: list[tuple[str, list[tuple[str, str]]]] = []
                for cell in row:
                    if strict_canonical:
                        _check_canonical_inline(cell, doc_name)
                    c_links, c_ids = _extract_inline_links_and_ids(cell, ref_defs)
                    links.extend(c_links)
                    anchors |= c_ids
                    parsed_row.append((cell, c_links))
                parsed_rows.append(parsed_row)
            section_tables.append({"section_h2": current_h2, "header": blk["header"], "rows": parsed_rows})

    return {
        "ref_defs": ref_defs,
        "anchors": anchors,
        "headings": headings,
        "links": links,
        "section_tables": section_tables,
        "total_lines": len(lines),
    }


def parse_paper_audit_table(
    paper_text: str,
    *,
    parsed_doc: dict | None = None,
    strict_canonical: bool = True,
) -> dict[str, dict]:
    """Extract rendered §8 GFM Audit Table rows from the single-parse document, unconditionally
    requiring a visible rendered level-2 `## 8. ... Audit Table` heading (reset on any level-1
    heading) and verifying that each expected citation occupies a real GFM table row with its
    single rendered hyperlink in cell 4."""
    doc = (
        parsed_doc
        if parsed_doc is not None
        else parse_markdown_document(paper_text, strict_canonical=strict_canonical, doc_name="paper-zh.md")
    )
    sec8_exists = any(
        lvl == 2 and re.match(r"^8\.[ \t]+.*Audit Table", htext) is not None
        for lvl, htext in doc["headings"]
    )
    require(sec8_exists, "Missing visible paper section 8 Audit Table")
    tables = [
        tbl
        for tbl in doc["section_tables"]
        if tbl["section_h2"] is not None and re.match(r"^8\.[ \t]+.*Audit Table", tbl["section_h2"]) is not None
    ]
    require(bool(tables), "Missing rendered GFM table in section 8 Audit Table")

    rows: dict[str, dict] = {}
    for tbl in tables:
        for parsed_row in tbl["rows"]:
            if len(parsed_row) != 6:
                continue
            cid = _rendered_label(parsed_row[0][0])
            if not re.fullmatch(r"S[0-9]+\.[0-9]+", cid):
                continue
            pkg = _rendered_label(parsed_row[1][0])
            require(
                re.fullmatch(r"EA[123]", pkg) is not None,
                f"Malformed citation row in section 8 (package {pkg!r}): {parsed_row[1][0]!r}",
            )
            full_name = _rendered_label(parsed_row[2][0])
            require(bool(full_name), f"Malformed citation row in section 8 (empty name) for {cid}")
            ax_label = _rendered_label(parsed_row[3][0])
            require(bool(ax_label), f"Malformed citation row in section 8 (empty axioms) for {cid}")
            src_links = parsed_row[4][1]
            require(
                len(src_links) == 1,
                f"Expected exactly 1 rendered hyperlink in §8 row {cid} source cell, got {len(src_links)}: {parsed_row[4][0]!r}",
            )
            raw_link_label, link_href = src_links[0]
            link_text = _rendered_label(raw_link_label)
            summary = _rendered_label(parsed_row[5][0])
            require(cid not in rows, f"Duplicate ID {cid} in paper §8 Audit Table")
            require(bool(summary.strip()), f"Empty summary cell in §8 row {cid}")
            require("#" in link_href, f"Missing #L<line> anchor in §8 row {cid}: {link_href}")
            _rel_part, frag_part = link_href.split("#", 1)
            line_m = re.fullmatch(r"L([1-9][0-9]*)", frag_part)
            require(line_m is not None, f"Malformed #L<line> anchor in §8 row {cid}: {link_href}")
            rows[cid] = {
                "package": pkg,
                "full_name": full_name,
                "ax_label": ax_label,
                "link_text": link_text,
                "link_href": link_href,
                "frag": frag_part,
                "line": int(line_m.group(1)),
                "summary": summary.strip(),
            }
    return rows


_GIT_TRACKED_CACHE: dict[Path, tuple[set[str], set[str]] | None] = {}


def _get_git_tracked(repo_root: Path) -> tuple[set[str], set[str]] | None:
    """Return `(tracked_files, tracked_dirs)` from `git ls-files -z` (exact case-sensitive POSIX
    paths, never including `.git` or untracked files) when `repo_root` is a Git checkout."""
    root = repo_root.resolve()
    if root in _GIT_TRACKED_CACHE:
        return _GIT_TRACKED_CACHE[root]
    if not (root / ".git").exists():
        _GIT_TRACKED_CACHE[root] = None
        return None
    proc = subprocess.run(
        ["git", "ls-files", "-z"],
        cwd=str(root),
        capture_output=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"git ls-files failed in {root}: {proc.stderr.decode('utf-8', 'replace')}",
    )
    files: set[str] = set()
    dirs: set[str] = set()
    for raw_entry in proc.stdout.split(b"\x00"):
        if not raw_entry:
            continue
        rel_posix = raw_entry.decode("utf-8", "surrogateescape")
        files.add(rel_posix)
        p = PurePosixPath(rel_posix)
        for par in p.parents:
            ps = par.as_posix()
            if ps != ".":
                dirs.add(ps)
    res = (files, dirs)
    _GIT_TRACKED_CACHE[root] = res
    return res


def _resolve_repo_relative_path(base_dir: Path, rel: str, repo_root: Path, context: str) -> Path:
    """Resolve a strictly repository-relative link path while forbidding:
    - absolute (`/Users/...`), scheme-relative (`//...`), or home-relative (`~`) paths;
    - URI schemes / colons, backslashes, query strings, percent-encoding, empty segments (`//`);
    - any `..` traversal step that leaves `repo_root` (even if later segments re-enter it by name)
      or any non-canonical `..` after a named directory segment;
    - any `.git` path segment;
    - case mismatches on case-insensitive filesystems (verified per segment via `os.listdir`);
    - untracked / non-tree paths when `repo_root` is a Git checkout (`git ls-files -z`);
    - symlink escapes outside `repo_root`."""
    require(bool(rel), f"Empty relative path in {context}")
    require(not rel.startswith("/"), f"Absolute or root-relative path disallowed in {context}: {rel!r}")
    require(not rel.startswith("~"), f"Home-relative path disallowed in {context}: {rel!r}")
    require("\\" not in rel, f"Backslash disallowed in relative path in {context}: {rel!r}")
    require(":" not in rel, f"URI scheme or colon disallowed in relative path in {context}: {rel!r}")
    require("?" not in rel, f"Query string disallowed in relative path in {context}: {rel!r}")
    require("%" not in rel, f"Percent-encoding disallowed in relative path in {context}: {rel!r}")
    require(not Path(rel).is_absolute(), f"Absolute path disallowed in {context}: {rel!r}")

    root_resolved = repo_root.resolve()
    base_resolved = base_dir.resolve()
    require(
        base_resolved == root_resolved or root_resolved in base_resolved.parents,
        f"Base directory {base_resolved} is outside repository root {root_resolved} in {context}",
    )
    rel_base = base_resolved.relative_to(root_resolved)
    stack: list[str] = list(rel_base.parts)

    raw_parts = rel.split("/")
    seen_named = False
    for idx, seg in enumerate(raw_parts):
        if seg == "":
            require(idx == len(raw_parts) - 1, f"Empty path segment '//' disallowed in {context}: {rel!r}")
            continue
        require(seg != ".", f"Dot path segment '.' disallowed in {context}: {rel!r}")
        if seg == "..":
            require(
                not seen_named,
                f"Non-canonical '..' after directory segment disallowed in {context}: {rel!r}",
            )
            require(
                len(stack) > 0,
                f"Relative link escapes repository root during traversal in {context}: {rel!r}",
            )
            stack.pop()
            continue
        require(seg != ".git", f"Link to .git metadata disallowed in {context}: {rel!r}")
        seen_named = True
        stack.append(seg)

    require(len(stack) > 0, f"Relative link resolves to repository root directory in {context}: {rel!r}")

    cur = root_resolved
    for seg in stack:
        require(cur.is_dir(), f"Broken relative link in {context}: {rel!r}")
        try:
            entries = os.listdir(cur)
        except OSError as exc:
            require(False, f"Cannot list directory {cur} for {context}: {exc}")
        require(
            seg in entries,
            f"Broken relative link (missing or wrong-case segment {seg!r}) in {context}: {rel!r}",
        )
        cur = cur / seg

    if rel.endswith("/"):
        require(cur.is_dir(), f"Broken relative link (trailing '/' on non-directory) in {context}: {rel!r}")

    rel_posix = "/".join(stack)
    tracked = _get_git_tracked(root_resolved)
    if tracked is not None:
        tracked_files, tracked_dirs = tracked
        if rel.endswith("/"):
            require(
                rel_posix in tracked_dirs,
                f"Directory link is not in the Git-tracked tree in {context}: {rel!r} ({rel_posix})",
            )
        else:
            require(
                rel_posix in tracked_files or rel_posix in tracked_dirs,
                f"Relative link target is not in the Git-tracked tree in {context}: {rel!r} ({rel_posix})",
            )

    target = cur.resolve()
    require(
        target == root_resolved or root_resolved in target.parents,
        f"Relative link escapes repository root via symlink in {context}: {rel!r} -> {target}",
    )
    return target


def verify_markdown_links(
    md_path: Path,
    by_id: dict[str, dict] | None = None,
    lean_root: Path | None = None,
    *,
    decl_index: dict[str, set[tuple[Path, int]]] | None = None,
    min_lean_links: int = 0,
    parsed_doc: dict | None = None,
    strict_canonical: bool = True,
    repo_root: Path | None = None,
) -> int:
    """Verify every rendered hyperlink node in `md_path` using the single-parse canonical
    CommonMark+GFM AST."""
    text = md_path.read_text(encoding="utf-8")
    require(bool(text.strip()), f"Empty markdown document: {md_path.name}")
    doc = (
        parsed_doc
        if parsed_doc is not None
        else parse_markdown_document(text, strict_canonical=strict_canonical, doc_name=md_path.name)
    )
    resolved_md = md_path.resolve()
    if repo_root is not None:
        eff_repo_root = repo_root.resolve()
    else:
        default_root = REPO_ROOT.resolve()
        eff_repo_root = (
            default_root
            if (resolved_md == default_root or default_root in resolved_md.parents)
            else resolved_md.parent
        )

    md_cache: dict[Path, tuple[set[str], int]] = {
        resolved_md: (doc["anchors"], doc["total_lines"])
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
            target_doc = parse_markdown_document(
                resolved.read_text(encoding="utf-8"),
                strict_canonical=False,
                doc_name=resolved.name,
            )
            md_cache[resolved] = (target_doc["anchors"], target_doc["total_lines"])
        anchors, total_lines = md_cache[resolved]
        line_m = re.fullmatch(r"L([1-9][0-9]*)(?:-L([1-9][0-9]*))?", raw_frag)
        if line_m is not None:
            start_ln = int(line_m.group(1))
            end_ln = int(line_m.group(2)) if line_m.group(2) is not None else start_ln
            ok = 1 <= start_ln <= end_ln <= total_lines
        else:
            ok = bool(wanted) and (wanted in anchors or wanted.lower() in anchors)
        require(ok, f"Broken markdown anchor {raw_href} in {md_path.name}")

    checked = 0
    validated_lean_decl_links = 0
    for label, raw_href in doc["links"]:
        rendered = _rendered_label(label)
        is_cid_label = bool(re.fullmatch(r"[Ss]\s*\d+\s*\.\s*\d+", rendered, re.S))
        is_file_line_label = bool(re.search(r"\.lean\s*#", rendered, re.I | re.S))
        is_bare_lean_file_label = bool(
            not is_file_line_label and re.fullmatch(r"[^\s#]+\.lean", rendered, re.I | re.S)
        )
        if is_cid_label:
            require(
                re.fullmatch(r"S[1-9][0-9]*\.[1-9][0-9]*", rendered) is not None,
                f"Malformed citation ID label [{label}]({raw_href}) in {md_path.name}",
            )
        if is_file_line_label:
            require(
                re.fullmatch(r"[A-Za-z0-9_.-]+\.lean#L[1-9][0-9]*", rendered) is not None,
                f"Malformed Lean file-line label [{label}]({raw_href}) in {md_path.name}",
            )
        if is_bare_lean_file_label:
            require(
                re.fullmatch(r"[A-Za-z0-9_.-]+\.lean", rendered) is not None,
                f"Malformed Lean file label [{label}]({raw_href}) in {md_path.name}",
            )
        is_ident_label = bool(
            not is_cid_label
            and not is_file_line_label
            and not is_bare_lean_file_label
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
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Citation ID link [{label}]({raw_href}) in {md_path.name} must target its pinned .lean#L<line> file",
            )
        if is_file_line_label:
            require(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Lean file-line link [{label}]({raw_href}) in {md_path.name} must target a .lean#L<line> file",
            )
        if is_bare_lean_file_label:
            require(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Lean file link [{label}]({raw_href}) in {md_path.name} must target its matching .lean file",
            )
        if is_known_decl_label:
            require(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} must target its canonical .lean#L<line> source",
            )

        require(bool(raw_href), f"Empty link destination on [{label}]() in {md_path.name}")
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
        target = _resolve_repo_relative_path(md_path.parent, rel, eff_repo_root, f"{md_path.name} ({raw_href})")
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
        if is_bare_lean_file_label:
            require(
                target.suffix == ".lean" and target.name == rendered,
                f"Lean file link [{label}]({raw_href}) in {md_path.name} must target {rendered!r}",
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
                    re.fullmatch(r"L[1-9][0-9]*", frag) is not None,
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
                            frag == f"L{entry['line']}" and ln == int(entry["line"]),
                            f"Citation link {rendered} in {md_path.name} points to wrong line {frag} != L{entry['line']}",
                        )
                    validated_lean_decl_links += 1
                elif is_file_line_label:
                    require(
                        rendered == f"{target.name}#{frag}" and frag == f"L{ln}",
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
    require(
        citations.get("toolchain") == EXPECTED_TOOLCHAIN,
        f"citations.json toolchain mismatch: {citations.get('toolchain')!r} != {EXPECTED_TOOLCHAIN!r}",
    )
    require(
        citations.get("row") == EXPECTED_ROW,
        f"citations.json row mismatch: {citations.get('row')!r} != {EXPECTED_ROW!r}",
    )
    require(
        set(citations.get("receipts", {}).keys()) == set(PACKAGE_SPECS.keys()),
        "citations.json must bind exactly EA1, EA2, EA3 receipts",
    )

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
        require(
            rec.get("toolchain") == EXPECTED_TOOLCHAIN,
            f"{pkg} receipt toolchain mismatch: {rec.get('toolchain')!r}",
        )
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
        require(
            cit_rec.get("total_authored_theorems") == spec["expected_total_theorems"],
            f"citations.json theorem count mismatch for {pkg}",
        )

        require(
            core_mod["authored_union_axioms"] == [],
            f"{pkg} Core authored axioms non-empty: {core_mod['authored_union_axioms']}",
        )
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

    # Single parse of `paper-zh.md` shared by both §8 GFM Audit Table validation and link checking.
    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    paper_doc = parse_markdown_document(paper_text, strict_canonical=True, doc_name=PAPER_PATH.name)
    table_rows = parse_paper_audit_table(paper_text, parsed_doc=paper_doc)
    require(
        set(table_rows.keys()) == set(EXPECTED_IDS),
        f"Paper §8 Audit Table ID mismatch: {sorted(set(table_rows.keys()) ^ set(EXPECTED_IDS))}",
    )
    for cid, entry in by_id.items():
        row = table_rows[cid]
        mod_info = receipts_data[entry["package"]]["modules"][entry["module"]]
        require(row["package"] == entry["package"], f"§8 package mismatch for {cid}")
        require(row["full_name"] == entry["full_name"], f"§8 name mismatch for {cid}")
        require(
            row["frag"] == f"L{entry['line']}" and row["line"] == int(entry["line"]),
            f"§8 line mismatch for {cid}: #{row['frag']} != #L{entry['line']}",
        )
        expected_ax_tag = axiom_tag_for(entry["axioms"])
        require(row["ax_label"] == expected_ax_tag, f"§8 axiom label mismatch for {cid}: {row['ax_label']} != {expected_ax_tag}")
        require(
            row["link_text"] == f"{Path(entry['file']).name}#L{entry['line']}",
            f"§8 source label mismatch for {cid}",
        )
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = _resolve_repo_relative_path(HERE, rel_target, REPO_ROOT, f"§8 {cid} ({row['link_href']})")
        expected_target = (LEAN_ROOT / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§8 link target does not exist for {cid}: {resolved_target}")
        require(
            resolved_target == expected_target,
            f"§8 target file mismatch for {cid}: {resolved_target} != {expected_target}",
        )

    decl_index = build_lean_decl_index(sources, receipts_data, LEAN_ROOT)
    links_checked = {
        "paper_zh": verify_markdown_links(PAPER_PATH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=38, parsed_doc=paper_doc, repo_root=REPO_ROOT),
        "readme": verify_markdown_links(HERE / "README.md", by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, repo_root=REPO_ROOT),
        "audit_log": verify_markdown_links(AUDIT_LOG_PATH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, repo_root=REPO_ROOT),
        "overview_zh": verify_markdown_links(OVERVIEW_ZH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=20, repo_root=REPO_ROOT),
        "overview_en": verify_markdown_links(OVERVIEW_EN, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=20, repo_root=REPO_ROOT),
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
