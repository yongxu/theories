#!/usr/bin/env python3
"""Read-only, stdlib, -O-safe source/receipt citation gate for Paper 11.

No Lean execution and no writes. This checks a pinned previous Lean receipt, not
current compiled proof terms or empirical truth. Header signatures exclude the
outer proof delimiter (:= or equation |), but include all nested let assignments.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
from functools import lru_cache
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_REL = 'experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way'
RECEIPT_REL = LEAN_REL + '/evolutionary-way-verification.json'
RECEIPT_SHA256 = '78c3cf54f7ad79152b9840f01bc8c932267d9ff5990a429b93712d6aa468ff80'
RECEIPT_PATH = REPO_ROOT / RECEIPT_REL
CITATIONS_PATH = HERE / 'citations.json'
PAPER_PATH = HERE / 'paper-zh.md'
STANDARD_AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
GROUP_NAMES = (
    ('keystone_orbit_closed_form', 'short_horizon_favors_extractor',
     'long_horizon_eliminates_extractor', 'horizon_crossover_phase_flip',
     'diverse_keystone_survives_changing_shocks_vs_monoculture',
     'join_evolution_selection_and_interdependence', 'geometric_sum_identity',
     'horizon_discounted_fitness_crossover', 'concrete_horizon_crossover_witness',
     'monoculture_vs_diverse_keystone_multiplicative_viability'),
    ('reactive_post_hoc_selection_dies_on_single_biosphere',
     'parallel_ensemble_vs_single_biosphere_separation',
     'anticipatory_jiandao_preserves_single_biosphere', 'join_mediated_latency_overshoot_wall',
     'precommit_reserve_closed_form', 'fast_iteration_latency_overshoot_wall'),
    ('infinite_horizon_selection_retains_clearer_over_dweller',
     'retired_feeder_excluded_by_dynamic_dependence',
     'evolutionary_screening_paramIndep_of_uncoupled_stranger',
     'boundaries_decompose_exact_step_to_shengsheng'),
    ('evolved_conscience_internalizes_long_horizon_viability',
     'conscience_selection_across_generations', 'substrate_universal_conscience_simulation',
     'conscience_horizon_compression_bound'),
    ('alienation_by_proxy_override_reopens_collapse',
     'alienation_by_scale_mismatch_blinds_ancestral_conscience',
     'alienation_by_sealed_feedback_silences_conscience',
     'three_way_alienation_and_de_alienation_dichotomy', 'de_alienation_recovery_requires_headroom',
     'quantitative_alienation_threshold_dichotomy', 'de_alienation_continuous_headroom_window',
     'anytime_alienation_monitoring_bridge'),
    ('evolutionary_firewall1_finite_calm_never_certifies',
     'evolutionary_firewall2_conscience_selection_never_entails_transcendent_universality',
     'evolutionary_way_core_master_theorem', 'evolutionary_way_dynamics_master_synthesis'),
)
EXPECTED_NAMES = {f'E{g}.{i}': name for g, group in enumerate(GROUP_NAMES, 1)
                  for i, name in enumerate(group, 1)}
EXPECTED_IDS = tuple(EXPECTED_NAMES)
DYNAMICS_IDS = {'E1.7', 'E1.8', 'E1.9', 'E1.10', 'E2.5', 'E2.6', 'E4.4',
                'E5.6', 'E5.7', 'E5.8', 'E6.4'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError('PAPER11 VERIFICATION FAILURE: ' + message)


def sha256_file(path: Path) -> str:
    require(path.is_file(), f'Missing file: {path}')
    return hashlib.sha256(path.read_bytes()).hexdigest()


@lru_cache(maxsize=8)
def strip_lean_comments(src: str, *, mask_strings: bool = True) -> str:
    """Nested comments and escaped strings; preserves every offset and newline."""
    out = list(src)
    i, depth, in_string = 0, 0, False
    def blank(j: int) -> None:
        if src[j] != '\n':
            out[j] = ' '
    while i < len(src):
        pair = src[i:i + 2]
        if depth:
            if pair in ('/-', '-/'):
                depth += 1 if pair == '/-' else -1
                blank(i); blank(i + 1); i += 2
            else:
                blank(i); i += 1
        elif in_string:
            if mask_strings:
                blank(i)
            if src[i] == '\\' and i + 1 < len(src):
                if mask_strings:
                    blank(i + 1)
                i += 2
            else:
                if src[i] == '"':
                    in_string = False
                i += 1
        elif pair == '/-':
            depth = 1
            blank(i); blank(i + 1); i += 2
        elif pair == '--':
            while i < len(src) and src[i] != '\n':
                blank(i); i += 1
        elif src[i] == '"':
            in_string = True
            if mask_strings:
                blank(i)
            i += 1
        else:
            i += 1
    require(depth == 0, 'Unclosed block comment')
    require(not in_string, 'Unclosed string')
    return ''.join(out)


def extract_complete_header_signature(raw_src: str, start_line_1based: int) -> str:
    """Find proof delimiter at depth zero, retaining nested and chained lets.

    This is a source citation scanner, not a general Lean parser. Exact pinned
    whole-file hashes bind its accepted language to the two reviewed modules.
    """
    require(1 <= start_line_1based <= len(raw_src.splitlines()), 'Invalid header line')
    offset = sum(len(x) for x in raw_src.splitlines(keepends=True)[:start_line_1based - 1])
    scan = strip_lean_comments(raw_src)[offset:]
    readable = strip_lean_comments(raw_src, mask_strings=False)[offset:]
    require(re.match(r'(?:private\s+)?theorem\s+\w+', scan) is not None, 'Not a theorem header')
    stack, pending_lets = [], 0
    pairs = {')': '(', ']': '[', '}': '{', '⟩': '⟨'}
    i = 0
    while i < len(scan):
        ch = scan[i]
        if ch in '([{⟨':
            stack.append(ch)
        elif ch in ')]}⟩':
            require(bool(stack) and stack.pop() == pairs[ch], 'Unbalanced header delimiter')
        elif not stack:
            if re.match(r'let\b', scan[i:]) and (i == 0 or not (scan[i-1].isalnum() or scan[i-1] == '_')):
                pending_lets += 1
                i += 3
                continue
            if scan.startswith(':=', i):
                if pending_lets:
                    pending_lets -= 1
                    i += 2
                    continue
                return re.sub(r'\s+', ' ', readable[:i]).strip()
            if ch == '|' and not scan[scan.rfind('\n', 0, i) + 1:i].strip():
                require(pending_lets == 0, 'Unfinished let before equation proof')
                return re.sub(r'\s+', ' ', readable[:i]).strip()
            if i and ch == '\n' and re.match(r'\n(?:theorem|def|end|namespace)\b', scan[i:]):
                break
        i += 1
    raise RuntimeError('Missing outer proof delimiter')


def parse_paper_audit_table(text: str) -> dict:
    if re.search(r'^## ', text, re.M):
        section = re.search(r'^## 8\. [^\n]+\n(.*?)(?=^## |\Z)', text, re.M | re.S)
        require(section is not None, 'Missing section 8')
        text = section.group(1)
    rows = {}
    for line in text.splitlines():
        if not re.match(r'^\|\s*`E\d+\.\d+`', line):
            continue
        cells = [x.strip() for x in line.strip().strip('|').split('|')]
        require(len(cells) == 6, 'Audit row must have exactly six columns')
        cid = cells[0].strip('`')
        require(cid not in rows, f'Duplicate ID {cid} in audit table')
        match = re.fullmatch(r'`([^`]+)`<br>\[([^\]]+)\]\(([^)]+)#L(\d+)\)', cells[1])
        require(match is not None, f'Malformed theorem/link cell: {cid}')
        full_name, label, href, line_no = match.groups()
        require(all(cells[i] for i in (3, 4, 5)), f'Empty audit semantics: {cid}')
        rows[cid] = dict(full_name=full_name, label=label, href=href,
                         line=int(line_no), axioms=cells[2].strip('`'))
    return rows


def verify_markdown_links(path: Path) -> int:
    require(path.is_file(), f'Missing Markdown: {path}')
    text = path.read_text(encoding='utf-8')
    text = re.sub(r'```.*?```', '', text, flags=re.S)
    destinations = re.findall(r'!?\[[^\]\n]*\]\(\s*(<[^>]+>|[^\s)]+)(?:\s+"[^"]*")?\s*\)', text)
    destinations += re.findall(r'^\s*\[[^\]]+\]:\s*(<[^>]+>|\S+)', text, re.M)
    count = 0
    for dest in destinations:
        parts = urlsplit(dest.strip('<>'))
        if parts.scheme or parts.netloc:
            continue
        target = (path.parent / unquote(parts.path)).resolve() if parts.path else path.resolve()
        require(target.is_relative_to(REPO_ROOT), f'Link outside repository: {dest}')
        require(target.is_file(), f'Broken relative link in {path.name}: {dest}')
        if parts.fragment:
            frag = unquote(parts.fragment)
            m_single = re.fullmatch(r'L(\d+)', frag)
            m_range = re.fullmatch(r'L(\d+)-L(\d+)', frag)
            if m_single:
                line_n = int(m_single.group(1))
                line_count = len(target.read_text().splitlines())
                require(1 <= line_n <= line_count, f'Bad line link: {dest}')
            elif m_range:
                start_n, end_n = int(m_range.group(1)), int(m_range.group(2))
                line_count = len(target.read_text().splitlines())
                require(1 <= start_n <= end_n <= line_count, f'Bad line range link: {dest}')
            elif re.match(r'^L(?:\d|-|$)', frag) or re.search(r'-L(?:\d|-|$)', frag):
                require(False, f'Malformed line fragment: {dest}')
        count += 1
    return count


def _leading_columns(line: str, start_col: int = 0) -> tuple[int, str]:
    col = start_col
    i = 0
    while i < len(line):
        ch = line[i]
        if ch == ' ':
            col += 1
            i += 1
        elif ch == '\t':
            col = (col // 4 + 1) * 4
            i += 1
        else:
            break
    return col - start_col, line[i:]


def _consume_columns(line: str, req: int, start_col: int = 0) -> tuple[bool, str, int]:
    col = start_col
    target = start_col + req
    i = 0
    while i < len(line) and col < target:
        ch = line[i]
        if ch == ' ':
            col += 1
            i += 1
        elif ch == '\t':
            next_col = (col // 4 + 1) * 4
            if next_col > target:
                return True, (' ' * (next_col - target)) + line[i + 1:], target
            col = next_col
            i += 1
        else:
            return False, line, start_col
    return col >= target, line[i:], target


def _consume_one_bq(line: str, start_col: int = 0) -> tuple[bool, str, int]:
    rel_col, after = _leading_columns(line, start_col)
    if rel_col <= 3 and after.startswith('>'):
        gt_col = start_col + rel_col + 1
        after_gt = after[1:]
        if after_gt.startswith(' '):
            return True, after_gt[1:], gt_col + 1
        if after_gt.startswith('\t'):
            next_stop = (gt_col // 4 + 1) * 4
            rem = max(0, next_stop - gt_col - 1)
            return True, (' ' * rem) + after_gt[1:], gt_col + 1
        return True, after_gt, gt_col
    return False, line, start_col


def _consume_one_list(line: str, start_col: int = 0) -> tuple[bool, int, str, int]:
    rel_col, after = _leading_columns(line, start_col)
    if rel_col > 3:
        return False, 0, line, start_col
    m = re.match(r'^([-+*]|[0-9]{1,9}[.)])([ \t]+|$)', after)
    if not m:
        return False, 0, line, start_col
    marker = m.group(1)
    sep = m.group(2)
    rest = after[m.end():]
    marker_end_abs = start_col + rel_col + len(marker)
    if not sep or not rest:
        req = rel_col + len(marker) + 1
        return True, req, rest, start_col + req
    c = marker_end_abs
    for ch in sep:
        c = (c // 4 + 1) * 4 if ch == '\t' else c + 1
    sep_cols = c - marker_end_abs
    if sep_cols >= 5:
        req = rel_col + len(marker) + 1
        return True, req, (' ' * (sep_cols - 1)) + rest, start_col + req
    req = c - start_col
    return True, req, rest, c


ASCII_PUNCT = frozenset('!"#$%&\'()*+,-./:;<=>?@[\\]^_`{|}~')
HTML_BLOCK_TYPE1_OPEN = re.compile(r'^<(?:pre|script|style|textarea)(?:[\s>]|$)', re.I)
HTML_BLOCK_TYPE1_CLOSE = re.compile(r'</(?:pre|script|style|textarea)>', re.I)
HTML_BLOCK_TYPE6_OPEN = re.compile(
    r'^</?(?:address|article|aside|base|basefont|blockquote|body|caption|center|col|colgroup|'
    r'dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|frame|frameset|'
    r'h[1-6]|head|header|hr|html|iframe|legend|li|link|main|menu|menuitem|nav|noframes|ol|'
    r'optgroup|option|p|param|search|section|summary|table|tbody|td|tfoot|th|thead|title|tr|track|ul)'
    r'(?:[\s/>]|$)',
    re.I,
)
HTML_BLOCK_TYPE7_OPEN = re.compile(
    r'^<(?:[A-Za-z][A-Za-z0-9-]*(?:\s+[A-Za-z_:][A-Za-z0-9_.:-]*(?:\s*=\s*(?:[^\s"\'=<>`]+|\'[^\']*\'|"[^"]*"))?)*\s*/?|'
    r'/[A-Za-z][A-Za-z0-9-]*\s*)>[ \t]*$'
)
INLINE_HTML_TAG = re.compile(
    r'<(?:[A-Za-z][A-Za-z0-9-]*(?:\s+[A-Za-z_:][A-Za-z0-9_.:-]*(?:\s*=\s*(?:[^\s"\'=<>`]+|\'[^\']*\'|"[^"]*"))?)*\s*/?|'
    r'/[A-Za-z][A-Za-z0-9-]*\s*|\?[\s\S]*?\?|![A-Za-z][^>]*|!\[CDATA\[[\s\S]*?\]\]|[A-Za-z][A-Za-z0-9+.-]{1,31}:[^\s<>]*)>'
)


def _scan_inline(text: str) -> tuple[str, str, list[tuple[int, int]], bool]:
    out: list[str] = []
    spans: list[tuple[int, int]] = []
    out_len = 0
    i = 0
    n = len(text)
    while i < n:
        if text[i] == '\\' and i + 1 < n and text[i + 1] in ASCII_PUNCT:
            chunk = text[i:i + 2]
            out.append(chunk)
            out_len += 2
            i += 2
            continue
        if text[i] == '`':
            j = i
            while j < n and text[j] == '`':
                j += 1
            ticks = text[i:j]
            k = j
            close = -1
            while k < n:
                pos = text.find(ticks, k)
                if pos == -1:
                    break
                end_pos = pos + len(ticks)
                if (pos == 0 or text[pos - 1] != '`') and (end_pos == n or text[end_pos] != '`'):
                    close = end_pos
                    break
                k = pos + 1
            if close != -1:
                chunk = text[i:close]
                out.append(chunk)
                spans.append((out_len, out_len + len(chunk)))
                out_len += len(chunk)
                i = close
                continue
            out.append(ticks)
            out_len += len(ticks)
            i = j
            continue
        if text.startswith('<!--', i):
            end = text.find('-->', i + 4)
            if end == -1:
                prose_vis = ''.join(out)
                # Preserve the unmatched tail in visible text so conflicting digests after
                # an unmatched inline '<!--' remain visible to hex64_pat even if a later
                # paragraph contains '-->', while excluding the tail from receipt prose.
                return prose_vis, prose_vis + text[i:], spans, True
            # Replace comment with a non-empty boundary sentinel so deleting a comment
            # can never splice adjacent tokens into a valid Markdown link or hex digest.
            out.append('\x00')
            out_len += 1
            i = end + 3
            continue
        if text[i] == '<':
            m_tag = INLINE_HTML_TAG.match(text, i)
            if m_tag:
                chunk = m_tag.group(0)
                out.append(chunk)
                spans.append((out_len, out_len + len(chunk)))
                out_len += len(chunk)
                i = m_tag.end()
                continue
        out.append(text[i])
        out_len += 1
        i += 1
    vis = ''.join(out)
    return vis, vis, spans, False


def _is_unescaped_link_start(text: str, pos: int) -> bool:
    bs = 0
    k = pos - 1
    while k >= 0 and text[k] == '\\':
        bs += 1
        k -= 1
    if bs % 2 == 1:
        return False
    if pos > 0 and text[pos - 1] == '!':
        bs_bang = 0
        k = pos - 2
        while k >= 0 and text[k] == '\\':
            bs_bang += 1
            k -= 1
        if bs_bang % 2 == 0:
            return False
    return True


THEMATIC_BREAK_RE = re.compile(r'^(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$')


def _is_thematic_break(stripped: str) -> bool:
    return THEMATIC_BREAK_RE.fullmatch(stripped) is not None


def _list_marker_can_interrupt(stripped: str) -> bool:
    if re.match(r'^[-+*][ \t]+\S', stripped):
        return True
    m = re.match(r'^([0-9]{1,9})[.)][ \t]+\S', stripped)
    return m is not None and int(m.group(1)) == 1


def _match_one_link_ref_def(text: str, pos: int) -> int:
    """CommonMark §4.7 link reference definition starting at pos; returns end index or -1."""
    n = len(text)
    i = pos
    spaces = 0
    while i < n and text[i] == ' ' and spaces < 3:
        i += 1
        spaces += 1
    if i >= n or text[i] != '[':
        return -1
    i += 1
    label_start = i
    label_chars = 0
    has_non_ws = False
    while i < n and label_chars <= 999:
        ch = text[i]
        if ch == '\\' and i + 1 < n and text[i + 1] in ASCII_PUNCT:
            has_non_ws = True
            i += 2
            label_chars += 2
            continue
        if ch == '[':
            return -1
        if ch == ']':
            break
        if ch not in (' ', '\t', '\n'):
            has_non_ws = True
        i += 1
        label_chars += 1
    if i >= n or text[i] != ']' or i == label_start or not has_non_ws or label_chars > 999:
        return -1
    i += 1
    if i >= n or text[i] != ':':
        return -1
    i += 1
    # Optional whitespace including at most one newline
    while i < n and text[i] in (' ', '\t'):
        i += 1
    if i < n and text[i] == '\n':
        i += 1
        while i < n and text[i] in (' ', '\t'):
            i += 1
    if i >= n:
        return -1
    # Link destination (CommonMark §2.4: backslash escapes only ASCII_PUNCT, never space/newline)
    if text[i] == '<':
        i += 1
        while i < n and text[i] != '>':
            if text[i] in ('<', '\n'):
                return -1
            if text[i] == '\\' and i + 1 < n and text[i + 1] in ASCII_PUNCT:
                i += 2
                continue
            i += 1
        if i >= n or text[i] != '>':
            return -1
        i += 1
    else:
        dest_start = i
        parens = 0
        while i < n:
            ch = text[i]
            if ord(ch) <= 0x20 or ord(ch) == 0x7F:
                break
            if ch == '\\' and i + 1 < n and text[i + 1] in ASCII_PUNCT:
                i += 2
                continue
            if ch == '(':
                parens += 1
                if parens > 32:
                    return -1
            elif ch == ')':
                if parens == 0:
                    return -1
                parens -= 1
            i += 1
        if i == dest_start or parens != 0:
            return -1
    after_dest = i
    # Check whether end of line immediately follows destination (valid def without title)
    ws_i = after_dest
    while ws_i < n and text[ws_i] in (' ', '\t'):
        ws_i += 1
    dest_only_end = -1
    if ws_i == n:
        dest_only_end = n
    elif text[ws_i] == '\n':
        dest_only_end = ws_i + 1
    # Try optional title if separated by spaces/tabs (possibly with one newline)
    t_i = after_dest
    saw_sep = False
    while t_i < n and text[t_i] in (' ', '\t'):
        t_i += 1
        saw_sep = True
    if t_i < n and text[t_i] == '\n':
        t_i += 1
        saw_sep = True
        while t_i < n and text[t_i] in (' ', '\t'):
            t_i += 1
    if saw_sep and t_i < n and text[t_i] in ('"', "'", '('):
        opener = text[t_i]
        closer = ')' if opener == '(' else opener
        j = t_i + 1
        ok_title = False
        while j < n:
            ch = text[j]
            if ch == '\\' and j + 1 < n and text[j + 1] in ASCII_PUNCT:
                j += 2
                continue
            if opener == '(' and ch == '(':
                break
            if ch == closer:
                j += 1
                ok_title = True
                break
            if ch == '\n' and j + 1 < n and text[j + 1] == '\n':
                break
            j += 1
        if ok_title:
            while j < n and text[j] in (' ', '\t'):
                j += 1
            if j == n:
                return n
            if text[j] == '\n':
                return j + 1
    return dest_only_end


def _strip_link_ref_defs(raw_para: str) -> str:
    pos = 0
    while pos < len(raw_para):
        nxt = _match_one_link_ref_def(raw_para, pos)
        if nxt == -1:
            break
        pos = nxt
    return raw_para[pos:]


def _starts_paragraph_interrupt(rest: str, start_col: int) -> bool:
    col, stripped = _leading_columns(rest, start_col)
    if col > 3 or not stripped:
        return False
    if stripped.startswith('>'):
        return True
    if stripped.startswith('<!--') or HTML_BLOCK_TYPE1_OPEN.match(stripped) or stripped.startswith('<?'):
        return True
    if re.match(r'^<![A-Za-z]', stripped) or stripped.startswith('<![CDATA[') or HTML_BLOCK_TYPE6_OPEN.match(stripped):
        return True
    if re.match(r'^(`{3,})[^`]*$', stripped) or re.match(r'^(~{3,})', stripped):
        return True
    if re.match(r'^#{1,6}(?:[ \t]+|$)', stripped):
        return True
    if _is_thematic_break(stripped):
        return True
    if _list_marker_can_interrupt(stripped):
        return True
    return False


def extract_visible_section_0(markdown_text: str) -> tuple[list[tuple[str, list[tuple[int, int]]]], str]:
    lines = markdown_text.splitlines()
    s0_all_lines: list[str] = []
    s0_prose_blocks: list[tuple[str, list[tuple[int, int]]]] = []
    in_s0 = False
    found_s0 = 0
    # Phase-1 Type 2 HTML comment block (started by '<!--' at start of line, indent <= 3)
    in_type2_comment = False
    # Raw HTML comment state from an unmatched inline '<!--' in prose/heading:
    # tracked for EOF validation without suppressing Phase-1 block boundaries.
    raw_unclosed_comment = False
    html_block_type = 0
    html_block_depth = 0
    fence_char = ''
    fence_len = 0
    fence_depth = 0
    containers: list[tuple[str, int]] = []
    para_lines: list[str] = []
    para_can_be_setext = False

    def close_raw_comment_if_present(text: str) -> None:
        nonlocal raw_unclosed_comment
        if raw_unclosed_comment and '-->' in text:
            raw_unclosed_comment = False

    def flush_para() -> None:
        nonlocal raw_unclosed_comment, para_lines, para_can_be_setext
        if not para_lines:
            return
        raw_para = '\n'.join(para_lines)
        para_lines = []
        para_can_be_setext = False
        rem_para = _strip_link_ref_defs(raw_para)
        if not rem_para.strip():
            return
        prose_vis, full_vis, spans, unclosed = _scan_inline(rem_para)
        if unclosed:
            raw_unclosed_comment = True
        else:
            close_raw_comment_if_present(full_vis)
        if in_s0 and full_vis.strip():
            s0_all_lines.append(full_vis)
        if in_s0 and prose_vis.strip():
            s0_prose_blocks.append((prose_vis, spans))

    for raw_line in lines:
        if in_type2_comment:
            end_pos = raw_line.find('-->')
            if end_pos != -1:
                in_type2_comment = False
                raw_unclosed_comment = False
                if in_s0:
                    s0_all_lines.append(raw_line[end_pos + 3:])
            continue

        # Match active containers up to active leaf block depth or all open containers.
        if fence_char:
            max_match = fence_depth
        elif html_block_type:
            max_match = html_block_depth
        else:
            max_match = len(containers)
        rest = raw_line
        cur_col = 0
        matched = 0
        for kind, req in containers[:max_match]:
            if kind == 'bq':
                ok, rest, cur_col = _consume_one_bq(rest, cur_col)
                if not ok:
                    break
                matched += 1
            else:
                if not rest.strip():
                    matched += 1
                    rest = ''
                    cur_col += req
                else:
                    ok, rest, cur_col = _consume_columns(rest, req, cur_col)
                    if not ok:
                        break
                    matched += 1

        if html_block_type:
            if matched < html_block_depth:
                html_block_type, html_block_depth = 0, 0
                containers = containers[:matched]
            elif html_block_type in (6, 7) and not rest.strip():
                html_block_type, html_block_depth = 0, 0
                containers = containers[:matched]
                continue
            else:
                close_raw_comment_if_present(rest)
                if in_s0:
                    s0_all_lines.append(rest)
                if (
                    (html_block_type == 1 and HTML_BLOCK_TYPE1_CLOSE.search(rest))
                    or (html_block_type == 3 and '?>' in rest)
                    or (html_block_type == 4 and '>' in rest)
                    or (html_block_type == 5 and ']]>' in rest)
                ):
                    html_block_type, html_block_depth = 0, 0
                continue

        if fence_char:
            if matched < fence_depth:
                fence_char, fence_len, fence_depth = '', 0, 0
                containers = containers[:matched]
            else:
                col, stripped = _leading_columns(rest, cur_col)
                if col <= 3 and re.fullmatch(rf'{re.escape(fence_char)}{{{fence_len},}}[ \t]*', stripped):
                    fence_char, fence_len, fence_depth = '', 0, 0
                if in_s0:
                    s0_all_lines.append(rest)
                continue

        if not rest.strip():
            flush_para()
            containers = containers[:matched]
            continue

        if matched < len(containers):
            # CommonMark lazy continuation: an open paragraph inside a blockquote/list
            # continues across lines lacking container markers unless interrupted by a block.
            if para_lines and not _starts_paragraph_interrupt(rest, cur_col):
                para_lines.append(rest)
                continue
            flush_para()
            containers = containers[:matched]

        # CommonMark §4.3: eligible Setext heading underlines take precedence over thematic breaks
        # and list items (including a single '-' underline), unless the paragraph consists solely
        # of link reference definitions.
        pre_col, pre_stripped = _leading_columns(rest, cur_col)
        if not containers and para_lines and para_can_be_setext and pre_col <= 3 and re.fullmatch(r'(?:=+|-+)[ \t]*', pre_stripped):
            raw_title = _strip_link_ref_defs('\n'.join(para_lines))
            if raw_title.strip():
                para_lines = []
                para_can_be_setext = False
                _, full_title, _, unclosed = _scan_inline(raw_title)
                if unclosed:
                    raw_unclosed_comment = True
                else:
                    close_raw_comment_if_present(full_title)
                level = 1 if pre_stripped.startswith('=') else 2
                title = ' '.join(full_title.split())
                if level == 2 and title.startswith('0.'):
                    found_s0 += 1
                    in_s0 = True
                    s0_all_lines.append(title)
                elif in_s0 and level <= 2:
                    in_s0 = False
                continue
            para_lines = []
            para_can_be_setext = False

        # Open any new containers (blockquotes / list items) on this line.
        # CommonMark §4.1: thematic breaks ('- - -', '* * *', etc.) take precedence over list items.
        consumed_thematic = False
        while True:
            ok_bq, after_bq, next_col = _consume_one_bq(rest, cur_col)
            if ok_bq:
                flush_para()
                containers.append(('bq', 0))
                rest, cur_col = after_bq, next_col
                continue
            c_col, c_stripped = _leading_columns(rest, cur_col)
            if c_col <= 3 and _is_thematic_break(c_stripped):
                flush_para()
                if in_s0:
                    s0_all_lines.append(rest)
                consumed_thematic = True
                break
            ok_list, req_indent, after_list, next_col = _consume_one_list(rest, cur_col)
            if ok_list:
                if not para_lines or _list_marker_can_interrupt(c_stripped):
                    flush_para()
                    containers.append(('list', req_indent))
                    rest, cur_col = after_list, next_col
                    continue
            break

        if consumed_thematic:
            continue

        if not rest.strip():
            continue

        indent_cols, stripped = _leading_columns(rest, cur_col)

        # Indented code block (only when not continuing an open paragraph).
        if not para_lines and indent_cols >= 4:
            if in_s0:
                s0_all_lines.append(rest)
            continue

        if indent_cols <= 3:
            # CommonMark §4.6 HTML blocks (Types 1–7): Markdown links are not parsed inside them.
            if stripped.startswith('<!--'):
                flush_para()
                end_pos = stripped.find('-->')
                if end_pos == -1:
                    in_type2_comment = True
                else:
                    raw_unclosed_comment = False
                    if in_s0:
                        s0_all_lines.append(stripped[end_pos + 3:])
                continue
            new_html_type = 0
            if HTML_BLOCK_TYPE1_OPEN.match(stripped):
                new_html_type = 1
            elif stripped.startswith('<?'):
                new_html_type = 3
            elif re.match(r'^<![A-Za-z]', stripped):
                new_html_type = 4
            elif stripped.startswith('<![CDATA['):
                new_html_type = 5
            elif HTML_BLOCK_TYPE6_OPEN.match(stripped):
                new_html_type = 6
            elif not para_lines and HTML_BLOCK_TYPE7_OPEN.match(stripped):
                new_html_type = 7
            if new_html_type:
                flush_para()
                close_raw_comment_if_present(rest)
                if in_s0:
                    s0_all_lines.append(rest)
                closes_same_line = (
                    (new_html_type == 1 and HTML_BLOCK_TYPE1_CLOSE.search(stripped) is not None)
                    or (new_html_type == 3 and '?>' in stripped)
                    or (new_html_type == 4 and '>' in stripped)
                    or (new_html_type == 5 and ']]>' in stripped)
                )
                if not closes_same_line:
                    html_block_type, html_block_depth = new_html_type, len(containers)
                continue

            m_bt = re.match(r'^(`{3,})[^`]*$', stripped)
            m_tl = re.match(r'^(~{3,})', stripped)
            m_fence = m_bt or m_tl
            if m_fence:
                flush_para()
                fence_char, fence_len, fence_depth = m_fence.group(1)[0], len(m_fence.group(1)), len(containers)
                if in_s0:
                    s0_all_lines.append(rest)
                continue

            m_atx = re.match(r'^(#{1,6})(?:[ \t]+(.*)|[ \t]*$)', stripped)
            if m_atx:
                flush_para()
                _, vis_head, _, unclosed = _scan_inline(stripped)
                if unclosed:
                    raw_unclosed_comment = True
                else:
                    close_raw_comment_if_present(vis_head)
                if not containers:
                    level = len(m_atx.group(1))
                    m_vh = re.match(r'^#{1,6}(?:[ \t]+(.*)|[ \t]*$)', vis_head.strip())
                    title = (m_vh.group(1) or '').strip() if m_vh else ''
                    if level == 2 and title.startswith('0.'):
                        found_s0 += 1
                        in_s0 = True
                        s0_all_lines.append(vis_head)
                    elif in_s0 and level <= 2:
                        in_s0 = False
                    elif in_s0:
                        s0_all_lines.append(vis_head)
                elif in_s0:
                    s0_all_lines.append(vis_head)
                continue

        if not para_lines:
            para_can_be_setext = (len(containers) == 0)
        para_lines.append(rest)

    flush_para()
    require(not in_type2_comment and not raw_unclosed_comment, 'Unclosed HTML comment in manuscript')
    require(found_s0 == 1, 'Paper §0 section missing or duplicated')
    return s0_prose_blocks, '\n'.join(s0_all_lines)


def verify() -> dict:
    require(sha256_file(RECEIPT_PATH) == RECEIPT_SHA256, 'Receipt SHA-256 mismatch')
    receipt = json.loads(RECEIPT_PATH.read_text())
    require(receipt['status'] == 'passed', 'Receipt status')
    for flag in ('python_optimize', 'frozen_paths_checked_untouched', 'tampers_checked'):
        require(receipt.get(flag) is True, 'Receipt flag: ' + flag)
    require(receipt.get('schema_version') == 4 and receipt.get('package') == 'EvolutionaryWay'
            and receipt.get('row') == 'ES1', 'Receipt identity/schema')
    require(receipt.get('toolchain') == 'leanprover/lean4:v4.30.0-rc2', 'Receipt toolchain')
    require((receipt['total_public_theorems'], receipt['total_authored_theorems']) == (39, 45), 'Receipt theorem counts')
    require(isinstance(receipt.get('declaration_count_convention'), str) and bool(receipt['declaration_count_convention']),
            'Declaration count convention')
    require(receipt['total_source_associated_env_constants'] == 128, 'Source-associated env constant count')
    require(receipt['total_env_non_helper_constants'] == 202, 'Environment non-helper constant count')
    sources = {}
    for module, public, authored, axioms in (
        ('EvolutionaryWayCore', 28, 34, []), ('EvolutionaryWayDynamics', 11, 11, STANDARD_AXIOMS)):
        entry = receipt['modules'][module]
        require(entry['file'] == f'evolutionary-way/{module}.lean', 'Receipt source path')
        path = REPO_ROOT / LEAN_REL / (module + '.lean')
        require(sha256_file(path) == entry['sha256'], f'Live source SHA-256 mismatch: {module}')
        require(entry['authored_union_axioms'] == axioms, 'Module axioms')
        require((entry['public_theorem_count'], entry['authored_theorem_count']) == (public, authored), 'Module theorem counts')
        require(len(entry['authored_theorems']) == authored, 'Authored inventory count')
        require(all(a == axioms for a in entry['authored_theorems'].values()), 'Theorem axiom inventory')
        raw = path.read_text()
        clean = strip_lean_comments(raw)
        require(FORBIDDEN.search(clean) is None, f'Forbidden Lean token: {module}')
        require(len(re.findall(r'^theorem\s+', clean, re.M)) == public, 'Live public inventory')
        require(len(re.findall(r'^(?:private\s+)?theorem\s+', clean, re.M)) == authored, 'Live authored inventory')
        sources[module] = (raw, clean)
    manifest = json.loads(CITATIONS_PATH.read_text())
    require(manifest.get('receipt_file') == RECEIPT_REL and manifest.get('receipt_sha256') == RECEIPT_SHA256, 'Manifest receipt mismatch')
    anchors = manifest['anchors']
    ids = [a['id'] for a in anchors]
    require(len(ids) == len(set(ids)), 'Duplicate ID in manifest')
    require(set(ids) == set(EXPECTED_IDS), 'Exact 36 anchor IDs required')
    names = [a['full_name'] for a in anchors]
    require(len(names) == len(set(names)), 'Duplicate theorem in manifest')
    paper_text = PAPER_PATH.read_text()
    s0_prose_blocks, s0_visible = extract_visible_section_0(paper_text)
    receipt_pat = re.compile(
        r'\[既有机检收据\]\(\.\./\.\./' + re.escape(RECEIPT_REL) + r'\)，文件 SHA-256 为 `([^`\n]+)`'
    )
    s0_matches = [
        m.group(1)
        for prose_block, code_spans in s0_prose_blocks
        for m in receipt_pat.finditer(prose_block)
        if not any(a <= m.start() < b for a, b in code_spans)
        and _is_unescaped_link_start(prose_block, m.start())
    ]
    require(len(s0_matches) == 1 and s0_matches[0] == RECEIPT_SHA256, 'Paper §0 receipt SHA-256 mismatch')
    hex64_pat = re.compile(r'(?<![0-9A-Fa-f])[0-9A-Fa-f]{64}(?![0-9A-Fa-f])')
    require(hex64_pat.findall(s0_visible) == [RECEIPT_SHA256],
            'Unexpected or conflicting SHA-256 digest in Paper §0')
    rows = parse_paper_audit_table(paper_text)
    require(set(rows) == set(ids), 'Section 8 and manifest must match 1-to-1')
    zero, std3 = 0, 0
    for a in anchors:
        cid = a['id']
        module = 'EvolutionaryWayDynamics' if cid in DYNAMICS_IDS else 'EvolutionaryWayCore'
        namespace = 'EvolutionaryWayDynamics' if cid in DYNAMICS_IDS else 'EvolutionaryWay'
        full_name = namespace + '.' + EXPECTED_NAMES[cid]
        file = LEAN_REL + '/' + module + '.lean'
        axioms = STANDARD_AXIOMS if cid in DYNAMICS_IDS else []
        require(a['module'] == module and a['full_name'] == full_name and a['kind'] == 'theorem', f'Anchor identity: {cid}')
        require(a['file'] == file, f'Citation file mismatch: {cid}')
        require((REPO_ROOT / a['file']).is_file(), f'Missing citation source: {cid}')
        require(a['receipt_file'] == RECEIPT_REL and a['receipt_sha256'] == RECEIPT_SHA256, f'Anchor receipt: {cid}')
        require(a['axioms'] == axioms == receipt['modules'][module]['authored_theorems'].get(full_name), f'Exact axioms: {cid}')
        raw, clean = sources[module]
        matches = list(re.finditer(r'^theorem\s+' + re.escape(EXPECTED_NAMES[cid]) + r'\b', clean, re.M))
        require(len(matches) == 1, f'Unique declaration: {cid}')
        line_no = clean.count('\n', 0, matches[0].start()) + 1
        require(type(a['line']) is int and a['line'] == line_no, f'Exact source line: {cid}')
        require(a['header_signature'] == extract_complete_header_signature(raw, line_no), f'Complete header signature: {cid}')
        row = rows[cid]
        require(row['full_name'] == full_name and row['line'] == line_no, f'Audit name/line: {cid}')
        require(row['label'] == f'{module}.lean:L{line_no}', f'Audit displayed line: {cid}')
        require(row['href'] == '../../' + file, f'Audit link: {cid}')
        require(row['axioms'] == ('Std 3' if axioms else '[]'), f'Audit axioms: {cid}')
        std3 += bool(axioms)
        zero += not bool(axioms)
    require((zero, std3) == (25, 11), '25 zero + 11 Std 3 required')
    markdown = sorted(HERE.glob('*.md')) + sorted((HERE / 'companion').glob('*.md'))
    require((HERE / 'README.md').is_file() and (HERE / 'companion/REFEREE-AUDIT-LOG.md').is_file(), 'Required manuscript files')
    links = sum(verify_markdown_links(path) for path in markdown)
    bare = sum(isinstance(n, ast.Assert) for path in (HERE / 'verify_citations.py', HERE / 'test_verify_citations.py')
               for n in ast.walk(ast.parse(path.read_text())))
    require(bare == 0, 'Bare Python assertion found')
    return dict(status='passed', python_optimize=bool(sys.flags.optimize), citations_verified=36,
                verified_anchors=36, zero_axiom_anchors=zero, mathlib_std3_anchors=std3,
                receipt_sha256=RECEIPT_SHA256, source_sha256={m: receipt['modules'][m]['sha256'] for m in sources},
                bare_asserts=bare, markdown_files_checked=len(markdown), relative_links_checked=links)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--strict-lines', action='store_true')
    mode.add_argument('--gate', action='store_true', help='Same exact checks, collection-compatible JSON')
    parser.parse_args(argv)
    try:
        result = verify()
    except (RuntimeError, OSError, ValueError, KeyError, TypeError) as exc:
        print(json.dumps(dict(status='failed', error=str(exc))), file=sys.stderr)
        return 1
    print(json.dumps(result, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == '__main__':
    sys.exit(main())
