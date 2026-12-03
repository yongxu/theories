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


def _strip_comments_line(line: str, in_comment: bool) -> tuple[str, list[tuple[int, int]], bool]:
    out: list[str] = []
    spans: list[tuple[int, int]] = []
    i = 0
    n = len(line)
    while i < n:
        if in_comment:
            end = line.find('-->', i)
            if end == -1:
                return ''.join(out), spans, True
            i = end + 3
            in_comment = False
            continue
        if line[i] == '\\' and i + 1 < n:
            out.append(line[i:i + 2])
            i += 2
            continue
        if line[i] == '`':
            j = i
            while j < n and line[j] == '`':
                j += 1
            ticks = line[i:j]
            k = j
            close = -1
            while k < n:
                pos = line.find(ticks, k)
                if pos == -1:
                    break
                end_pos = pos + len(ticks)
                if (pos == 0 or line[pos - 1] != '`') and (end_pos == n or line[end_pos] != '`'):
                    close = end_pos
                    break
                k = pos + 1
            if close != -1:
                start_out = sum(len(s) for s in out)
                chunk = line[i:close]
                out.append(chunk)
                spans.append((start_out, start_out + len(chunk)))
                i = close
                continue
            out.append(ticks)
            i = j
            continue
        if line.startswith('<!--', i):
            in_comment = True
            i += 4
            continue
        out.append(line[i])
        i += 1
    return ''.join(out), spans, in_comment


def extract_visible_section_0(markdown_text: str) -> tuple[list[tuple[str, list[tuple[int, int]]]], str]:
    lines = markdown_text.splitlines()
    s0_all_lines: list[str] = []
    s0_prose_lines: list[tuple[str, list[tuple[int, int]]]] = []
    in_s0 = False
    found_s0 = 0
    in_comment = False
    fence_char = ''
    fence_len = 0
    in_para = False
    in_block_container = False
    prev_can_be_setext = False
    para_lines: list[str] = []
    para_all_start = 0
    para_prose_start = 0
    for line in lines:
        if fence_char:
            if re.match(rf'^ {{0,3}}{re.escape(fence_char)}{{{fence_len},}}[ \t]*$', line):
                fence_char, fence_len = '', 0
            if in_s0:
                s0_all_lines.append(line)
            in_para = False
            in_block_container = False
            prev_can_be_setext = False
            continue
        if not in_comment:
            if not in_para and re.match(r'^(?: {4}|\t)', line):
                if in_s0:
                    s0_all_lines.append(line)
                prev_can_be_setext = False
                continue
            m_bt = re.match(r'^ {0,3}(`{3,})[^`]*$', line)
            m_tl = re.match(r'^ {0,3}(~{3,})', line)
            m_fence = m_bt or m_tl
            if m_fence:
                fence_char, fence_len = m_fence.group(1)[0], len(m_fence.group(1))
                if in_s0:
                    s0_all_lines.append(line)
                in_para = False
                in_block_container = False
                prev_can_be_setext = False
                continue
        vis, spans, in_comment = _strip_comments_line(line, in_comment)
        if not vis.strip():
            in_para = False
            in_block_container = False
            prev_can_be_setext = False
            continue
        m_atx = re.match(r'^ {0,3}(#{1,6})(?:[ \t]+(.*)|[ \t]*$)', vis)
        if m_atx:
            in_para = False
            in_block_container = False
            prev_can_be_setext = False
            level = len(m_atx.group(1))
            title = (m_atx.group(2) or '').strip()
            if level == 2 and title.startswith('0.'):
                found_s0 += 1
                in_s0 = True
                s0_all_lines.append(vis)
            elif in_s0 and level <= 2:
                in_s0 = False
            elif in_s0:
                s0_all_lines.append(vis)
            continue
        if prev_can_be_setext and re.match(r'^ {0,3}(?:=+|-+)[ \t]*$', vis):
            level = 1 if vis.lstrip().startswith('=') else 2
            title = ' '.join(para_lines).strip()
            if level == 2 and title.startswith('0.'):
                found_s0 += 1
                in_s0 = True
                s0_all_lines.append(title)
            elif in_s0 and level <= 2:
                del s0_all_lines[para_all_start:]
                del s0_prose_lines[para_prose_start:]
                in_s0 = False
            in_para = False
            in_block_container = False
            prev_can_be_setext = False
            continue
        if re.match(r'^ {0,3}(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$', vis):
            in_para = False
            in_block_container = False
            prev_can_be_setext = False
            if in_s0:
                s0_all_lines.append(vis)
            continue
        if re.match(r'^ {0,3}(?:>|(?:[-+*]|\d{1,9}[.)])(?:[ \t]|$))', vis):
            in_para = False
            in_block_container = True
            prev_can_be_setext = False
            if in_s0:
                s0_all_lines.append(vis)
                s0_prose_lines.append((vis, spans))
            continue
        if not in_para:
            para_all_start = len(s0_all_lines)
            para_prose_start = len(s0_prose_lines)
            para_lines = []
        in_para = True
        prev_can_be_setext = not in_block_container
        para_lines.append(vis.strip())
        if in_s0:
            s0_all_lines.append(vis)
            s0_prose_lines.append((vis, spans))
    require(not in_comment, 'Unclosed HTML comment in manuscript')
    require(found_s0 == 1, 'Paper §0 section missing or duplicated')
    return s0_prose_lines, '\n'.join(s0_all_lines)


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
    s0_prose_lines, s0_visible = extract_visible_section_0(paper_text)
    receipt_pat = re.compile(
        r'\[既有机检收据\]\(\.\./\.\./' + re.escape(RECEIPT_REL) + r'\)，文件 SHA-256 为 `([^`\n]+)`'
    )
    s0_matches = [
        m.group(1)
        for prose_line, code_spans in s0_prose_lines
        for m in receipt_pat.finditer(prose_line)
        if not any(a <= m.start() < b for a, b in code_spans)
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
