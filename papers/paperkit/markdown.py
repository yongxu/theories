"""Single-pass CommonMark + GFM §4.10 parser, canonical subset validator, and link verifier (`-B -O`-safe)."""
from __future__ import annotations

from html import unescape as html_unescape
from html.parser import HTMLParser
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import unicodedata
from urllib.parse import unquote

sys.dont_write_bytecode = True

from . import lean

DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[2]

_MD_ATX_RE = re.compile(r"^ {0,3}(#{1,6})(?:[ \t]+(.*?))?(?:[ \t]+#+)?[ \t]*$")
_MD_SETEXT_RE = re.compile(r"^ {0,3}(=+|-+)[ \t]*$")
_MD_THEMATIC_RE = re.compile(r"^ {0,3}(?:(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,})$")
_MD_LIST_RE = re.compile(r"^([ \t]*)((?:[-*+]|[0-9]{1,9}[.)]))([ \t]+|$)")
_MD_FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")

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
_AUTOLINK_RE = re.compile(
    r"<(?:[A-Za-z][A-Za-z0-9+.-]{1,31}:[^\s<>]*|[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*)>"
)
_PIPELESS_COLON_DELIM_RE = re.compile(r"^ {0,3}(?::+-+:?|-+:)[ \t]*$")
_CANONICAL_HTML_RE = re.compile(
    r"<!--|-->|<!\[|<\?|<![A-Z]|</?[A-Za-z][A-Za-z0-9-]*(?:[\s/>]|$)|<[A-Za-z][A-Za-z0-9+.-]*:",
)
_CANONICAL_REF_LINE_RE = re.compile(r"^ {0,3}\[[^\]\n]+\]:", re.M)
_DISALLOWED_UNICODE_WS = frozenset(
    "\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a"
    "\u200b\u2028\u2029\u202f\u205f\ufeff\u0085\x0b\x0c"
)

_NON_BOUNDARY_ABBREV_RE = re.compile(
    r"(?:et al\.|e\.g\.|i\.e\.|vs\.|cf\.|Dr\.|Prof\.|Fig\.|Eq\.|Sec\.|Ch\.|No\.|Vol\.|pp\.)$",
    re.IGNORECASE,
)


def _default_require(cond: bool, msg: str, prefix: str = "VERIFICATION FAILURE") -> None:
    if not cond:
        raise RuntimeError(f"{prefix}: {msg}")


def _split_source_lines(src: str) -> list[str]:
    return lean.split_source_lines(src)


def _expand_leading_tabs(line: str, col: int = 0) -> str:
    i, n = 0, len(line)
    out: list[str] = []
    c = col
    while i < n:
        ch = line[i]
        if ch == " ":
            out.append(" ")
            c += 1
            i += 1
        elif ch == "\t":
            tw = 4 - (c % 4)
            out.append(" " * tw)
            c += tw
            i += 1
        else:
            break
    return "".join(out) + line[i:]


def _leading_columns(line: str, col: int = 0) -> int:
    c = col
    for ch in line:
        if ch == " ":
            c += 1
        elif ch == "\t":
            c += 4 - (c % 4)
        else:
            break
    return c - col


def _strip_columns(line: str, cols: int, col: int = 0) -> tuple[str, int]:
    exp = _expand_leading_tabs(line, col)
    avail = 0
    n = len(exp)
    while avail < n and avail < cols and exp[avail] == " ":
        avail += 1
    return exp[avail:], col + avail


def _strip_bq_prefix(line: str, col: int = 0) -> tuple[str, int]:
    exp = _expand_leading_tabs(line, col)
    c = col
    i = 0
    n = len(exp)
    while i < n and (c - col) < 3 and exp[i] == " ":
        c += 1
        i += 1
    if i >= n or exp[i] != ">":
        return exp, col
    c += 1
    i += 1
    rest = _expand_leading_tabs(exp[i:], c)
    if rest.startswith(" "):
        rest = rest[1:]
        c += 1
    return rest, c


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
    bs = 0
    k = idx - 1
    while k >= 0 and text[k] == "\\":
        bs += 1
        k -= 1
    return (bs % 2) == 1


def _is_ascii_blank(line: str) -> bool:
    return line.strip(" \t") == ""


def _split_gfm_row(
    line: str,
    *,
    allow_no_pipe: bool = False,
    allow_empty_row: bool = False,
) -> list[str] | None:
    s = line.strip(" \t")
    if "|" not in s:
        if allow_no_pipe and s:
            return [s]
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
    if cells:
        return cells
    return [] if allow_empty_row else None


def _split_gfm_raw_cells(
    line: str,
    *,
    allow_no_pipe: bool = False,
    allow_empty_row: bool = False,
) -> list[str] | None:
    s = line.strip(" \t")
    if "|" not in s:
        if allow_no_pipe and s:
            return [s]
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
    if cells:
        return cells
    return [] if allow_empty_row else None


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
    if _leading_columns(lines[start]) > 3:
        return None
    first = lines[start].lstrip(" ")
    if not first.startswith("["):
        return None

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

    rest = lines[idx][pos:].lstrip(" \t")
    dest_line_idx = idx
    if not rest:
        if idx + 1 >= len(lines) or _is_ascii_blank(lines[idx + 1]):
            return None
        dest_line_idx = idx + 1
        rest = lines[dest_line_idx].lstrip(" \t")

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


def _extract_list_marker(line: str, col: int = 0) -> tuple[str, int, str, int] | None:
    exp = _expand_leading_tabs(line, col)
    lead = _leading_columns(exp)
    if lead > 3:
        return None
    lm = _MD_LIST_RE.match(exp)
    if lm is None:
        return None
    marker_rel_end = lead + len(lm.group(2))
    marker_abs_end = col + marker_rel_end
    after = lm.group(3)
    rest_after = exp[lm.end() :]
    if after and not _is_ascii_blank(rest_after):
        expanded_after = _expand_leading_tabs(after, marker_abs_end)
        pad = len(expanded_after)
        rel_pad = 1 if pad >= 5 else pad
        rel_content_col = marker_rel_end + rel_pad
        new_col = col + rel_content_col
        first_body = expanded_after[rel_pad:] + rest_after
    else:
        rel_content_col = marker_rel_end + 1
        new_col = col + rel_content_col
        first_body = ""
    return _list_marker_kind(lm.group(2)), rel_content_col, first_body, new_col


def _can_open_new_block(rem: str, *, tip_is_para: bool, interrupting_para: bool) -> bool:
    if _is_ascii_blank(rem):
        return False
    ind = _leading_columns(rem)
    if ind >= 4:
        return not tip_is_para
    if rem.lstrip(" ").startswith(">"):
        return True
    if _match_open_fence(rem) is not None:
        return True
    if _MD_ATX_RE.match(rem) or _MD_THEMATIC_RE.match(rem):
        return True
    if (
        _HTML_TYPE1_OPEN_RE.match(rem)
        or _HTML_TYPE2_OPEN_RE.match(rem)
        or _HTML_TYPE3_OPEN_RE.match(rem)
        or _HTML_TYPE4_OPEN_RE.match(rem)
        or _HTML_TYPE5_OPEN_RE.match(rem)
        or _HTML_TYPE6_OPEN_RE.match(rem)
    ):
        return True
    if not tip_is_para and _HTML_TYPE7_OPEN_RE.match(rem):
        return True
    lm = _MD_LIST_RE.match(rem)
    if lm is not None:
        if not interrupting_para:
            return True
        m_tok = lm.group(2)
        is_bullet = m_tok in ("-", "*", "+")
        is_ord_one = (not is_bullet) and int(m_tok[:-1]) == 1
        if (is_bullet or is_ord_one) and not _is_ascii_blank(rem[lm.end() :]):
            return True
    return False


def _strip_leading_ref_defs(
    para_entries: list[tuple[str, bool]],
    ref_defs: dict[str, str],
) -> list[tuple[str, bool]]:
    raw_lines = [t for t, _ in para_entries]
    pos = 0
    while pos < len(para_entries) and not para_entries[pos][1]:
        parsed = _try_parse_ref_def(raw_lines, pos)
        if parsed is None:
            break
        rkey, rdest, next_pos = parsed
        if any(para_entries[j][1] for j in range(pos, next_pos)):
            break
        if rkey not in ref_defs:
            ref_defs[rkey] = rdest
        pos = next_pos
    return para_entries[pos:]


def _parse_blocks(
    lines: list[str],
    ref_defs: dict[str, str],
    *,
    lazy_seen: list[str] | None = None,
    canonical_violations: list[str] | None = None,
    top_level: bool = False,
    allow_front_matter: bool = False,
    strip_bq_prefix_fn=None,
) -> list[dict]:
    strip_bq_fn = strip_bq_prefix_fn or _strip_bq_prefix
    blocks: list[dict] = []
    i, n = 0, len(lines)

    if top_level and allow_front_matter and n > 0 and lines[0] == "---":
        for k in range(1, n):
            if lines[k] in ("---", "..."):
                i = k + 1
                break

    open_stack: list[dict] = [{"kind": "doc"}]

    def finalize_node(node: dict) -> None:
        kind = node["kind"]
        if kind == "para":
            rem_entries = _strip_leading_ref_defs(node["lines"], ref_defs)
            if rem_entries:
                blocks.append({"kind": "paragraph", "text": "\n".join(t for t, _ in rem_entries)})
        elif kind == "fence":
            blocks.append({"kind": "code_block", "subkind": "fenced" if node["closed"] else "unclosed_fence"})
        elif kind == "indented":
            blocks.append({"kind": "code_block", "subkind": "indented"})
        elif kind == "html_t1":
            raw_joined = "\n".join(node["lines"])
            if node["tag"] == "pre":
                blocks.append({"kind": "html_raw", "text": raw_joined})
            else:
                blocks.append({"kind": "html_opaque", "text": raw_joined})
                last_ln = node["lines"][-1]
                m_end = node["end_re"].search(last_ln)
                if m_end is not None and not _is_ascii_blank(last_ln[m_end.end() :]):
                    blocks.append({"kind": "html_raw", "text": last_ln[m_end.end() :]})
        elif kind == "html_t2":
            blocks.append({"kind": "html_raw", "text": "\n".join(node["lines"])})
        elif kind == "html_t345":
            blocks.append({"kind": "html_opaque"})
        elif kind == "html_t67":
            blocks.append({"kind": "html_raw", "text": "\n".join(node["lines"])})
        elif kind == "gfm_table":
            blocks.append(
                {
                    "kind": "gfm_table",
                    "header": node["header"],
                    "rows": node["rows"],
                    "raw_lines": node["raw_lines"],
                }
            )

    def close_from(stack_idx: int) -> None:
        while len(open_stack) > stack_idx:
            finalize_node(open_stack.pop())

    container_kinds = ("doc", "bq", "list_item")

    while i < n:
        line = lines[i]
        i += 1

        matched = 1
        col = 0
        rem = _expand_leading_tabs(line, 0)
        while matched < len(open_stack):
            node = open_stack[matched]
            nkind = node["kind"]
            if nkind == "bq":
                if _leading_columns(rem) <= 3 and rem.lstrip(" ").startswith(">"):
                    rem, col = strip_bq_fn(rem, col)
                    matched += 1
                    continue
                break
            if nkind == "list_item":
                if _is_ascii_blank(rem):
                    if node["empty_first"]:
                        break
                    matched += 1
                    continue
                if _leading_columns(rem) >= node["content_col"]:
                    rem, col = _strip_columns(rem, node["content_col"], col)
                    node["empty_first"] = False
                    matched += 1
                    continue
                break
            break

        tip = open_stack[-1]
        tip_is_container = tip["kind"] in container_kinds
        all_containers_matched = (matched == len(open_stack)) if tip_is_container else (matched == len(open_stack) - 1)

        if all_containers_matched and not tip_is_container and tip["kind"] != "para":
            tkind = tip["kind"]
            if tkind == "fence":
                if _is_close_fence(rem, tip["char"], tip["len"]):
                    tip["closed"] = True
                    close_from(len(open_stack) - 1)
                continue
            if tkind == "html_t1":
                tip["lines"].append(rem)
                if tip["end_re"].search(rem):
                    close_from(len(open_stack) - 1)
                continue
            if tkind == "html_t2":
                tip["lines"].append(rem)
                if "-->" in rem:
                    close_from(len(open_stack) - 1)
                continue
            if tkind == "html_t345":
                if tip["end_tok"] in rem:
                    close_from(len(open_stack) - 1)
                continue
            if tkind == "html_t67":
                if _is_ascii_blank(rem):
                    close_from(len(open_stack) - 1)
                    continue
                tip["lines"].append(rem)
                continue
            if tkind == "indented":
                if _is_ascii_blank(rem) or _leading_columns(rem) >= 4:
                    continue
                close_from(len(open_stack) - 1)
            elif tkind == "gfm_table":
                if _is_ascii_blank(rem) or _can_open_new_block(rem, tip_is_para=True, interrupting_para=False):
                    close_from(len(open_stack) - 1)
                else:
                    if _leading_columns(rem) >= 4 and canonical_violations is not None:
                        canonical_violations.append(f"Disallowed 4+ column indented table row: {line!r}")
                    cells = _split_gfm_row(rem, allow_no_pipe=True, allow_empty_row=True)
                    if cells is None:
                        close_from(len(open_stack) - 1)
                    else:
                        ncols = tip["ncols"]
                        if len(cells) < ncols:
                            cells = cells + [""] * (ncols - len(cells))
                        elif len(cells) > ncols:
                            cells = cells[:ncols]
                        tip["raw_lines"].append(rem)
                        tip["rows"].append(cells)
                        continue
            tip = open_stack[-1]
            tip_is_container = tip["kind"] in container_kinds
            all_containers_matched = (matched == len(open_stack)) if tip_is_container else (matched == len(open_stack) - 1)

        if _is_ascii_blank(rem):
            close_from(matched)
            continue

        tip_is_para = tip["kind"] == "para"
        in_matched_para = all_containers_matched and tip_is_para

        if in_matched_para:
            sm = _MD_SETEXT_RE.match(rem)
            if sm is not None:
                rem_entries = _strip_leading_ref_defs(tip["lines"], ref_defs)
                open_stack.pop()
                if rem_entries:
                    lvl = 1 if sm.group(1)[0] == "=" else 2
                    blocks.append(
                        {
                            "kind": "heading",
                            "level": lvl,
                            "text": " ".join(t.strip(" \t") for t, _ in rem_entries),
                        }
                    )
                    continue
                tip = open_stack[-1]
                tip_is_para = False
                in_matched_para = False
            elif _PIPELESS_COLON_DELIM_RE.match(rem) is not None and canonical_violations is not None:
                canonical_violations.append(f"Disallowed ambiguous pipeless GFM table delimiter: {line!r}")
            elif tip["lines"] and not tip["lines"][-1][1] and "|" in rem and "-" in rem:
                cand_raw = tip["lines"][-1][0]
                if _leading_columns(cand_raw) <= 3:
                    if "|" not in cand_raw:
                        if _is_gfm_delimiter_row(rem, 1) and canonical_violations is not None:
                            canonical_violations.append(f"Disallowed ambiguous pipeless GFM table header: {cand_raw!r}")
                    else:
                        raw_hdr = _split_gfm_row(cand_raw)
                        if raw_hdr is not None and len(raw_hdr) >= 1 and _is_gfm_delimiter_row(rem, len(raw_hdr)):
                            rem_entries = _strip_leading_ref_defs(tip["lines"], ref_defs)
                            tip["lines"] = rem_entries
                            if not rem_entries:
                                open_stack.pop()
                                tip = open_stack[-1]
                                tip_is_para = False
                                in_matched_para = False
                            elif not rem_entries[-1][1] and _leading_columns(rem_entries[-1][0]) <= 3:
                                cand_hdr_line = rem_entries[-1][0]
                                hdr = _split_gfm_row(cand_hdr_line)
                                if hdr is not None and len(hdr) >= 1 and _is_gfm_delimiter_row(rem, len(hdr)):
                                    rem_entries.pop()
                                    open_stack.pop()
                                    if rem_entries:
                                        blocks.append({"kind": "paragraph", "text": "\n".join(t for t, _ in rem_entries)})
                                    open_stack.append(
                                        {
                                            "kind": "gfm_table",
                                            "header": hdr,
                                            "rows": [],
                                            "raw_lines": [cand_hdr_line, rem],
                                            "ncols": len(hdr),
                                        }
                                    )
                                    continue

        if not all_containers_matched and tip_is_para and not _can_open_new_block(rem, tip_is_para=True, interrupting_para=False):
            lazy_text = rem.lstrip(" ") if open_stack[-2]["kind"] == "list_item" else rem
            tip["lines"].append((lazy_text, True))
            if lazy_seen is not None:
                lazy_seen.append(line)
            continue

        if in_matched_para and not _can_open_new_block(rem, tip_is_para=True, interrupting_para=True):
            if _leading_columns(rem) >= 4 and canonical_violations is not None:
                canonical_violations.append(f"Disallowed 4+ column indented paragraph continuation: {line!r}")
            tip["lines"].append((rem, False))
            continue

        close_from(matched)

        while True:
            if _leading_columns(rem) <= 3 and rem.lstrip(" ").startswith(">"):
                open_stack.append({"kind": "bq"})
                rem, col = strip_bq_fn(rem, col)
                continue
            if _MD_THEMATIC_RE.match(rem):
                break
            lm_info = _extract_list_marker(rem, col)
            if lm_info is not None:
                lkind, ccol, fbody, col = lm_info
                open_stack.append(
                    {
                        "kind": "list_item",
                        "list_kind": lkind,
                        "content_col": ccol,
                        "empty_first": _is_ascii_blank(fbody),
                    }
                )
                rem = fbody
                continue
            break

        if _is_ascii_blank(rem):
            continue
        if _leading_columns(rem) >= 4:
            open_stack.append({"kind": "indented"})
            continue
        fence = _match_open_fence(rem)
        if fence is not None:
            open_stack.append({"kind": "fence", "char": fence[0], "len": fence[1], "closed": False})
            continue
        m_t1 = _HTML_TYPE1_OPEN_RE.match(rem)
        if m_t1 is not None:
            tag = m_t1.group(1).lower()
            end_re = re.compile(rf"</{tag}>", re.I)
            node = {"kind": "html_t1", "tag": tag, "end_re": end_re, "lines": [rem]}
            if end_re.search(rem):
                finalize_node(node)
            else:
                open_stack.append(node)
            continue
        if _HTML_TYPE2_OPEN_RE.match(rem):
            node = {"kind": "html_t2", "lines": [rem]}
            if "-->" in rem:
                finalize_node(node)
            else:
                open_stack.append(node)
            continue
        if _HTML_TYPE3_OPEN_RE.match(rem):
            if "?>" in rem:
                blocks.append({"kind": "html_opaque"})
            else:
                open_stack.append({"kind": "html_t345", "end_tok": "?>"})
            continue
        if _HTML_TYPE4_OPEN_RE.match(rem):
            if ">" in rem:
                blocks.append({"kind": "html_opaque"})
            else:
                open_stack.append({"kind": "html_t345", "end_tok": ">"})
            continue
        if _HTML_TYPE5_OPEN_RE.match(rem):
            if "]]>" in rem:
                blocks.append({"kind": "html_opaque"})
            else:
                open_stack.append({"kind": "html_t345", "end_tok": "]]>"})
            continue
        if _HTML_TYPE6_OPEN_RE.match(rem) or _HTML_TYPE7_OPEN_RE.match(rem):
            open_stack.append({"kind": "html_t67", "lines": [rem]})
            continue
        m_atx = _MD_ATX_RE.match(rem)
        if m_atx is not None:
            blocks.append({"kind": "heading", "level": len(m_atx.group(1)), "text": (m_atx.group(2) or "").strip(" \t")})
            continue
        if _MD_THEMATIC_RE.match(rem):
            blocks.append({"kind": "hr"})
            continue
        open_stack.append({"kind": "para", "lines": [(rem, False)]})

    close_from(1)
    return blocks


def _parse_inline_dest(text: str, start_after_lparen: int) -> tuple[str, int] | None:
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


def _inline_non_rendered_mask(text: str, *, mask_html_tags: bool = False) -> str:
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
    html_masked = _inline_non_rendered_mask(chunk, mask_html_tags=False)
    scan_masked = _inline_non_rendered_mask(chunk, mask_html_tags=True)
    n = len(scan_masked)
    found: list[tuple[int, str, str]] = []
    consumed: list[tuple[int, int]] = []

    def is_consumed(idx: int) -> bool:
        return any(a <= idx < b for a, b in consumed)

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


def _rendered_heading_text(htext: str, ref_defs: dict[str, str]) -> str:
    scan_masked = _inline_non_rendered_mask(htext, mask_html_tags=True)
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
    if ref_defs:
        collapsed = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", r"\1", collapsed)
    return _rendered_label(collapsed)


def _check_canonical_inline(chunk: str, doc_name: str, *, req=_default_require) -> None:
    outside_parts: list[str] = []
    i, n = 0, len(chunk)
    while i < n:
        ch = chunk[i]
        if ch in _DISALLOWED_UNICODE_WS:
            req(False, f"Disallowed Unicode whitespace {ch!r} in {doc_name}")
        if ch == "\\" and i + 1 < n and chunk[i + 1] in _ASCII_PUNCT and chunk[i + 1] not in "{}$%,;":
            req(False, f"Disallowed Markdown backslash escape {chunk[i : i + 2]!r} in {doc_name}")
        if chunk[i : i + 2] == "](":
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
                    req(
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
        req(False, f"Disallowed raw HTML/comment/autolink {m_html.group(0)!r} outside code spans in {doc_name}")
    m_auto = _AUTOLINK_RE.search(prose)
    if m_auto is not None:
        req(False, f"Disallowed autolink {m_auto.group(0)!r} outside code spans in {doc_name}")
    m_ent = _HTML_ENTITY_RE.search(prose)
    if m_ent is not None:
        req(False, f"Disallowed HTML character entity {m_ent.group(0)!r} outside code spans in {doc_name}")
    req("![" not in prose, f"Disallowed Markdown image syntax '![' outside code spans in {doc_name}")
    m_ref = _CANONICAL_REF_LINE_RE.search(prose)
    if m_ref is not None:
        req(False, f"Disallowed reference-link definition {m_ref.group(0)!r} outside code spans in {doc_name}")


def parse_markdown_document(
    md_text: str,
    *,
    strict_canonical: bool = True,
    doc_name: str = "<markdown>",
    require_fn=None,
    parse_blocks_fn=None,
    strip_bq_prefix_fn=None,
) -> dict:
    """Single-parse CommonMark + GFM representation of `md_text`."""
    req = require_fn or _default_require
    lines = _split_source_lines(md_text)
    if strict_canonical and lines:
        first_trimmed = lines[0].rstrip(" \t")
        if first_trimmed in ("---", "+++"):
            req(False, f"Disallowed YAML/TOML front matter / leading {first_trimmed!r} in {doc_name}")
    ref_defs: dict[str, str] = {}
    lazy_seen: list[str] = []
    canonical_violations: list[str] = []
    pb_fn = parse_blocks_fn or _parse_blocks
    if strip_bq_prefix_fn is not None and pb_fn is _parse_blocks:
        blocks = pb_fn(
            lines,
            ref_defs,
            lazy_seen=lazy_seen,
            canonical_violations=canonical_violations,
            top_level=True,
            allow_front_matter=not strict_canonical,
            strip_bq_prefix_fn=strip_bq_prefix_fn,
        )
    else:
        blocks = pb_fn(
            lines,
            ref_defs,
            lazy_seen=lazy_seen,
            canonical_violations=canonical_violations,
            top_level=True,
            allow_front_matter=not strict_canonical,
        )

    if strict_canonical:
        req(not ref_defs, f"Disallowed reference-link definitions in {doc_name}: {sorted(ref_defs)}")
        if lazy_seen:
            req(
                False,
                f"Disallowed lazy continuation line in blockquote/list in {doc_name}: {lazy_seen[0]!r}",
            )
        if canonical_violations:
            req(False, f"{canonical_violations[0]} in {doc_name}")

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
                req(subkind != "indented", f"Disallowed indented code block in {doc_name} (use fenced code)")
                req(subkind != "unclosed_fence", f"Unclosed fenced code block in {doc_name}")
            continue
        if kind in ("html_raw", "html_opaque", "html_comment"):
            if strict_canonical:
                req(False, f"Disallowed raw HTML / HTML comment block ({kind}) in {doc_name}")
            if kind == "html_raw":
                h_links, h_ids = _extract_html_only(blk["text"])
                links.extend(h_links)
                anchors |= h_ids
            continue
        if kind == "heading":
            lvl = blk["level"]
            htext = blk["text"]
            if strict_canonical:
                _check_canonical_inline(htext, doc_name, req=req)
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
                _check_canonical_inline(blk["text"], doc_name, req=req)
            p_links, p_ids = _extract_inline_links_and_ids(blk["text"], ref_defs)
            links.extend(p_links)
            anchors |= p_ids
        elif kind == "gfm_table":
            if strict_canonical:
                for raw_ln in blk.get("raw_lines", []):
                    for ch in raw_ln:
                        if ch in _DISALLOWED_UNICODE_WS:
                            req(False, f"Disallowed Unicode whitespace {ch!r} in GFM table in {doc_name}")
                    req(r"\|" not in raw_ln, f"Disallowed Markdown backslash escape '\\\\|' in GFM table in {doc_name}")
                    raw_cells = _split_gfm_raw_cells(raw_ln, allow_no_pipe=True, allow_empty_row=True)
                    req(raw_cells is not None, f"Malformed GFM table row in {doc_name}: {raw_ln!r}")
                    for raw_cell in raw_cells:
                        _check_canonical_inline(raw_cell, doc_name, req=req)
            parsed_rows: list[list[tuple[str, list[tuple[str, str]]]]] = []
            for hcell in blk["header"]:
                if strict_canonical:
                    _check_canonical_inline(hcell, doc_name, req=req)
                c_links, c_ids = _extract_inline_links_and_ids(hcell, ref_defs)
                links.extend(c_links)
                anchors |= c_ids
            for row in blk["rows"]:
                parsed_row: list[tuple[str, list[tuple[str, str]]]] = []
                for cell in row:
                    if strict_canonical:
                        _check_canonical_inline(cell, doc_name, req=req)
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


_GIT_TRACKED_CACHE: dict[Path, tuple[set[str], set[str]] | None] = {}


def _get_git_tracked(repo_root: Path, *, require_fn=None) -> tuple[set[str], set[str]] | None:
    req = require_fn or _default_require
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
    req(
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


def _resolve_repo_relative_path(
    base_dir: Path,
    rel: str,
    repo_root: Path,
    context: str,
    *,
    require_fn=None,
    check_git_tracked: bool = True,
) -> Path:
    req = require_fn or _default_require
    req(bool(rel), f"Empty relative path in {context}")
    req(not rel.startswith("/"), f"Absolute or root-relative path disallowed in {context}: {rel!r}")
    req(not rel.startswith("~"), f"Home-relative path disallowed in {context}: {rel!r}")
    req("\\" not in rel, f"Backslash disallowed in relative path in {context}: {rel!r}")
    req(":" not in rel, f"URI scheme or colon disallowed in relative path in {context}: {rel!r}")
    req("?" not in rel, f"Query string disallowed in relative path in {context}: {rel!r}")
    req("%" not in rel, f"Percent-encoding disallowed in relative path in {context}: {rel!r}")
    req(not Path(rel).is_absolute(), f"Absolute path disallowed in {context}: {rel!r}")

    root_resolved = repo_root.resolve()
    base_resolved = base_dir.resolve()
    req(
        base_resolved == root_resolved or root_resolved in base_resolved.parents,
        f"Base directory {base_resolved} is outside repository root {root_resolved} in {context}",
    )
    rel_base = base_resolved.relative_to(root_resolved)
    stack: list[str] = list(rel_base.parts)

    raw_parts = rel.split("/")
    seen_named = False
    for idx, seg in enumerate(raw_parts):
        if seg == "":
            req(idx == len(raw_parts) - 1, f"Empty path segment '//' disallowed in {context}: {rel!r}")
            continue
        req(seg != ".", f"Dot path segment '.' disallowed in {context}: {rel!r}")
        if seg == "..":
            req(
                not seen_named,
                f"Non-canonical '..' after directory segment disallowed in {context}: {rel!r}",
            )
            req(
                len(stack) > 0,
                f"Relative link escapes repository root during traversal in {context}: {rel!r}",
            )
            stack.pop()
            continue
        req(seg != ".git", f"Link to .git metadata disallowed in {context}: {rel!r}")
        seen_named = True
        stack.append(seg)

    req(len(stack) > 0, f"Relative link resolves to repository root directory in {context}: {rel!r}")

    cur = root_resolved
    for seg in stack:
        req(cur.is_dir(), f"Broken relative link in {context}: {rel!r}")
        try:
            entries = os.listdir(cur)
        except OSError as exc:
            req(False, f"Cannot list directory {cur} for {context}: {exc}")
        req(
            seg in entries,
            f"Broken relative link (missing or wrong-case segment {seg!r}) in {context}: {rel!r}",
        )
        cur = cur / seg

    if rel.endswith("/"):
        req(cur.is_dir(), f"Broken relative link (trailing '/' on non-directory) in {context}: {rel!r}")

    if check_git_tracked:
        rel_posix = "/".join(stack)
        tracked = _get_git_tracked(root_resolved, require_fn=req)
        if tracked is not None:
            tracked_files, tracked_dirs = tracked
            if rel.endswith("/"):
                req(
                    rel_posix in tracked_dirs,
                    f"Directory link is not in the Git-tracked tree in {context}: {rel!r} ({rel_posix})",
                )
            else:
                req(
                    rel_posix in tracked_files or rel_posix in tracked_dirs,
                    f"Relative link target is not in the Git-tracked tree in {context}: {rel!r} ({rel_posix})",
                )

    target = cur.resolve()
    req(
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
    require_fn=None,
    check_git_tracked: bool = True,
) -> int:
    """Verify every rendered hyperlink node in `md_path` using the single-parse canonical CommonMark+GFM AST."""
    req = require_fn or _default_require
    text = md_path.read_text(encoding="utf-8")
    req(bool(text.strip()), f"Empty markdown document: {md_path.name}")
    doc = (
        parsed_doc
        if parsed_doc is not None
        else parse_markdown_document(text, strict_canonical=strict_canonical, doc_name=md_path.name, require_fn=req)
    )
    resolved_md = md_path.resolve()
    if repo_root is not None:
        eff_repo_root = repo_root.resolve()
    else:
        default_root = DEFAULT_REPO_ROOT.resolve()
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
            lean_decl_cache[resolved] = (len(_split_source_lines(raw_lean)), lean.parse_lean_file_decls(raw_lean))
        return lean_decl_cache[resolved]

    def check_md_fragment(target_path: Path, raw_frag: str, raw_href: str) -> None:
        wanted = unquote(raw_frag)
        resolved = target_path.resolve()
        if resolved not in md_cache:
            target_doc = parse_markdown_document(
                resolved.read_text(encoding="utf-8"),
                strict_canonical=False,
                doc_name=resolved.name,
                require_fn=req,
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
        req(ok, f"Broken markdown anchor {raw_href} in {md_path.name}")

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
            req(
                re.fullmatch(r"S[1-9][0-9]*\.[1-9][0-9]*", rendered) is not None,
                f"Malformed citation ID label [{label}]({raw_href}) in {md_path.name}",
            )
        if is_file_line_label:
            req(
                re.fullmatch(r"[A-Za-z0-9_.-]+\.lean#L[1-9][0-9]*", rendered) is not None,
                f"Malformed Lean file-line label [{label}]({raw_href}) in {md_path.name}",
            )
        if is_bare_lean_file_label:
            req(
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
            req(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Citation ID link [{label}]({raw_href}) in {md_path.name} must target its pinned .lean#L<line> file",
            )
        if is_file_line_label:
            req(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Lean file-line link [{label}]({raw_href}) in {md_path.name} must target a .lean#L<line> file",
            )
        if is_bare_lean_file_label:
            req(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Lean file link [{label}]({raw_href}) in {md_path.name} must target its matching .lean file",
            )
        if is_known_decl_label:
            req(
                bool(raw_href) and not is_external and not raw_href.startswith("#"),
                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} must target its canonical .lean#L<line> source",
            )

        req(bool(raw_href), f"Empty link destination on [{label}]() in {md_path.name}")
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
        target = _resolve_repo_relative_path(
            md_path.parent,
            rel,
            eff_repo_root,
            f"{md_path.name} ({raw_href})",
            require_fn=req,
            check_git_tracked=check_git_tracked,
        )
        req(target.exists(), f"Broken relative link in {md_path.name}: {raw_href}")
        checked += 1

        if is_cid_label and by_id is not None:
            req(
                target.suffix == ".lean" and bool(frag),
                f"Citation ID link [{label}]({raw_href}) in {md_path.name} must target its pinned .lean#L<line> file",
            )
        if is_file_line_label:
            req(
                target.suffix == ".lean" and bool(frag),
                f"Lean file-line link [{label}]({raw_href}) in {md_path.name} must target a .lean#L<line> file",
            )
        if is_bare_lean_file_label:
            req(
                target.suffix == ".lean" and target.name == rendered,
                f"Lean file link [{label}]({raw_href}) in {md_path.name} must target {rendered!r}",
            )
        if is_known_decl_label:
            req(
                target.suffix == ".lean" and bool(frag),
                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} must target its canonical .lean#L<line> source",
            )

        if target.suffix == ".md" and frag:
            check_md_fragment(target, frag, raw_href)
        elif target.suffix == ".lean":
            if not frag:
                req(
                    not (is_cid_label or is_ident_label or is_file_line_label),
                    f"Missing #L<line> anchor on Lean link [{label}]({raw_href}) in {md_path.name}",
                )
            else:
                req(
                    re.fullmatch(r"L[1-9][0-9]*", frag) is not None,
                    f"Malformed Lean line fragment in {md_path.name}: {raw_href}",
                )
                ln = int(frag[1:])
                total_lean_lines, decl_map = get_lean_decls(target)
                req(1 <= ln <= total_lean_lines, f"Line anchor out of bounds in {md_path.name}: {raw_href}")
                req(
                    ln in decl_map,
                    f"Lean anchor {raw_href} in {md_path.name} does not land on a declaration",
                )
                actual_short, actual_full = decl_map[ln]
                if is_cid_label:
                    if by_id is not None:
                        req(rendered in by_id, f"Unknown citation ID link {rendered} in {md_path.name}")
                        entry = by_id[rendered]
                        if lean_root is not None:
                            expected_target = (lean_root / entry["file"]).resolve()
                            req(
                                target == expected_target,
                                f"Citation link {rendered} in {md_path.name} points to wrong file {target} != {expected_target}",
                            )
                        req(
                            frag == f"L{entry['line']}" and ln == int(entry["line"]),
                            f"Citation link {rendered} in {md_path.name} points to wrong line {frag} != L{entry['line']}",
                        )
                    validated_lean_decl_links += 1
                elif is_file_line_label:
                    req(
                        rendered == f"{target.name}#{frag}" and frag == f"L{ln}",
                        f"Lean file-line link [{label}]({raw_href}) in {md_path.name} mismatches {target.name}#L{ln}",
                    )
                    validated_lean_decl_links += 1
                elif is_ident_label:
                    if has_ns:
                        req(
                            actual_full == rendered or actual_full.endswith("." + rendered),
                            f"Lean link [{label}]({raw_href}) in {md_path.name} lands on {actual_full!r}, expected {rendered!r}",
                        )
                        if rendered in known_decls:
                            req(
                                (target, ln) in known_decls[rendered],
                                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} does not match canonical declaration location",
                            )
                    else:
                        req(
                            actual_short == short_candidate,
                            f"Lean link [{label}]({raw_href}) in {md_path.name} lands on {actual_short!r}, expected {short_candidate!r}",
                        )
                        if short_candidate in known_decls:
                            req(
                                (target, ln) in known_decls[short_candidate],
                                f"Lean declaration link [{label}]({raw_href}) in {md_path.name} does not match canonical declaration location",
                            )
                    validated_lean_decl_links += 1
    req(
        validated_lean_decl_links >= min_lean_links,
        f"Too few validated Lean declaration links in {md_path.name}: {validated_lean_decl_links} < {min_lean_links}",
    )
    return checked


def strip_markdown_emphasis(text: str) -> str:
    return text.replace("**", "").replace("__", "").replace("*", "")


def parse_markdown_tables(text: str) -> list[tuple[list[str], list[tuple[int, list[str]]]]]:
    """Extract `(header_cols, [(1based_line_no, row_cols), ...])` for every GFM pipe table."""
    lines = text.splitlines()
    tables: list[tuple[list[str], list[tuple[int, list[str]]]]] = []
    i = 0
    while i + 1 < len(lines):
        hdr = lines[i].strip()
        sep = lines[i + 1].strip()
        if hdr.startswith("|") and hdr.endswith("|") and sep.startswith("|") and sep.endswith("|"):
            hdr_cols = [c.strip() for c in hdr.strip("|").split("|")]
            sep_cols = [c.strip() for c in sep.strip("|").split("|")]
            if (
                len(hdr_cols) >= 2
                and len(sep_cols) == len(hdr_cols)
                and all(re.fullmatch(r":?-{2,}:?", c) for c in sep_cols)
            ):
                rows: list[tuple[int, list[str]]] = []
                j = i + 2
                while j < len(lines):
                    rline = lines[j].strip()
                    if not (rline.startswith("|") and rline.endswith("|")):
                        break
                    rcols = [c.strip() for c in rline.strip("|").split("|")]
                    if len(rcols) == len(hdr_cols):
                        rows.append((j + 1, rcols))
                    j += 1
                tables.append((hdr_cols, rows))
                i = j
                continue
        i += 1
    return tables


def count_four_col_audit_rows(text: str) -> int:
    """Return number of valid non-empty data rows in a 4-column Premise-to-Claim Audit Table."""
    best_rows = 0
    for hdr_cols, rows in parse_markdown_tables(text):
        if len(hdr_cols) != 4:
            continue
        joined = " ".join(hdr_cols).lower()
        if any(
            k in joined
            for k in ("claim", "thesis", "premise", "anchor", "standing", "defeater", "pillar", "theorem")
        ):
            valid = sum(
                1
                for _ln, rcols in rows
                if sum(1 for c in rcols if re.search(r"[A-Za-z0-9]", c)) >= 3
                and re.search(r"[A-Za-z0-9]", rcols[0])
                and re.search(r"[A-Za-z0-9]", rcols[1])
            )
            best_rows = max(best_rows, valid)
    return best_rows
