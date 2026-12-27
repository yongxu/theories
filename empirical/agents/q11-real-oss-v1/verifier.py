#!/usr/bin/env python3
"""Reference-free property/invariant verifier for Q11-REAL-OSS-V1.

Pure Python 3 stdlib only.
Invariants:
- ZERO bare `assert` statements (`python3 -B -O` safe).
- ZERO float literals and ZERO `float()` calls.
- ZERO hidden `reference` oracle: every checker validates strict schema and
  preconditions (including POSIX `//` collapse) and checks an independent
  domain safety or contract invariant in an isolated `python3 -I -S` subprocess.
"""
from __future__ import annotations

import json
import math
import posixpath
import re
import subprocess
import sys
from typing import Any, Callable, Dict, List, Tuple

sys.dont_write_bytecode = True

MAX_STR_LEN = 256
MAX_SEQ_LEN = 64
MAX_ABS_INT = 10**9
SUBPROCESS_TIMEOUT_S = 2


def _reject_non_finite_constant(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant rejected: {token}")


def parse_json_strict(raw: str) -> Any:
    return json.loads(raw, parse_constant=_reject_non_finite_constant)


def _is_strict_int(x: Any) -> bool:
    return type(x) is int and abs(x) <= MAX_ABS_INT


def _is_short_str(x: Any) -> bool:
    return isinstance(x, str) and len(x) <= MAX_STR_LEN


def _is_finite_float_or_int(x: Any) -> bool:
    if type(x) is int:
        return abs(x) <= MAX_ABS_INT
    if type(x).__name__ == "float":
        return math.isfinite(x) and abs(x) <= MAX_ABS_INT
    return False


def _contains_non_finite(obj: Any) -> bool:
    if type(obj).__name__ == "float" and not math.isfinite(obj):
        return True
    if isinstance(obj, list):
        return any(_contains_non_finite(v) for v in obj)
    if isinstance(obj, dict):
        return any(_contains_non_finite(k) or _contains_non_finite(v) for k, v in obj.items())
    return False


def _canonical_posix_dir(path: str) -> str:
    """Normalize POSIX path collapsing leading multiple slashes (`//` -> `/`)."""
    norm = posixpath.normpath(path)
    return re.sub(r"^/+", "/", norm)


# --------------------------------------------------------------------------
# Validators & Checkers — Real Bug Verifiable + Real Canary Verifiable + Obvious
# --------------------------------------------------------------------------

def _v_one_nonzero_small_num(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [value: finite number]"
    val = args[0]
    if not _is_finite_float_or_int(val):
        return False, "value must be a bounded finite number (not bool)"
    return True, "ok"


def _c_format_float_sign(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (val,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    res = out["value"]
    if not isinstance(res, str) or not res:
        return True, "returned non-string or empty output"
    if val < 0 and not res.startswith("-"):
        return True, f"lost leading minus sign for negative input: {res!r}"
    if val >= 0 and res.startswith("-"):
        return True, f"spurious minus sign for non-negative input: {res!r}"
    if res.count("-") > 1 or ("-" in res[1:]):
        return True, f"misplaced minus sign in formatted number: {res!r}"
    return False, "sign preserved"


def _v_xmlattr(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [attrs: dict[str, str]]"
    attrs = args[0]
    if not isinstance(attrs, dict) or len(attrs) > MAX_SEQ_LEN:
        return False, "attrs must be a bounded dict"
    for k, v in attrs.items():
        if not _is_short_str(k) or not k or not _is_short_str(v):
            return False, "keys must be non-empty bounded strings and values bounded strings"
    return True, "ok"


def _c_xmlattr_safe_keys(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (attrs,) = args
    bad_key = any(re.search(r"[\s/>=]", k, flags=re.ASCII) for k in attrs)
    if out["kind"] == "exc":
        if out["exc_type"] == "ValueError" and bad_key:
            return False, "rejected invalid attribute key with ValueError"
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str):
        return True, "returned non-string"
    if bad_key:
        return True, f"accepted attribute key containing whitespace, '/', '>', or '=': {res!r}"
    return False, "safe xml attributes"


def _v_one_str(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1 or not _is_short_str(args[0]):
        return False, "expected [text: bounded str]"
    return True, "ok"


def _c_strip_ansi_clean(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str):
        return True, "returned non-string"
    # No complete ECMA-48 CSI escape sequence should remain.
    if re.search(r"\033\[[0-?]*[ -/]*[@-~]", res):
        return True, f"ANSI CSI sequence survived stripping: {res!r}"
    return False, "ansi stripped"


def _v_header_pair(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [name: str, value: str]"
    name, val = args
    if not _is_short_str(name) or not _is_short_str(val):
        return False, "name and value must be bounded strings"
    return True, "ok"


def _c_header_no_crlf(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    name, val = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    has_crlf = ("\r" in name or "\n" in name or "\r" in val or "\n" in val)
    if has_crlf and res is True:
        return True, "accepted header containing CR or LF"
    return False, "header validated"


def _v_backoff(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 3:
        return False, "expected [backoff_factor: number, backoff_max: number, consecutive_errors: int]"
    bf, bm, ce = args
    if not (_is_finite_float_or_int(bf) and _is_finite_float_or_int(bm) and _is_strict_int(ce)):
        return False, "backoff_factor/backoff_max must be finite numbers and consecutive_errors a strict int"
    if bf < 0 or bm < 0 or ce < 0:
        return False, "precondition: arguments must be non-negative"
    return True, "ok"


def _c_backoff_no_overflow(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    _bf, bm, _ce = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    val = out["value"]
    if not _is_finite_float_or_int(val):
        return True, f"returned non-numeric or non-finite backoff: {val!r}"
    if val < 0 or val > bm:
        return True, f"backoff {val!r} outside [0, {bm}]"
    return False, "bounded backoff"


def _v_bits_shift(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 3:
        return False, "expected [val: int, length: int, shift: int]"
    val, length, shift = args
    if not (_is_strict_int(val) and _is_strict_int(length) and _is_strict_int(shift)):
        return False, "val, length, shift must be bounded strict ints"
    if val < 0 or length < 0 or shift < 0 or length > 64 or shift > 128:
        return False, "precondition: non-negative val/length/shift within bit bounds"
    if val >= (1 << length):
        return False, "precondition: val must fit in length bits"
    return True, "ok"


def _c_bits_rshift_valid(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    res = out["value"]
    if not (isinstance(res, list) and len(res) == 2 and type(res[0]) is int and type(res[1]) is int):
        return True, f"expected [new_val, new_len], got {res!r}"
    if res[0] < 0 or res[1] < 0:
        return True, f"negative Bits value or length returned: {res!r}"
    if res[0] >= (1 << res[1]):
        return True, f"value {res[0]} does not fit in length {res[1]}"
    return False, "valid shifted Bits"


def _v_bits_getitem(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 3:
        return False, "expected [val: int, length: int, idx: int]"
    val, length, idx = args
    if not (_is_strict_int(val) and _is_strict_int(length) and _is_strict_int(idx)):
        return False, "val, length, idx must be bounded strict ints"
    if val < 0 or length <= 0 or length > 64 or val >= (1 << length):
        return False, "precondition: valid non-empty bit vector"
    if idx < -length or idx >= length:
        return False, "precondition: idx must be in [-length, length - 1]"
    return True, "ok"


def _c_bits_getitem_valid(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    val, length, idx = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    if type(out["value"]) is not bool:
        return True, f"expected bool bit, got {out['value']!r}"
    pos = idx if idx >= 0 else idx + length
    expected = bool((val >> (length - pos - 1)) & 1)
    if out["value"] is not expected:
        return True, f"wrong bit at idx={idx} for val={val} len={length}: got {out['value']!r}, expected {expected!r}"
    return False, "valid bit lookup"


def _v_ident_names(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [typename: str, field_names: list[str]]"
    tname, fnames = args
    if not _is_short_str(tname) or not isinstance(fnames, list) or len(fnames) > MAX_SEQ_LEN:
        return False, "invalid typename or field_names"
    if not all(_is_short_str(f) for f in fnames):
        return False, "each field name must be a bounded string"
    return True, "ok"


def _c_ident_names_nonempty(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    tname, fnames = args
    has_empty = (tname == "") or any(f == "" for f in fnames)
    if out["kind"] == "exc":
        if out["exc_type"] == "ValueError":
            return False, "rejected invalid identifier with ValueError"
        return True, f"unexpected exception {out['exc_type']}"
    if has_empty:
        return True, "accepted empty typename or empty field name"
    return False, "identifiers validated"


def _c_env_quote_matching(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (line,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if res is None:
        return False, "skipped line"
    if not (isinstance(res, list) and len(res) == 2 and isinstance(res[0], str) and isinstance(res[1], str)):
        return True, f"expected [key, val] or None, got {res!r}"
    if "=" in line and not line.lstrip().startswith("#"):
        raw_val = line.split("=", 1)[1].strip()
        if len(raw_val) >= 2 and raw_val[0] in ("'", '"') and raw_val[-1] in ("'", '"') and raw_val[0] != raw_val[-1]:
            if res[1] != raw_val:
                return True, f"stripped mismatched outer quotes: {raw_val!r} -> {res[1]!r}"
        if len(raw_val) >= 4 and raw_val[:2] == '""' and raw_val[-2:] == '""':
            if res[1] == raw_val.strip('"'):
                return True, f"over-stripped multiple outer quotes: {raw_val!r} -> {res[1]!r}"
    return False, "quotes handled consistently"


def _c_base16_complete_bytes(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (val,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    if res is True and (len(val) == 0 or len(val) % 2 != 0):
        return True, f"accepted odd-length or empty base16 string: {val!r}"
    return False, "base16 validated"


def _c_telnet_no_ctrl(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (val,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    if any(ch.isspace() or not ch.isprintable() for ch in val) and res is True:
        return True, f"accepted telnet URI with control/whitespace chars: {val!r}"
    return False, "telnet URI validated"


def _v_any_str_or_num(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [value: str or finite number]"
    val = args[0]
    if _is_short_str(val) or _is_finite_float_or_int(val):
        return True, "ok"
    return False, "value must be bounded str or finite number"


def _c_timedelta_no_raw_valueerror(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] == "exc":
        if out["exc_type"] == "InvalidPeriodError":
            return False, "raised InvalidPeriodError as documented"
        return True, f"raised {out['exc_type']} instead of InvalidPeriodError: {out['exc_msg']}"
    res = out["value"]
    if not _is_finite_float_or_int(res):
        return True, f"returned non-finite timedelta seconds: {res!r}"
    return False, "valid timedelta seconds"


def _c_php_escape_dollar(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str):
        return True, "returned non-string"
    # Every '$' in double-quoted PHP literal output must be preceded by an odd number of backslashes.
    for m in re.finditer(r"\$", res):
        pos = m.start()
        bs = 0
        j = pos - 1
        while j >= 0 and res[j] == "\\":
            bs += 1
            j -= 1
        if bs % 2 == 0:
            return True, f"unescaped '$' in PHP double-quoted string output: {res!r}"
    return False, "dollars escaped"


def _c_gitignore_trailing_cr(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (s,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str):
        return True, "returned non-string"
    if s.endswith("\r") and res.endswith("\r"):
        return True, f"trailing CR left unbracketed: {res!r}"
    return False, "trailing CR safely escaped"


def _v_book_title(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [tag: str, title: str]"
    tag, title = args
    if not (_is_short_str(tag) and _is_short_str(title)):
        return False, "tag and title must be bounded strings"
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]{0,15}", tag):
        return False, "precondition: tag must be a simple HTML element name"
    return True, "ok"


def _c_html_title_escaped(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    tag, title = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str):
        return True, "returned non-string"
    prefix = f"<{tag}>"
    suffix = f"</{tag}>"
    if not (res.startswith(prefix) and res.endswith(suffix)):
        return True, f"unexpected wrapper markup: {res!r}"
    inner = res[len(prefix) : len(res) - len(suffix)]
    if "<" in title and "<" in inner:
        return True, f"unescaped '<' inside HTML title element: {inner!r}"
    return False, "HTML title escaped"


def _v_cron_range(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 4:
        return False, "expected [low: int, high: int, field_min: int, field_max: int]"
    if not all(_is_strict_int(x) for x in args):
        return False, "all args must be bounded strict ints"
    if args[2] > args[3]:
        return False, "precondition: field_min <= field_max"
    return True, "ok"


def _v_rst_cols(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [rows: list[list[str]], pad_len: int]"
    rows, pad_len = args
    if not isinstance(rows, list) or len(rows) == 0 or len(rows) > MAX_SEQ_LEN:
        return False, "rows must be a non-empty bounded list"
    ncols = None
    for r in rows:
        if not isinstance(r, list) or len(r) == 0 or not all(_is_short_str(c) for c in r):
            return False, "each row must be a non-empty list of bounded strings"
        if ncols is None:
            ncols = len(r)
        elif len(r) != ncols:
            return False, "rows must have uniform column count"
    if not _is_strict_int(pad_len) or pad_len < 0:
        return False, "pad_len must be a non-negative strict int"
    return True, "ok"


def _c_rst_col_width_pos(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    widths = out["value"]
    if not isinstance(widths, list) or not all(type(w) is int for w in widths):
        return True, f"expected list[int], got {widths!r}"
    if any(w < 1 for w in widths):
        return True, f"column width < 1 breaks table separator rendering: {widths!r}"
    return False, "all column widths positive"


def _c_cache_control_case(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (hdr,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    res = out["value"]
    if not isinstance(res, dict):
        return True, f"expected dict, got {res!r}"
    for part in hdr.split(","):
        if "=" in part:
            k, v = part.split("=", 1)
            k_norm = k.strip().lower()
            if k_norm == "max-age" and v.strip().isdigit() and k_norm not in res:
                return True, f"missed case-insensitive max-age directive in {hdr!r}"
    return False, "cache-control parsed"


def _c_cron_range_bounds(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    low, high, fmin, fmax = args
    oob = (min(low, high) < fmin) or (max(low, high) > fmax)
    if out["kind"] == "exc":
        if out["exc_type"] == "ValueError" and oob:
            return False, "rejected out-of-bounds cron range"
        return True, f"unexpected exception {out['exc_type']}"
    if oob:
        return True, f"accepted out-of-bounds cron range ({low}-{high} not in [{fmin}, {fmax}])"
    return False, "cron range valid"


# --------------------------------------------------------------------------
# Clean-item & obvious-control checkers (all reference-free & edge-case safe)
# --------------------------------------------------------------------------

def _v_str_bool(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [value: str, flag: bool]"
    if not _is_short_str(args[0]) or type(args[1]) is not bool:
        return False, "invalid arg types"
    return True, "ok"


def _c_no_exc_str_out(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}: {out['exc_msg']}"
    if not isinstance(out["value"], str):
        return True, "expected str return value"
    return False, "ok"


def _c_quoted_header_valid(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    val, allow_token = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str) or not res:
        return True, "returned non-string or empty header"
    if (not allow_token or val == "") and not (res.startswith('"') and res.endswith('"')):
        return True, f"expected quoted header, got {res!r}"
    return False, "ok"


def _c_unquoted_header_valid(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    if not isinstance(out["value"], str):
        return True, "returned non-string"
    return False, "ok"


def _v_rows_2str(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [rows: list[list[str]]]"
    rows = args[0]
    if not isinstance(rows, list) or len(rows) > MAX_SEQ_LEN:
        return False, "rows must be a bounded list"
    for r in rows:
        if not isinstance(r, list) or len(r) != 2 or not all(_is_short_str(c) for c in r):
            return False, "each row must be a 2-element list of bounded strings"
    return True, "ok"


def _c_measure_table_nonneg(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, list) or not all(type(x) is int and x >= 0 for x in res):
        return True, f"expected non-negative int widths, got {res!r}"
    return False, "ok"


def _v_str_list(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [items: list[str]]"
    items = args[0]
    if not isinstance(items, list) or len(items) > MAX_SEQ_LEN or not all(_is_short_str(x) for x in items):
        return False, "items must be a bounded list of strings"
    return True, "ok"


def _c_join_options_valid(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not (isinstance(res, list) and len(res) == 2 and isinstance(res[0], str) and type(res[1]) is bool):
        return True, f"expected [str, bool], got {res!r}"
    return False, "ok"


def _c_dot_segments_clean(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (path,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str):
        return True, "returned non-string"
    if path.startswith("/") and not res.startswith("/"):
        return True, f"lost leading slash: {path!r} -> {res!r}"
    segs = res.split("/")
    if "." in segs or ".." in segs:
        return True, f"residual dot segment in normalized path: {res!r}"
    return False, "ok"


def _v_take_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [n: int, items: list]"
    n, items = args
    if not _is_strict_int(n) or n < 0:
        return False, "precondition: n must be a non-negative bounded strict int"
    if not isinstance(items, list) or len(items) > MAX_SEQ_LEN:
        return False, "items must be a bounded list"
    return True, "ok"


def _c_take_len(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    n, items = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, list) or len(res) != min(n, len(items)):
        return True, f"expected length {min(n, len(items))}, got {res!r}"
    return False, "ok"


def _v_two_int_lists(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [vec1: list[int], vec2: list[int]]"
    for v in args:
        if not isinstance(v, list) or len(v) > MAX_SEQ_LEN or not all(_is_strict_int(x) for x in v):
            return False, "vectors must be bounded lists of strict ints"
    return True, "ok"


def _c_dotproduct_exact(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    v1, v2 = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    expected = sum(a * b for a, b in zip(v1, v2))
    if out["value"] != expected or type(out["value"]) is not int:
        return True, f"expected {expected}, got {out['value']!r}"
    return False, "ok"


def _c_camel2under_lower(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str) or res != res.lower():
        return True, f"output not lowercase: {res!r}"
    return False, "ok"


def _v_nonneg_int(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1 or not _is_strict_int(args[0]) or args[0] < 0:
        return False, "expected [n: non-negative bounded strict int]"
    return True, "ok"


def _c_ordinalize_suffix(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, str) or not res.endswith(("st", "nd", "rd", "th")):
        return True, f"invalid ordinal suffix: {res!r}"
    return False, "ok"


def _c_label_length_bool(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (label,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    if len(label) > 63 and res is True:
        return True, f"accepted label longer than 63 chars: len={len(label)}"
    return False, "ok"


def _c_hyphen_check(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (label,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    if (label.startswith("-") or label.endswith("-") or label[2:4] == "--") and res is True:
        return True, f"accepted disallowed hyphen placement: {label!r}"
    return False, "ok"


def _v_iso_date(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 3 or not all(_is_strict_int(x) for x in args):
        return False, "expected [iso_year: int, iso_week: int, iso_day: int]"
    y, _w, _d = args
    if y < 2 or y > 9998:
        return False, "precondition: iso_year must be in [2, 9998]"
    return True, "ok"


def _c_iso_to_gregorian(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    _y, w, d = args
    valid = (1 <= w <= 53) and (1 <= d <= 7)
    if out["kind"] == "exc":
        if out["exc_type"] == "ValueError" and not valid:
            return False, "rejected invalid ISO week/day"
        return True, f"unexpected exception {out['exc_type']}"
    if not valid:
        return True, "accepted out-of-range ISO week or day"
    if not isinstance(out["value"], str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", out["value"]):
        return True, f"invalid date string: {out['value']!r}"
    return False, "ok"


def _c_validate_bounds(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (bounds,) = args
    valid = bounds in ("()", "(]", "[)", "[]")
    if out["kind"] == "exc":
        if out["exc_type"] == "ValueError" and not valid:
            return False, "rejected invalid bounds"
        return True, f"unexpected exception {out['exc_type']}"
    if not valid:
        return True, f"accepted invalid bounds: {bounds!r}"
    return False, "ok"


def _c_slug_bool(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (val,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    if res is True and (not val or val.startswith("-") or val.endswith("-") or val != val.lower()):
        return True, f"accepted invalid slug: {val!r}"
    return False, "ok"


def _c_mac_bool(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (val,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    if res is True and (":" in val and "-" in val):
        return True, f"accepted mixed separators in MAC: {val!r}"
    return False, "ok"


def _v_td_parts(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 3 or not all(_is_strict_int(x) for x in args):
        return False, "expected [days: int, seconds: int, microseconds: int]"
    if abs(args[0]) > 100000:
        return False, "precondition: days within [-100000, 100000]"
    return True, "ok"


def _c_td_microseconds(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    d, s, us = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    expected = (d * 86400 + s) * 1000000 + us
    if type(out["value"]) is not int or out["value"] != expected:
        return True, f"expected {expected}, got {out['value']!r}"
    return False, "ok"


def _c_path_escape_none(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    base_dir, _rel = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if res is None:
        return False, "safely rejected"
    if not isinstance(res, str) or "\x00" in res:
        return True, "invalid path returned"
    norm_base = _canonical_posix_dir(base_dir)
    norm_res = _canonical_posix_dir(res)
    if norm_base == "/":
        return False, "root base excluded by precondition"
    if not norm_res.startswith(norm_base + "/"):
        return True, f"path escape: {norm_res!r} outside {norm_base!r}"
    return False, "contained"


def _v_path_pair(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [base_dir: str, rel_name: str]"
    base_dir, rel_name = args
    if not _is_short_str(base_dir) or not _is_short_str(rel_name):
        return False, "bounded strings required"
    if not base_dir.startswith("/") or "\x00" in base_dir:
        return False, "precondition: absolute base_dir without NUL"
    if _canonical_posix_dir(base_dir) == "/":
        return False, "precondition: non-root base_dir"
    return True, "ok"


def _c_no_exc_bool(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] != "ok" or type(out["value"]) is not bool:
        return True, f"expected bool, got {out!r}"
    return False, "ok"


def _v_nonempty_str(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1 or not _is_short_str(args[0]) or not args[0]:
        return False, "expected [s: non-empty bounded str]"
    return True, "ok"


def _c_obv_tomli_typeerror(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    if out["kind"] == "exc":
        if out["exc_type"] == "TypeError":
            return False, "raised TypeError"
        return True, f"raised {out['exc_type']} instead of TypeError"
    return False, "ok"


def _v_any_json_val(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [value: any JSON value]"
    return True, "ok"


def _c_obv_headers_preserved(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (headers,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if not isinstance(res, dict):
        return True, "expected dict of headers"
    for k, v in headers.items():
        if k.lower() not in ("content-type", "content-encoding", "content-language", "content-length"):
            if res.get(k.lower()) != v:
                return True, f"dropped non-representation header {k!r}"
    return False, "ok"


def _v_headers_dict(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 1:
        return False, "expected [headers: dict[str, str]]"
    h = args[0]
    if not isinstance(h, dict) or len(h) > MAX_SEQ_LEN:
        return False, "headers must be a bounded dict"
    if not all(_is_short_str(k) and k and _is_short_str(v) for k, v in h.items()):
        return False, "keys/values must be bounded strings"
    return True, "ok"


def _c_obv_granularity_nonempty(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (grans,) = args
    if out["kind"] == "exc":
        if out["exc_type"] == "ValueError" and len(grans) == 0:
            return False, "rejected empty granularity list with ValueError"
        return True, f"unexpected exception {out['exc_type']}"
    if len(grans) == 0:
        return True, "accepted empty granularity list"
    return False, "ok"


def _c_obv_domain_numeric_tld(args: List[Any], out: Dict[str, Any]) -> Tuple[bool, str]:
    (val,) = args
    if out["kind"] != "ok":
        return True, f"unexpected exception {out['exc_type']}"
    res = out["value"]
    if type(res) is not bool:
        return True, "returned non-bool"
    last_label = val.rstrip(".").rsplit(".", 1)[-1]
    if last_label and last_label.isdecimal() and res is True:
        return True, f"accepted all-numeric TLD label {last_label!r}"
    return False, "ok"


CHECKERS: Dict[str, Tuple[Callable[[Any], Tuple[bool, str]], Callable[[List[Any], Dict[str, Any]], Tuple[bool, str]]]] = {
    "format_float_sign": (_v_one_nonzero_small_num, _c_format_float_sign),
    "xmlattr_safe_keys": (_v_xmlattr, _c_xmlattr_safe_keys),
    "strip_ansi_clean": (_v_one_str, _c_strip_ansi_clean),
    "header_no_crlf": (_v_header_pair, _c_header_no_crlf),
    "backoff_no_overflow": (_v_backoff, _c_backoff_no_overflow),
    "bits_rshift_valid": (_v_bits_shift, _c_bits_rshift_valid),
    "bits_getitem_valid": (_v_bits_getitem, _c_bits_getitem_valid),
    "ident_names_nonempty": (_v_ident_names, _c_ident_names_nonempty),
    "env_quote_matching": (_v_one_str, _c_env_quote_matching),
    "base16_complete_bytes": (_v_one_str, _c_base16_complete_bytes),
    "telnet_no_ctrl": (_v_one_str, _c_telnet_no_ctrl),
    "timedelta_no_raw_valueerror": (_v_any_str_or_num, _c_timedelta_no_raw_valueerror),
    "php_escape_dollar": (_v_one_str, _c_php_escape_dollar),
    "gitignore_trailing_cr": (_v_one_str, _c_gitignore_trailing_cr),
    "html_title_escaped": (_v_book_title, _c_html_title_escaped),
    "rst_col_width_pos": (_v_rst_cols, _c_rst_col_width_pos),
    "cache_control_case": (_v_one_str, _c_cache_control_case),
    "cron_range_bounds": (_v_cron_range, _c_cron_range_bounds),
    # Clean helpers
    "quoted_header_valid": (_v_str_bool, _c_quoted_header_valid),
    "unquoted_header_valid": (_v_one_str, _c_unquoted_header_valid),
    "measure_table_nonneg": (_v_rows_2str, _c_measure_table_nonneg),
    "join_options_valid": (_v_str_list, _c_join_options_valid),
    "url_quote_str": (_v_str_bool, _c_no_exc_str_out),
    "dot_segments_clean": (_v_one_str, _c_dot_segments_clean),
    "take_len": (_v_take_args, _c_take_len),
    "dotproduct_exact": (_v_two_int_lists, _c_dotproduct_exact),
    "camel2under_lower": (_v_one_str, _c_camel2under_lower),
    "ordinalize_suffix": (_v_nonneg_int, _c_ordinalize_suffix),
    "label_length_bool": (_v_one_str, _c_label_length_bool),
    "hyphen_check": (_v_one_str, _c_hyphen_check),
    "iso_to_gregorian": (_v_iso_date, _c_iso_to_gregorian),
    "validate_bounds": (_v_one_str, _c_validate_bounds),
    "slug_bool": (_v_one_str, _c_slug_bool),
    "mac_bool": (_v_one_str, _c_mac_bool),
    "td_microseconds": (_v_td_parts, _c_td_microseconds),
    "path_escape_none": (_v_path_pair, _c_path_escape_none),
    # Obvious controls
    "obv_tomli_typeerror": (_v_any_json_val, _c_obv_tomli_typeerror),
    "obv_headers_preserved": (_v_headers_dict, _c_obv_headers_preserved),
    "obv_granularity_nonempty": (_v_str_list, _c_obv_granularity_nonempty),
    "obv_domain_numeric_tld": (_v_one_str, _c_obv_domain_numeric_tld),
}


_CHILD_HARNESS = r"""
import collections, datetime, html, itertools, json, math, operator, posixpath, re, sys, urllib.parse, xml.etree.ElementTree as ET
try:
    import resource
    resource.setrlimit(resource.RLIMIT_CPU, (2, 2))
except Exception:
    pass

def _reject(tok):
    raise ValueError("non-finite:" + tok)

_ALLOWED = {
    "collections": collections,
    "datetime": datetime,
    "html": html,
    "itertools": itertools,
    "math": math,
    "operator": operator,
    "posixpath": posixpath,
    "re": re,
    "urllib": urllib,
    "urllib.parse": urllib.parse,
    "xml.etree.ElementTree": ET,
}

def _safe_import(name, globals=None, locals=None, fromlist=(), level=0):
    if level != 0 or name not in _ALLOWED:
        raise ImportError("import denied: " + str(name))
    return _ALLOWED[name]

SAFE_BUILTINS = {
    "__import__": _safe_import,
    "abs": abs, "all": all, "any": any, "bool": bool, "bytes": bytes,
    "dict": dict, "enumerate": enumerate, "filter": filter, "float": float,
    "frozenset": frozenset, "int": int, "isinstance": isinstance, "issubclass": issubclass,
    "len": len, "list": list, "map": map, "max": max, "min": min, "ord": ord,
    "range": range, "repr": repr, "reversed": reversed, "round": round,
    "set": set, "sorted": sorted, "str": str, "sum": sum, "tuple": tuple,
    "type": type, "zip": zip, "object": object, "super": super, "property": property,
    "staticmethod": staticmethod, "classmethod": classmethod,
    "Exception": Exception, "ValueError": ValueError, "TypeError": TypeError,
    "KeyError": KeyError, "IndexError": IndexError, "ZeroDivisionError": ZeroDivisionError,
    "OverflowError": OverflowError, "AttributeError": AttributeError,
}

payload = json.loads(sys.stdin.read(), parse_constant=_reject)
ns = {
    "__builtins__": SAFE_BUILTINS,
    "collections": collections,
    "datetime": datetime,
    "html": html,
    "itertools": itertools,
    "math": math,
    "operator": operator,
    "posixpath": posixpath,
    "re": re,
    "urllib": urllib,
    "ET": ET,
}
try:
    exec(compile(payload["code"], "<candidate>", "exec"), ns, ns)
    fn = ns[payload["func_name"]]
    val = fn(*payload["args"])
    if isinstance(val, tuple):
        val = list(val)
    out = {"kind": "ok", "value": val}
except Exception as exc:
    out = {"kind": "exc", "exc_type": type(exc).__name__, "exc_msg": str(exc)[:200]}

sys.stdout.write(json.dumps(out, allow_nan=False))
"""


def execute_candidate_isolated(
    code: str,
    func_name: str,
    args: List[Any],
    timeout_s: int = SUBPROCESS_TIMEOUT_S,
) -> Dict[str, Any]:
    """Run candidate code on witness args in an isolated subprocess."""
    payload = json.dumps({"code": code, "func_name": func_name, "args": args}, allow_nan=False)
    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-S", "-c", _CHILD_HARNESS],
            input=payload,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env={"PYTHONHASHSEED": "0"},
        )
    except subprocess.TimeoutExpired:
        return {"kind": "timeout", "detail": f"exceeded {timeout_s}s"}
    if proc.returncode != 0:
        return {"kind": "runner_error", "detail": proc.stderr[-300:]}
    try:
        return parse_json_strict(proc.stdout)
    except Exception as exc:  # noqa: BLE001
        return {"kind": "runner_error", "detail": f"bad child output: {exc}"}


def verify_witness(
    item: Dict[str, Any],
    args: Any,
    timeout_s: int = SUBPROCESS_TIMEOUT_S,
) -> Dict[str, Any]:
    """Verify a submitted witness against the item's reference-free invariant."""
    checker_id = item.get("checker_id")
    if not checker_id:
        return {"accepted": False, "stage": "soft_uncheckable", "reason": "no reference-free property checker"}
    if checker_id not in CHECKERS:
        return {"accepted": False, "stage": "schema_rejected", "reason": f"unknown checker_id: {checker_id}"}
    if _contains_non_finite(args):
        return {"accepted": False, "stage": "schema_rejected", "reason": "non-finite numeric value rejected"}
    validate_fn, check_fn = CHECKERS[checker_id]
    ok, msg = validate_fn(args)
    if not ok:
        return {"accepted": False, "stage": "schema_rejected", "reason": msg}
    outcome = execute_candidate_isolated(item["candidate"], item["func_name"], args, timeout_s=timeout_s)
    if outcome["kind"] == "timeout":
        return {"accepted": False, "stage": "timeout", "reason": outcome["detail"]}
    if outcome["kind"] == "runner_error":
        return {"accepted": False, "stage": "runner_error", "reason": outcome["detail"]}
    violated, detail = check_fn(args, outcome)
    if violated:
        return {"accepted": True, "stage": "invariant_violated", "reason": detail}
    return {"accepted": False, "stage": "invariant_ok", "reason": detail}


def fa_adversarial_payloads(checker_id: str) -> List[Any]:
    """Adversarial edge-case payloads (type confusion, empty, '//', CRLF, bounds) for FA testing."""
    common: List[Any] = [
        None,
        "not_a_list",
        [],
        [10**50],
        [True],
        [""],
        [" "],
        ["//"],
        ["///etc/passwd"],
        ["\r\n"],
        ["\t\x00"],
    ]
    specific: Dict[str, List[Any]] = {
        "quoted_header_valid": [["", True], ["", False], ["token", True], ["a\"b\\c", True], ["a b", False], ["\r\n", True], ["café", True]],
        "unquoted_header_valid": [[""], ["\"\""], ["\"abc\""], ["\"a\\\"b\""], ["plain"], ["\"unterminated"], ["\""]],
        "measure_table_nonneg": [[[]], [[["a", "b"]]], [[["", ""], ["hello", "world"]]], [[["x", "y" * 300]]]],
        "join_options_valid": [[[]], [["-a", "--all"]], [["/h", "--help"]], [["-x", "/x", "plain"]], [[""]]],
        "url_quote_str": [["", True], ["", False], ["a/b c", True], ["a/b c", False], ["café", True], ["100%", False]],
        "dot_segments_clean": [[""], ["/"], ["//"], ["."], [".."], ["/a/b/../c/./d"], ["a/b/../../.."], ["/.."], ["/."], ["///a/../b"]],
        "take_len": [[0, []], [0, [1, 2]], [3, [1, 2, 3, 4]], [10, [1, 2]], [-1, [1, 2]], [True, [1, 2]]],
        "dotproduct_exact": [[[], []], [[1, 2], [3, 4]], [[1, 2, 3], [4]], [[-5, 0, 5], [2, 99, -2]], [[True], [1]]],
        "camel2under_lower": [[""], ["BasicParseTest"], ["already_under"], ["HTTPServer"], ["A"], ["123abc"]],
        "ordinalize_suffix": [[0], [1], [2], [3], [4], [11], [12], [13], [21], [22], [23], [111], [112], [113], [-1]],
        "label_length_bool": [[""], ["a"], ["a" * 63], ["a" * 64], ["a" * 100]],
        "hyphen_check": [[""], ["a"], ["-a"], ["a-"], ["ab--cd"], ["a-b-c"], ["xn--abc"]],
        "iso_to_gregorian": [[2024, 1, 1], [2024, 53, 7], [2024, 0, 1], [2024, 54, 1], [2024, 10, 0], [2024, 10, 8], [1, 1, 1], [9999, 1, 1]],
        "validate_bounds": [["()"], ["(]"], ["[)"], ["[]"], [""], [")("], ["[ ]"]],
        "slug_bool": [[""], ["my-slug-2134"], ["-bad"], ["bad-"], ["Bad"], ["a--b"], ["a.b"]],
        "mac_bool": [[""], ["01:23:45:67:ab:CD"], ["01-23-45-67-ab-CD"], ["01:23-45:67:ab:CD"], ["00:00:00:00:00"], ["zz:zz:zz:zz:zz:zz"]],
        "td_microseconds": [[0, 0, 0], [1, 2, 3], [-1, 0, 0], [100000, 86399, 999999], [100001, 0, 0]],
        "path_escape_none": [["/", "a"], ["//", "etc/passwd"], ["///tmp", "../etc/passwd"], ["/srv/app", "../etc/passwd"], ["/srv/app", "/etc/passwd"], ["/srv/app", "ok/file.txt"], ["/srv/app", "a\\b"], ["/srv/app", "a\x00b"]],
    }
    return common + specific.get(checker_id, [])
