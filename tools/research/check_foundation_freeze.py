#!/usr/bin/env python3
"""Machine-checkable verifier for the Lean Foundation v1 Freeze specification.

Reads `_process/FOUNDATION-FREEZE-v1.json` and inspects live repository state:
  - Tier A core receipt (`becoming-verification.json`): status, toolchain,
    `core_compiles_from_prelude`, strict two-way set equality across live transitive
    Lean imports (`import` / `public import` / `meta import`), `core_closure`,
    audited `modules[]`, `source_paths`, and `source_sha256`; `kernel_checked=True`;
    exact `theorem`-kind declaration counts and exact namespace-qualified top-level
    non-private declaration coverage (including `«...»` identifiers) against live
    source; byte-exact SHA-256 hashing (`read_bytes()`); `0` nonempty authored axioms;
    flagship modules; and `market_names` debt.
  - Tier B periphery manifest (`periphery-manifest.json`): configured exact entry/layer/Mathlib split, unique `(module, source, receipt)` 1-to-1 bindings,
    explicit `bridge_module` or validated nested schema-3 package ownership, valid
    JSON-object receipts, and exact `source_paths == source_sha256` freshness (`0` stale).
  - Tier C runtime/auditor/replay/tamper paths: all configured artifacts exist.
  - Completion criterion (`COVERAGE.json` / `COMPLETION.md`): K1-K7 met with `0` findings.
  - Open-frontier 3-bucket classification: locks exact 3 canonical buckets (no missing
    and no extra unclassified buckets), parses `08-METHOD.md#open-items-ranked` items,
    titles, and classes directly, rejects missing/extra mappings, and resolves all
    `bucket_entry_ids`.
  - Flagship & surgery-tracked Lean files: comment-, raw-string- (`r#"..."#`), and
    string-stripped scan for forbidden tokens (`sorry`, `admit`, `native_decide`),
    Unicode/mapsto/paren-aware hollow `fun (_ : Unit) => (_root_.True)` firewalls
    (without false-positiving on `True -> False`), and depth-0 header-checked,
    non-trivial (`!= :(True)` and `!= :(_root_.True)`), mutually exclusive,
    receipt-backed `EndogenousDetectionRace` Part C promotion status.

Strictly `-O`-safe: uses explicit conditionals (zero `assert` statements).
Outputs structured JSON to stdout.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any
import unicodedata

sys.dont_write_bytecode = True
if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.research.lean_receipts import normalize_sources

DEFAULT_SPEC_REL = "_process/FOUNDATION-FREEZE-v1.json"

CANONICAL_BUCKETS = (
    "outside_lean_by_theorem",
    "deferred_post_v1",
    "empirical_crack_maintenance_channel",
)

_LEAN_ID_EXTRA = (
    "\u03a2\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f"
    "\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    "\U0001d400-\U0001d7ff"
)
_CHAR_LIT_PAT = (
    r"(?<![\w.!?»"
    + _LEAN_ID_EXTRA
    + r"])'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|[^\n])|[^'\\\n])'"
)
_STRIP_NEXT = {
    "code": re.compile(
        _CHAR_LIT_PAT
        + r'|«[^»]*»|--|/-|(?<![\w.\'!?«»'
        + _LEAN_ID_EXTRA
        + r'])r#*"|(?<![\w.\'!?«»'
        + _LEAN_ID_EXTRA
        + r'])(?:s|f|println)!(?=\s|/-|--|")|"|[{}]'
    ),
    "str": re.compile(r'"'),
    "interp_str": re.compile(r'["{]'),
    "comment": re.compile(r"/-|-/"),
}

_DECL_NAME_RE = re.compile(
    r"\b(?:theorem|lemma|def|structure|inductive)\s+((?:«[^»]+»|[\w\'.])+)"
)
_DECL_MODS = r"(?:@\[[^\]]+\]\s+|(?:protected|local|scoped|noncomputable|partial|unsafe)\s+)*"
_LEAN_TOKEN = r"(?:«[^»]+»|[\w\'.!?])+"
_SCOPE_KW_LOOKAHEAD = (
    r"(?!(?:namespace|section|end|theorem|lemma|def|abbrev|structure|inductive|class|"
    r"instance|axiom|opaque|open|variable|universe|import|private|protected|local|scoped|"
    r"noncomputable|partial|unsafe|set_option|attribute|mutual|where|deriving|example|#|@\[)\b)"
)
_SCOPE_SEP = r"(?:[ \t]+|(?:[ \t]*\r?\n)+[ \t]+)"
_SCOPE_DECL_SCAN_RE = re.compile(
    r"^[ \t]*(?:"
    r"(namespace)" + _SCOPE_SEP + r"(" + _LEAN_TOKEN + r")"
    r"|(?:noncomputable\s+)?(section)(?:" + _SCOPE_SEP + _SCOPE_KW_LOOKAHEAD + r"(" + _LEAN_TOKEN + r"))?(?=[ \t]*$)"
    r"|(end)(?:" + _SCOPE_SEP + _SCOPE_KW_LOOKAHEAD + r"(" + _LEAN_TOKEN + r"))?(?=[ \t]*$)"
    r"|(?:" + _DECL_MODS + r")(theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque)\s+(" + _LEAN_TOKEN + r")(?=\s|[:(\[{⦃]|$)"
    r"|(?:" + _DECL_MODS + r")instance(?:\s*\(\s*priority\s*:=[^)]+\))?\s+(" + _LEAN_TOKEN + r")(?=\s|[:(\[{⦃]|$)"
    r")",
    re.M,
)
_EXACT_NON_BECOMING_PATHS = {
    "GenerativeCore": "GenerativeCore.lean",
    "RelationalRenewal": "deeper/RelationalRenewal.lean",
    "InquirySufficiency": "inquiry-root/sufficiency/InquirySufficiency.lean",
}
_NEXT_DECL_BOUNDARY_RE = re.compile(
    r"\n[ \t]*(?:@\[[^\]]+\]\s+|(?:protected|private|local|scoped|noncomputable|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|namespace|section|end)\b"
)
_LEAN_IDENT_RE = re.compile(r"(?:«[^»]+»|[\w\'!?]+)(?:\.(?:«[^»]+»|[\w\'!?]+))*")
_BINDER_IDENT_RE = re.compile(r"(?:«[^»]+»|[\w\'!?]+)")
_FUN_KW_RE = re.compile(r"(?<![\w.\'«»])(?:fun|λ)(?=\s|\()")
_SHOW_KW_RE = re.compile(r"(?<![\w.\'!?«»])show(?![\w.\'!?«»])")
_FROM_KW_RE = re.compile(r"(?<![\w.\'!?«»])from(?![\w.\'!?«»])")
_BY_EXACT_RE = re.compile(r"(?<![\w.\'!?«»])by\s+(?:exact|refine)\s+")
_ANY_AXIOM_DECL_RE = re.compile(
    r"«[^»]*»|(?<![\w.'!?«»])axiom\s+((?:«[^»]+»|[^\s:()\[\]{}⟨⟩⦃⦄,;«»])+)(?=\s|[:(\[{⦃]|$)"
)
_MODIFIER_LINE_RE = re.compile(
    r"^(?:@\[[^\]]+\]|private|protected|local|scoped|noncomputable|partial|unsafe|"
    r"(?:set_option|open|universe|variable|attribute)\b.*\bin)"
    r"(?:\s+(?:@\[[^\]]+\]|private|protected|local|scoped|noncomputable|partial|unsafe|"
    r"(?:set_option|open|universe|variable|attribute)\b.*\bin))*\s*$"
)
_PRIVATE_KW_RE = re.compile(r"(?<![\w.'«»])private(?![\w.'«»])")


def _has_preceding_private_modifier(stripped_src: str, match_start: int) -> bool:
    """Walk backwards across preceding modifier/attribute lines for a `private` modifier."""
    line_start = stripped_src.rfind("\n", 0, match_start)
    pos = line_start
    while pos > 0:
        prev_nl = stripped_src.rfind("\n", 0, pos)
        line = stripped_src[prev_nl + 1 : pos].strip()
        pos = prev_nl
        if not line:
            continue
        if not _MODIFIER_LINE_RE.match(line):
            break
        cleaned = re.sub(r"@\[[^\]]*\]", " ", line)
        if _PRIVATE_KW_RE.search(cleaned):
            return True
    return False
_ANCHOR_FIREWALL_RE = re.compile(
    r"(?:K6EthicsFirewallProp|masterSpine_cannot_entail_unrestricted|whole_becoming_master_theorem|seamLoop_metaethical_firewall)"
)
_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
    re.M,
)
_IDENT_CONT = set("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_\'.!?")
_COMPOUND_NEXT = ("→", "->", "∧", "∨", "↔", "/\\", "\\/", "=", "≠")


def _split_lean_name(name: str) -> tuple[str, ...]:
    """Split a Lean hierarchical name on dots outside `«...»`, preserving component boundaries."""
    comps: list[str] = []
    cur: list[str] = []
    in_guil = False
    for ch in name:
        if ch == "«":
            in_guil = True
        elif ch == "»":
            in_guil = False
        elif ch == "." and not in_guil:
            comps.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur or not comps:
        comps.append("".join(cur))
    return tuple(comps)


def _pop_lean_scope(
    stack: list[tuple[int, str, str | None, bool]],
    end_name: str | None,
) -> None:
    """Pop matching namespace/section frame(s) including compound `end A.B` closers."""
    if not stack:
        return
    if not end_name:
        top_gid = stack[-1][0]
        while stack and stack[-1][0] == top_gid:
            stack.pop()
        return
    e_comps = _split_lean_name(end_name)
    pos = len(stack) - 1
    e_idx = len(e_comps) - 1
    while pos >= 0 and e_idx >= 0:
        if stack[pos][2] == e_comps[e_idx]:
            e_idx -= 1
            pos -= 1
        else:
            break
    if e_idx < 0:
        del stack[pos + 1 :]
        return
    for idx in range(len(stack) - 1, -1, -1):
        if stack[idx][2] == e_comps[0]:
            del stack[idx:]
            return
    top_gid = stack[-1][0]
    while stack and stack[-1][0] == top_gid:
        stack.pop()


def _is_lean_true_ident(token: str) -> bool:
    return _split_lean_name(token) in (("True",), ("_root_", "True"))


def _blank_preserve_newlines(text: str) -> str:
    return "\n".join(" " * len(line) for line in text.split("\n"))


def _is_escaped_quote(src: str, pos: int) -> bool:
    bs = 0
    k = pos - 1
    while k >= 0 and src[k] == "\\":
        bs += 1
        k -= 1
    return (bs % 2) == 1


def strip_lean_comments(src: str) -> str:
    """Blank Lean comments (`--`, nested `/- ... -/`), raw/regular/interpolated strings, and char interiors."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    pending_interp = False
    stack: list[list[Any]] = []
    while i < n:
        if depth:
            state = "comment"
        elif stack and stack[-1][0] in ("str", "interp_str"):
            state = str(stack[-1][0])
        else:
            state = "code"
        match = _STRIP_NEXT[state].search(src, i)
        if match is None:
            in_text = bool(depth or (stack and stack[-1][0] in ("str", "interp_str")))
            out.append(_blank_preserve_newlines(src[i:]) if in_text else src[i:])
            break
        pos = match.start()
        mark = match.group()
        if state == "code" and pending_interp and src[i:pos].strip():
            pending_interp = False
        if depth:
            depth += 1 if mark == "/-" else -1
            out.append(_blank_preserve_newlines(src[i : pos + 2]))
            i = pos + 2
        elif state == "str":
            escaped = _is_escaped_quote(src, pos)
            out.append(_blank_preserve_newlines(src[i:pos]) + (" " if escaped else '"'))
            if not escaped:
                stack.pop()
            i = pos + 1
        elif state == "interp_str":
            escaped = _is_escaped_quote(src, pos)
            if escaped:
                out.append(_blank_preserve_newlines(src[i:pos]) + " ")
            elif mark == "{":
                out.append(_blank_preserve_newlines(src[i:pos]) + "{")
                stack.append(["interp_expr", 0])
            else:
                out.append(_blank_preserve_newlines(src[i:pos]) + '"')
                stack.pop()
            i = pos + 1
        elif mark.startswith("'"):
            pending_interp = False
            out.append(src[i:pos] + "'" + "_" * (len(mark) - 2) + "'")
            i = match.end()
        elif mark.startswith("«"):
            pending_interp = False
            out.append(src[i : match.end()])
            i = match.end()
        elif mark.startswith("r") and mark.endswith('"'):
            pending_interp = False
            num_hashes = len(mark) - 2
            term = '"' + "#" * num_hashes
            raw_end = src.find(term, pos + len(mark))
            if raw_end < 0:
                out.append(src[i : pos + len(mark)] + _blank_preserve_newlines(src[pos + len(mark) :]))
                break
            out.append(
                src[i : pos + len(mark)]
                + _blank_preserve_newlines(src[pos + len(mark) : raw_end])
                + term
            )
            i = raw_end + len(term)
        elif mark.endswith("!"):
            out.append(src[i : match.end()])
            pending_interp = True
            i = match.end()
        elif mark == '"':
            if not _is_escaped_quote(src, pos) and not (pos > 0 and src[pos - 1] == "'"):
                stack.append(["interp_str"] if pending_interp else ["str"])
            pending_interp = False
            out.append(src[i : pos + 1])
            i = pos + 1
        elif mark == "{":
            pending_interp = False
            if stack and stack[-1][0] == "interp_expr":
                stack[-1][1] += 1
            out.append(src[i : pos + 1])
            i = pos + 1
        elif mark == "}":
            pending_interp = False
            if stack and stack[-1][0] == "interp_expr":
                if stack[-1][1] == 0:
                    stack.pop()
                else:
                    stack[-1][1] -= 1
            out.append(src[i : pos + 1])
            i = pos + 1
        elif mark == "/-":
            depth = 1
            out.append(src[i:pos] + "  ")
            i = pos + 2
        else:
            eol = src.find("\n", pos)
            if eol < 0:
                eol = n
            out.append(src[i:pos] + " " * (eol - pos))
            i = eol
    return "".join(out)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_json(path: Path, label: str, errors: list[str]) -> dict[str, Any] | None:
    if not path.is_file():
        errors.append(f"missing {label}: {path.as_posix()}")
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        errors.append(f"malformed {label}: {exc}")
        return None
    if not isinstance(data, dict):
        errors.append(f"invalid {label}: root must be a JSON object")
        return None
    return data


def _find_bar(spec: dict[str, Any], bar_id: str) -> dict[str, Any]:
    for entry in spec.get("freeze_bar") or []:
        if isinstance(entry, dict) and entry.get("id") == bar_id:
            return entry
    return {}


def _parse_ranked_open_items_from_method(
    method_path: Path,
    base_errors: list[str],
) -> dict[int, tuple[str, str]]:
    if not method_path.is_file():
        base_errors.append(f"missing method chapter for ranked open items: {method_path.as_posix()}")
        return {}
    text = method_path.read_text(encoding="utf-8")
    start_anchor = '<a id="open-items-ranked"></a>'
    end_anchor = '<a id="further-proofs"></a>'
    start_idx = text.find(start_anchor)
    if start_idx < 0:
        base_errors.append(f"08-METHOD.md missing anchor {start_anchor}")
        return {}
    end_idx = text.find(end_anchor, start_idx)
    section = text[start_idx:end_idx] if end_idx > start_idx else text[start_idx:]
    parsed: dict[int, tuple[str, str]] = {}
    for m in re.finditer(r"^\s*(\d+)\.\s+\*\*(.+?)\*\*\s*\(([^);]+)", section, re.M):
        parsed[int(m.group(1))] = (m.group(2).strip(), m.group(3).strip())
    if not parsed:
        base_errors.append("08-METHOD.md#open-items-ranked yielded 0 ranked numbered items")
    return parsed


def check_spec_and_open_frontier(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    charter_rel = paths_cfg.get("charter_markdown", "_process/FOUNDATION-FREEZE-v1.md")
    charter_path = repo_root / charter_rel
    charter_exists = charter_path.is_file()
    charter_ai_marked = False
    if not charter_exists:
        base_errors.append(f"missing charter markdown: {charter_rel}")
    else:
        charter_text = charter_path.read_text(encoding="utf-8")
        charter_ai_marked = "AI-written" in charter_text
        if not charter_ai_marked:
            base_errors.append(f"charter markdown missing AI-written notice: {charter_rel}")

    freeze_bar = spec.get("freeze_bar")
    bar_ids: list[str] = []
    if not isinstance(freeze_bar, list) or len(freeze_bar) != 5:
        base_errors.append(
            f"freeze_bar must define exactly 5 pillars, found {len(freeze_bar) if isinstance(freeze_bar, list) else type(freeze_bar).__name__}"
        )
    else:
        bar_ids = [b.get("id", "") for b in freeze_bar if isinstance(b, dict)]

    bar4 = _find_bar(spec, "bar_4_open_frontier_classification")
    cfg_buckets = bar4.get("required_buckets")
    if not isinstance(cfg_buckets, list) or set(cfg_buckets) != set(CANONICAL_BUCKETS):
        base_errors.append(
            f"bar_4 required_buckets must match canonical 3 buckets {list(CANONICAL_BUCKETS)}, got {cfg_buckets!r}"
        )
    required_buckets = list(CANONICAL_BUCKETS)

    method_rel = paths_cfg.get("method_chapter", "theories/becoming/chapters/08-METHOD.md")
    parsed_method_items = _parse_ranked_open_items_from_method(repo_root / method_rel, base_errors)

    cfg_items_raw = bar4.get("required_ranked_open_items")
    cfg_items: set[int] = set()
    if isinstance(cfg_items_raw, list):
        for x in cfg_items_raw:
            if isinstance(x, int):
                cfg_items.add(x)

    if parsed_method_items and cfg_items != set(parsed_method_items.keys()):
        base_errors.append(
            f"bar_4 required_ranked_open_items {sorted(cfg_items)} disagrees with 08-METHOD.md items {sorted(parsed_method_items.keys())}"
        )
    required_items = sorted(set(parsed_method_items.keys()) | cfg_items)

    open_frontier = spec.get("open_frontier")
    buckets_obj = open_frontier.get("buckets") if isinstance(open_frontier, dict) else None
    mapping_obj = open_frontier.get("ranked_open_items_mapping") if isinstance(open_frontier, dict) else None

    missing_buckets: list[str] = []
    empty_buckets: list[str] = []
    extra_buckets: list[str] = []
    bucket_counts: dict[str, int] = {}
    entry_id_to_bucket: dict[str, str] = {}
    if not isinstance(buckets_obj, dict):
        base_errors.append("open_frontier.buckets missing or not an object")
        missing_buckets = list(required_buckets)
    else:
        extra_buckets = sorted(set(buckets_obj.keys()) - set(CANONICAL_BUCKETS))
        if extra_buckets:
            base_errors.append(
                f"open_frontier.buckets has unexpected extra bucket(s): {extra_buckets}"
            )
        for bname in required_buckets:
            if bname not in buckets_obj or not isinstance(buckets_obj[bname], dict):
                missing_buckets.append(bname)
                base_errors.append(f"open_frontier missing required bucket: {bname}")
                continue
            entries = buckets_obj[bname].get("entries")
            if not isinstance(entries, list) or len(entries) == 0:
                empty_buckets.append(bname)
                base_errors.append(f"open_frontier bucket has no entries: {bname}")
                bucket_counts[bname] = 0
            else:
                bucket_counts[bname] = len(entries)
                for entry in entries:
                    eid = entry.get("id") if isinstance(entry, dict) else None
                    if not isinstance(eid, str) or not eid:
                        base_errors.append(f"open_frontier bucket {bname} contains entry without string 'id'")
                    elif eid in entry_id_to_bucket:
                        base_errors.append(f"open_frontier duplicate bucket entry id {eid!r}")
                    else:
                        entry_id_to_bucket[eid] = bname

    missing_items: list[int] = []
    extra_mapping_keys: list[str] = []
    invalid_item_buckets: list[str] = []
    unresolved_bucket_entry_ids: list[str] = []
    valid_bucket_set = set(required_buckets)
    if not isinstance(mapping_obj, dict):
        base_errors.append("open_frontier.ranked_open_items_mapping missing or not an object")
        missing_items = list(required_items)
    else:
        expected_key_strs = {str(n) for n in required_items}
        extra_mapping_keys = sorted(set(mapping_obj.keys()) - expected_key_strs)
        if extra_mapping_keys:
            base_errors.append(
                f"open_frontier.ranked_open_items_mapping has unexpected extra key(s): {extra_mapping_keys}"
            )
        for item_num in required_items:
            key = str(item_num)
            info = mapping_obj.get(key)
            if not isinstance(info, dict):
                missing_items.append(int(item_num))
                base_errors.append(f"open_frontier missing classification for 08-METHOD ranked item {item_num}")
                continue
            if item_num in parsed_method_items:
                exp_title, exp_cls = parsed_method_items[item_num]
                if info.get("title") != exp_title:
                    base_errors.append(
                        f"open_frontier item {item_num} title {info.get('title')!r} != 08-METHOD {exp_title!r}"
                    )
                if info.get("class_in_08_method") != exp_cls:
                    base_errors.append(
                        f"open_frontier item {item_num} class {info.get('class_in_08_method')!r} != 08-METHOD {exp_cls!r}"
                    )

            primary = info.get("primary_bucket")
            if primary not in valid_bucket_set:
                invalid_item_buckets.append(f"{item_num}:{primary!r}")
                base_errors.append(
                    f"open_frontier item {item_num} has invalid primary_bucket {primary!r}"
                )
            sec_buckets = info.get("secondary_buckets") or []
            if not isinstance(sec_buckets, list):
                base_errors.append(f"open_frontier item {item_num} secondary_buckets must be a list")
                sec_buckets = []
            for sec in sec_buckets:
                if sec not in valid_bucket_set:
                    invalid_item_buckets.append(f"{item_num}:{sec!r}")
                    base_errors.append(
                        f"open_frontier item {item_num} has invalid secondary_bucket {sec!r}"
                    )

            entry_ids = info.get("bucket_entry_ids")
            if not isinstance(entry_ids, list) or not entry_ids:
                base_errors.append(f"open_frontier item {item_num} has empty/missing bucket_entry_ids")
                unresolved_bucket_entry_ids.append(f"{item_num}:<empty>")
            else:
                mapped_buckets_for_item: set[str] = set()
                for eid in entry_ids:
                    if not isinstance(eid, str) or eid not in entry_id_to_bucket:
                        unresolved_bucket_entry_ids.append(f"{item_num}:{eid!r}")
                        base_errors.append(
                            f"open_frontier item {item_num} references unknown bucket_entry_id {eid!r}"
                        )
                    else:
                        mapped_buckets_for_item.add(entry_id_to_bucket[eid])
                if primary in valid_bucket_set and primary not in mapped_buckets_for_item:
                    base_errors.append(
                        f"open_frontier item {item_num} primary_bucket {primary!r} has no matching id in bucket_entry_ids"
                    )
                for sec in sec_buckets:
                    if sec in valid_bucket_set and sec not in mapped_buckets_for_item:
                        base_errors.append(
                            f"open_frontier item {item_num} secondary_bucket {sec!r} has no matching id in bucket_entry_ids"
                        )

    return {
        "charter_exists": charter_exists,
        "charter_ai_marked": charter_ai_marked,
        "freeze_bar_count": len(bar_ids),
        "freeze_bar_ids": bar_ids,
        "required_buckets": required_buckets,
        "bucket_entry_counts": bucket_counts,
        "missing_buckets": missing_buckets,
        "empty_buckets": empty_buckets,
        "extra_buckets": extra_buckets,
        "method_parsed_items_count": len(parsed_method_items),
        "ranked_open_items_expected": len(required_items),
        "ranked_open_items_missing": missing_items,
        "extra_mapping_keys": extra_mapping_keys,
        "invalid_item_buckets": invalid_item_buckets,
        "unresolved_bucket_entry_ids": unresolved_bucket_entry_ids,
    }


def _load_and_strip_cached(
    src_file: Path,
    byte_sha_cache: dict[Path, str],
    stripped_cache: dict[Path, str],
) -> tuple[str, str]:
    if src_file not in stripped_cache:
        raw_bytes = src_file.read_bytes()
        byte_sha_cache[src_file] = hashlib.sha256(raw_bytes).hexdigest()
        stripped_cache[src_file] = strip_lean_comments(raw_bytes.decode("utf-8"))
    return byte_sha_cache[src_file], stripped_cache[src_file]


def _is_canonical_tier_a_path(mod_name: str, rel_path: str) -> bool:
    """Validate canonical source path mapping and reject `*-checks` / archive paths."""
    if not rel_path or rel_path.startswith("/"):
        return False
    parts = Path(rel_path).parts
    if any(p in ("..", ".") or p == "checks" or p.endswith("-checks") for p in parts):
        return False
    if mod_name in _EXACT_NON_BECOMING_PATHS:
        return rel_path == _EXACT_NON_BECOMING_PATHS[mod_name]
    tail = mod_name.replace(".", "/") + ".lean"
    if mod_name == "Becoming" or mod_name.startswith("Becoming."):
        return rel_path == f"becoming/{tail}"
    return rel_path == tail or rel_path.endswith("/" + tail)


def _compute_live_import_closure(
    lean_root: Path,
    roots: set[str],
    source_paths: dict[str, Any] | None,
    byte_sha_cache: dict[Path, str],
    stripped_cache: dict[Path, str],
) -> set[str]:
    seen = set(roots)
    queue = sorted(roots)
    while queue:
        mod = queue.pop()
        rel = source_paths.get(mod) if isinstance(source_paths, dict) else None
        if not isinstance(rel, str) or not _is_canonical_tier_a_path(mod, rel):
            rel = _EXACT_NON_BECOMING_PATHS.get(mod, "becoming/" + mod.replace(".", "/") + ".lean")
        src_file = lean_root / rel
        if not src_file.is_file():
            continue
        _sha, code = _load_and_strip_cached(src_file, byte_sha_cache, stripped_cache)
        for imp in _IMPORT_RE.findall(code):
            head = imp.split(".", 1)[0]
            if head in ("Init", "Std", "Lean"):
                continue
            if imp not in seen:
                seen.add(imp)
                queue.append(imp)
    return seen


def _find_missing_source_decls(
    mod_name: str,
    stripped_src: str,
    receipt_decl_names: set[str],
    source_axioms_out: dict[str, list[str]] | None = None,
) -> list[str]:
    rnames_tuples = {_split_lean_name(rn) for rn in receipt_decl_names}
    stack: list[tuple[int, str, str | None, bool]] = []
    missing: list[str] = []
    gid = 0
    for sm in _SCOPE_DECL_SCAN_RE.finditer(stripped_src):
        if sm.group(1) == "namespace":
            gid += 1
            for comp in _split_lean_name(sm.group(2)):
                stack.append((gid, "ns", comp, False))
        elif sm.group(3) == "section":
            gid += 1
            sec_name = sm.group(4)
            if sec_name:
                for comp in _split_lean_name(sec_name):
                    stack.append((gid, "sec", comp, False))
            else:
                stack.append((gid, "sec", None, False))
        elif sm.group(5) == "end":
            _pop_lean_scope(stack, sm.group(6))
        else:
            raw_tok = sm.group(8) or sm.group(9)
            if sm.group(9) and raw_tok == "where":
                continue
            comps = _split_lean_name(raw_tok)
            if comps and comps[0] == "_root_":
                full = comps[1:]
            else:
                ns_parts = [comp for _, kind, comp, _ in stack if kind == "ns" and comp is not None]
                full = tuple(ns_parts) + comps
            fq_name = ".".join(full)
            if sm.group(7) == "axiom" and source_axioms_out is not None:
                source_axioms_out[fq_name] = ["<source-axiom>"]
            if _has_preceding_private_modifier(stripped_src, sm.start()):
                continue
            if full not in rnames_tuples:
                missing.append(f"{mod_name}:{fq_name}")
    if source_axioms_out is not None:
        for axm in _ANY_AXIOM_DECL_RE.finditer(stripped_src):
            if axm.group(1) is None:
                continue
            tok = ".".join(_split_lean_name(axm.group(1)))
            if tok not in source_axioms_out and not any(k.endswith("." + tok) for k in source_axioms_out):
                source_axioms_out[tok] = ["<source-axiom>"]
    return missing


def _load_producer_core_modules(producer_path: Path, base_errors: list[str]) -> set[str] | None:
    """Extract the literal top-level `CORE` module list from `check_becoming.py` without executing it."""
    try:
        src = producer_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(producer_path))
    except (OSError, SyntaxError, UnicodeDecodeError) as exc:
        base_errors.append(f"Tier A failed to parse producer script {producer_path.as_posix()}: {exc}")
        return None
    for node in tree.body:
        val_node = None
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "CORE" for t in node.targets):
            val_node = node.value
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.target.id == "CORE":
            val_node = node.value
        if val_node is not None:
            try:
                val = ast.literal_eval(val_node)
            except (ValueError, SyntaxError) as exc:
                base_errors.append(f"Tier A producer script CORE is not a literal list: {exc}")
                return None
            if not isinstance(val, list) or not val or not all(isinstance(x, str) and x for x in val):
                base_errors.append("Tier A producer script CORE must be a nonempty list of module strings")
                return None
            return set(val)
    base_errors.append(f"Tier A producer script missing top-level CORE assignment: {producer_path.as_posix()}")
    return None


def check_tier_a_core(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
    post_surgery_gaps: list[str],
) -> tuple[dict[str, Any], dict[str, set[str]]]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    verif_rel = paths_cfg.get(
        "core_verification",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json",
    )
    verif_path = repo_root / verif_rel
    lean_root = verif_path.parent.parent
    data = _load_json(verif_path, "Tier A becoming-verification.json", base_errors)
    if data is None:
        return (
            {
                "path": verif_rel,
                "present": False,
                "status": None,
                "core_compiles_from_prelude": None,
                "nonempty_authored_axioms_count": None,
                "stale_source_count": None,
            },
            {},
        )

    bar1 = _find_bar(spec, "bar_1_six_seam_loop")
    bar2 = _find_bar(spec, "bar_2_subtraction_honesty_surgery")
    bar3 = _find_bar(spec, "bar_3_three_tier_contracts")
    tier_a_cfg = bar3.get("tier_a") if isinstance(bar3.get("tier_a"), dict) else {}
    required_core = list(bar1.get("required_core_modules") or [])

    status = data.get("status")
    if tier_a_cfg.get("require_status_passed", True) and status != "passed":
        base_errors.append(f"Tier A verification status is {status!r}, expected 'passed'")

    prelude_ok = data.get("core_compiles_from_prelude")
    if tier_a_cfg.get("require_core_compiles_from_prelude", True) and prelude_ok is not True:
        base_errors.append(f"Tier A core_compiles_from_prelude is {prelude_ok!r}, expected True")

    expected_toolchain = tier_a_cfg.get("expected_toolchain", "leanprover/lean4:v4.30.0-rc2")
    toolchain = data.get("toolchain")
    if expected_toolchain and toolchain != expected_toolchain:
        base_errors.append(f"Tier A toolchain is {toolchain!r}, expected {expected_toolchain!r}")

    req_kernel = tier_a_cfg.get("required_kernel_modules") or []
    receipt_kernel = data.get("kernel_modules")
    if req_kernel:
        if not isinstance(receipt_kernel, list) or sorted(str(x) for x in receipt_kernel) != sorted(str(x) for x in req_kernel):
            base_errors.append("Tier A becoming-verification.json kernel_modules != required_kernel_modules")

    core_modules = data.get("core_modules")
    if not isinstance(core_modules, list) or not core_modules:
        base_errors.append("Tier A becoming-verification.json missing nonempty 'core_modules' list")
        core_set: set[str] = set()
    else:
        core_set = {str(m) for m in core_modules if isinstance(m, str) and m}

    producer_rel = tier_a_cfg.get("producer_script")
    producer_core_set: set[str] | None = None
    if isinstance(producer_rel, str) and producer_rel:
        producer_path = repo_root / producer_rel
        if not producer_path.is_file():
            base_errors.append(f"Tier A missing producer_script: {producer_rel}")
        else:
            producer_core_set = _load_producer_core_modules(producer_path, base_errors)
    elif (verif_path.parent / "check_becoming.py").is_file():
        producer_core_set = _load_producer_core_modules(verif_path.parent / "check_becoming.py", base_errors)

    if producer_core_set is not None and core_set != producer_core_set:
        missing_prod = sorted(producer_core_set - core_set)
        extra_prod = sorted(core_set - producer_core_set)
        base_errors.append(
            f"Tier A core_modules != check_becoming.py CORE (missing={missing_prod[:5]}, extra={extra_prod[:5]})"
        )

    closure_modules = data.get("core_closure")
    if not isinstance(closure_modules, list) or not closure_modules:
        base_errors.append("Tier A becoming-verification.json missing nonempty 'core_closure' list")
        closure_set: set[str] = set()
    else:
        closure_set = {str(m) for m in closure_modules if isinstance(m, str) and m}
        if not core_set.issubset(closure_set):
            base_errors.append("Tier A core_modules is not a subset of core_closure")

    nonempty_authored: dict[str, dict[str, list[str]]] = {}
    top_nonempty = data.get("non_empty_axiom_dependencies")
    if isinstance(top_nonempty, dict) and top_nonempty:
        nonempty_authored["<top_level>"] = {
            str(k): list(v) if isinstance(v, list) else [str(v)]
            for k, v in top_nonempty.items()
            if v
        }

    modules_list = data.get("modules")
    total_theorems = 0
    total_declarations = 0
    reported_modules: set[str] = set()
    decls_by_module: dict[str, set[str]] = {}
    incomplete_axiom_modules: list[str] = []
    theorem_count_mismatches: list[str] = []

    if not isinstance(modules_list, list) or not modules_list:
        base_errors.append("Tier A becoming-verification.json missing nonempty 'modules' list")
    else:
        for idx, mod_entry in enumerate(modules_list):
            if not isinstance(mod_entry, dict):
                base_errors.append(f"Tier A modules[{idx}] is not a JSON object")
                continue
            mod_name = mod_entry.get("module")
            if not isinstance(mod_name, str) or not mod_name:
                base_errors.append(f"Tier A modules[{idx}] missing valid 'module' string")
                continue
            if mod_name in reported_modules:
                base_errors.append(f"Tier A duplicate module entry: {mod_name}")
                continue
            reported_modules.add(mod_name)

            if mod_entry.get("kernel_checked") is not True:
                base_errors.append(f"Tier A module {mod_name} does not record kernel_checked=True")

            thms = mod_entry.get("theorems")
            decls = mod_entry.get("declarations")
            ax_deps = mod_entry.get("axiom_dependencies")
            if not isinstance(decls, list):
                base_errors.append(f"Tier A module {mod_name} missing 'declarations' list")
                continue
            if mod_name != "Becoming" and len(decls) == 0:
                base_errors.append(f"Tier A non-barrel module {mod_name} has 0 declarations")

            thm_decl_count = sum(
                1 for d_item in decls if isinstance(d_item, dict) and d_item.get("kind") == "theorem"
            )
            if not isinstance(thms, int) or thm_decl_count != thms:
                theorem_count_mismatches.append(f"{mod_name}(reported={thms},decls={thm_decl_count})")
            else:
                total_theorems += thms

            if not isinstance(ax_deps, dict):
                base_errors.append(f"Tier A module {mod_name} missing 'axiom_dependencies' object")
                continue

            total_declarations += len(decls)
            mod_decl_names: set[str] = set()
            missing_ax_for_mod = False
            for d_item in decls:
                d_name = d_item.get("name") if isinstance(d_item, dict) else (d_item if isinstance(d_item, str) else None)
                if not isinstance(d_name, str) or not d_name:
                    missing_ax_for_mod = True
                    continue
                mod_decl_names.add(d_name)
                if d_name not in ax_deps or not isinstance(ax_deps[d_name], list):
                    missing_ax_for_mod = True
                if isinstance(d_item, dict) and d_item.get("kind") == "axiom":
                    nonempty_authored.setdefault(mod_name, {})[d_name] = ["<authored-axiom>"]
            if missing_ax_for_mod:
                incomplete_axiom_modules.append(mod_name)

            decls_by_module[mod_name] = mod_decl_names
            bad = {
                str(decl): list(axs)
                for decl, axs in ax_deps.items()
                if isinstance(axs, list) and len(axs) > 0
            }
            if bad:
                nonempty_authored[mod_name] = bad

    if theorem_count_mismatches:
        base_errors.append(
            f"Tier A theorem count mismatch between 'theorems' and theorem-kind declarations: {theorem_count_mismatches[:5]}"
        )
    if incomplete_axiom_modules:
        base_errors.append(
            f"Tier A incomplete declaration axiom_dependencies in {len(incomplete_axiom_modules)} module(s): {incomplete_axiom_modules[:5]}"
        )

    source_paths = data.get("source_paths")
    source_sha256 = data.get("source_sha256")
    byte_sha_cache: dict[Path, str] = {}
    stripped_cache: dict[Path, str] = {}

    live_bfs_closure = _compute_live_import_closure(
        lean_root,
        core_set,
        source_paths if isinstance(source_paths, dict) else None,
        byte_sha_cache,
        stripped_cache,
    )

    kernel_closed = True
    if req_kernel:
        req_kernel_set = {str(m) for m in req_kernel}
        live_kernel_closure = _compute_live_import_closure(
            lean_root,
            req_kernel_set,
            source_paths if isinstance(source_paths, dict) else None,
            byte_sha_cache,
            stripped_cache,
        )
        if live_kernel_closure != req_kernel_set:
            kernel_closed = False
            extra_k = sorted(live_kernel_closure - req_kernel_set)
            base_errors.append(
                f"Tier A L0 kernel is not closed under imports (extra={extra_k[:5]})"
            )

    if closure_set != live_bfs_closure:
        missing_bfs = sorted(live_bfs_closure - closure_set)
        extra_bfs = sorted(closure_set - live_bfs_closure)
        base_errors.append(
            f"Tier A core_closure != live import closure (missing={missing_bfs[:5]}, extra={extra_bfs[:5]})"
        )

    if reported_modules != live_bfs_closure:
        missing_rep = sorted(live_bfs_closure - reported_modules)
        extra_rep = sorted(reported_modules - live_bfs_closure)
        base_errors.append(
            f"Tier A modules[] != live import closure (missing={missing_rep[:5]}, extra={extra_rep[:5]})"
        )

    max_allowed = int(tier_a_cfg.get("max_nonempty_authored_axioms", 0))

    missing_core_modules = [m for m in required_core if m not in core_set]
    if missing_core_modules:
        base_errors.append(
            f"Tier A missing required flagship core module(s): {missing_core_modules}"
        )

    stale_sources: list[str] = []
    missing_source_decls: list[str] = []
    if not isinstance(source_paths, dict) or not source_paths:
        base_errors.append("Tier A becoming-verification.json missing nonempty 'source_paths' map")
    elif not isinstance(source_sha256, dict) or not source_sha256:
        base_errors.append("Tier A becoming-verification.json missing nonempty 'source_sha256' map")
    else:
        if set(source_paths.keys()) != live_bfs_closure:
            stale_sources.append(f"source_paths_mismatch:{len(live_bfs_closure ^ set(source_paths.keys()))}")
        if set(source_sha256.keys()) != live_bfs_closure:
            stale_sources.append(f"source_sha256_mismatch:{len(live_bfs_closure ^ set(source_sha256.keys()))}")
        lean_root_resolved = lean_root.resolve()
        seen_resolved_paths: dict[Path, str] = {}
        for mod, rel_path in sorted(source_paths.items()):
            if not isinstance(rel_path, str) or not rel_path:
                stale_sources.append(f"invalid-path:{mod}")
                continue
            canon_ok = _is_canonical_tier_a_path(mod, rel_path)
            src_file = lean_root / rel_path
            resolved_src = src_file.resolve()
            if not canon_ok or not resolved_src.is_relative_to(lean_root_resolved):
                stale_sources.append(f"noncanonical-path:{mod}:{rel_path}")
                continue
            if resolved_src in seen_resolved_paths:
                stale_sources.append(
                    f"aliased-path:{mod}:{rel_path}=={seen_resolved_paths[resolved_src]}"
                )
                continue
            seen_resolved_paths[resolved_src] = mod
            if not src_file.is_file():
                stale_sources.append(f"missing-file:{rel_path}")
            else:
                live_sha, stripped_src = _load_and_strip_cached(
                    src_file, byte_sha_cache, stripped_cache
                )
                if live_sha != source_sha256.get(mod):
                    stale_sources.append(f"stale:{rel_path}")
                rnames = decls_by_module.get(mod, set())
                src_ax: dict[str, list[str]] = {}
                missing_source_decls.extend(
                    _find_missing_source_decls(mod, stripped_src, rnames, source_axioms_out=src_ax)
                )
                if src_ax:
                    nonempty_authored.setdefault(mod, {}).update(src_ax)
        if stale_sources:
            base_errors.append(
                f"Tier A core has {len(stale_sources)} missing/stale/mismatched source hash(es): {stale_sources[:5]}"
            )
        if missing_source_decls:
            base_errors.append(
                f"Tier A receipt modules[] missing {len(missing_source_decls)} source declaration(s): {missing_source_decls[:5]}"
            )

    nonempty_decl_count = sum(len(v) for v in nonempty_authored.values())
    if nonempty_decl_count > max_allowed:
        base_errors.append(
            f"Tier A has {nonempty_decl_count} declaration(s) with nonempty authored axiom dependencies "
            f"(modules: {sorted(nonempty_authored.keys())})"
        )

    market_names = data.get("market_names")
    market_dict = market_names if isinstance(market_names, dict) else {}
    unpinned_targets = bar2.get("unpinned_market_names_debt") or []
    remaining_unpinned_market = [name for name in unpinned_targets if name in market_dict]
    if remaining_unpinned_market:
        post_surgery_gaps.append(
            f"unpinned market_names debt still present in core receipt: {remaining_unpinned_market}"
        )

    report = {
        "path": verif_rel,
        "present": True,
        "status": status,
        "utc": data.get("utc"),
        "toolchain": toolchain,
        "retained_run": data.get("retained_run"),
        "core_compiles_from_prelude": prelude_ok,
        "kernel_module_count": len(receipt_kernel) if isinstance(receipt_kernel, list) else 0,
        "kernel_closed": kernel_closed,
        "core_module_count": len(core_set),
        "producer_core_count": len(producer_core_set) if producer_core_set is not None else None,
        "closure_module_count": len(closure_set),
        "live_bfs_closure_count": len(live_bfs_closure),
        "reported_module_count": len(reported_modules),
        "total_theorems": total_theorems,
        "total_declarations": total_declarations,
        "nonempty_authored_axioms_count": nonempty_decl_count,
        "nonempty_authored_axioms": nonempty_authored,
        "missing_required_core_modules": missing_core_modules,
        "stale_source_count": len(stale_sources),
        "stale_sources": stale_sources,
        "missing_source_decls_count": len(missing_source_decls),
        "missing_source_decls": missing_source_decls,
        "market_names_total": len(market_dict),
        "remaining_unpinned_market_names": remaining_unpinned_market,
    }
    return report, decls_by_module


def check_tier_b_periphery(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    manifest_rel = paths_cfg.get(
        "periphery_manifest",
        "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    )
    manifest_path = repo_root / manifest_rel
    lean_root = manifest_path.parent
    data = _load_json(manifest_path, "Tier B periphery-manifest.json", base_errors)
    if data is None:
        return {
            "path": manifest_rel,
            "present": False,
            "total": 0,
            "stale_count": None,
            "stale": [],
        }

    bar3 = _find_bar(spec, "bar_3_three_tier_contracts")
    tier_a_cfg = bar3.get("tier_a") if isinstance(bar3.get("tier_a"), dict) else {}
    tier_b_cfg = bar3.get("tier_b") if isinstance(bar3.get("tier_b"), dict) else {}
    count_mode = str(tier_b_cfg.get("count_mode", "exact"))
    if count_mode not in ("exact", "at_least", "dynamic"):
        base_errors.append(
            f"Tier B invalid count_mode {count_mode!r}; expected 'exact', 'at_least', or 'dynamic'"
        )
    expected_exact = int(tier_b_cfg.get("expected_entries", tier_b_cfg.get("expected_min_entries", 19)))
    max_stale = int(tier_b_cfg.get("max_stale_entries", 0))
    expected_mathlib = tier_b_cfg.get("expected_mathlib_entries", 17)
    expected_non_mathlib = tier_b_cfg.get("expected_non_mathlib_entries", 2)
    req_mothers_raw = tier_b_cfg.get("required_mother_modules")
    required_mother_modules = [str(m) for m in req_mothers_raw] if isinstance(req_mothers_raw, list) else []
    require_unified_tc = bool(tier_b_cfg.get("require_unified_toolchain", False))
    expected_tc = tier_a_cfg.get("expected_toolchain", "leanprover/lean4:v4.30.0-rc2")
    expected_layers = tier_b_cfg.get("expected_layers") if isinstance(tier_b_cfg.get("expected_layers"), dict) else None

    if require_unified_tc and data.get("toolchain") != expected_tc:
        base_errors.append(
            f"Tier B periphery-manifest.json toolchain is {data.get('toolchain')!r}, expected {expected_tc!r}"
        )

    entries = data.get("modules")
    if not isinstance(entries, list):
        base_errors.append("Tier B periphery-manifest.json missing 'modules' list")
        return {
            "path": manifest_rel,
            "present": True,
            "total": 0,
            "stale_count": None,
            "stale": [],
        }

    if count_mode == "dynamic":
        if len(entries) == 0:
            base_errors.append("Tier B periphery-manifest.json has 0 entries in dynamic mode")
    elif count_mode == "at_least":
        if len(entries) < expected_exact:
            base_errors.append(
                f"Tier B periphery-manifest.json has {len(entries)} entries, expected at least {expected_exact}"
            )
    elif len(entries) != expected_exact:
        base_errors.append(
            f"Tier B periphery-manifest.json has {len(entries)} entries, expected exactly {expected_exact}"
        )

    audits: list[dict[str, Any]] = []
    stale_modules: list[str] = []
    duplicate_modules: list[str] = []
    seen_modules: set[str] = set()
    seen_sources: set[str] = set()
    seen_receipts: set[str] = set()
    mathlib_count = 0
    non_mathlib_count = 0
    layer_counts: dict[str, int] = {}

    for entry in entries:
        if not isinstance(entry, dict):
            base_errors.append("Tier B periphery manifest contains non-object entry")
            continue
        mod_name = entry.get("module")
        if not isinstance(mod_name, str) or not mod_name:
            base_errors.append("Tier B periphery manifest contains entry without string 'module'")
            continue
        if mod_name in seen_modules:
            duplicate_modules.append(mod_name)
            base_errors.append(f"Tier B periphery manifest has duplicate module entry: {mod_name}")
            continue
        seen_modules.add(mod_name)

        if entry.get("mathlib") is True:
            mathlib_count += 1
        elif entry.get("mathlib") is False:
            non_mathlib_count += 1
        else:
            base_errors.append(f"Tier B periphery manifest module {mod_name} missing boolean 'mathlib' flag")

        layer_name = entry.get("layer")
        if isinstance(layer_name, str) and layer_name:
            layer_counts[layer_name] = layer_counts.get(layer_name, 0) + 1
        elif expected_layers is not None:
            base_errors.append(f"Tier B periphery manifest module {mod_name} missing 'layer' string")

        entry_tc = entry.get("toolchain")
        if require_unified_tc and entry_tc != expected_tc:
            base_errors.append(
                f"Tier B periphery manifest module {mod_name} toolchain is {entry_tc!r}, expected {expected_tc!r}"
            )

        receipt_rel = entry.get("receipt")
        own_rel = entry.get("source")
        problems: list[str] = []
        status = None
        utc = None

        if not isinstance(own_rel, str) or not own_rel:
            problems.append("missing source path in manifest")
        elif own_rel in seen_sources:
            problems.append(f"duplicate manifest source path: {own_rel}")
        else:
            seen_sources.add(own_rel)

        if not isinstance(receipt_rel, str) or not receipt_rel:
            problems.append("missing receipt path in manifest")
        elif receipt_rel in seen_receipts:
            problems.append(f"duplicate manifest receipt path: {receipt_rel}")
        else:
            seen_receipts.add(receipt_rel)
            receipt_path = lean_root / receipt_rel
            if not receipt_path.is_file():
                problems.append(f"missing receipt: {receipt_rel}")
            else:
                parse_ok = True
                try:
                    rdata = json.loads(receipt_path.read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError) as exc:
                    problems.append(f"malformed receipt: {exc}")
                    rdata = None
                    parse_ok = False
                if parse_ok and not isinstance(rdata, dict):
                    problems.append("receipt root must be a JSON object")
                elif isinstance(rdata, dict):
                    try:
                        rdata = normalize_sources(rdata, mod_name, own_rel)
                    except ValueError as exc:
                        problems.append(str(exc))
                    status = rdata.get("status")
                    utc = rdata.get("utc")
                    if status != "passed":
                        problems.append(f"status={status!r}")
                    if require_unified_tc and rdata.get("toolchain") != expected_tc:
                        problems.append(f"receipt toolchain={rdata.get('toolchain')!r} != {expected_tc!r}")
                    if "bridge_module" in rdata:
                        receipt_owner = rdata.get("bridge_module")
                    else:
                        receipt_owner = rdata.get("package") or rdata.get("target")
                    if receipt_owner != mod_name:
                        problems.append(
                            f"receipt bridge_module={receipt_owner!r} != {mod_name!r}"
                        )
                    rmods = rdata.get("modules")
                    if isinstance(rmods, list) and len(rmods) > 0:
                        rmod_names = {m.get("module") for m in rmods if isinstance(m, dict)}
                        if mod_name not in rmod_names:
                            problems.append(f"module {mod_name!r} absent from receipt modules[]")
                    elif isinstance(rmods, dict) and len(rmods) > 0 and all(isinstance(v, dict) for v in rmods.values()):
                        if rdata.get("package") != mod_name and mod_name not in rmods:
                            problems.append(f"module {mod_name!r} absent from receipt modules{{}}")
                    else:
                        problems.append("receipt missing nonempty 'modules' list")
                    expected_hashes = rdata.get("source_sha256")
                    source_paths = rdata.get("source_paths")
                    if (
                        not isinstance(expected_hashes, dict)
                        or not isinstance(source_paths, dict)
                        or len(source_paths) == 0
                    ):
                        problems.append("receipt missing nonempty source_sha256/source_paths")
                    else:
                        if set(source_paths.keys()) != set(expected_hashes.keys()):
                            problems.append(
                                f"receipt source_paths keys != source_sha256 keys (diff={len(set(source_paths.keys()) ^ set(expected_hashes.keys()))})"
                            )
                        if isinstance(own_rel, str) and own_rel and source_paths.get(mod_name) != own_rel:
                            problems.append(
                                f"receipt source_paths[{mod_name!r}]={source_paths.get(mod_name)!r} != manifest source {own_rel!r}"
                            )
                        for dep_mod, dep_rel in source_paths.items():
                            if not isinstance(dep_rel, str) or not dep_rel:
                                problems.append(f"invalid source_paths entry for {dep_mod}")
                                continue
                            dep_file = lean_root / dep_rel
                            if not dep_file.is_file():
                                problems.append(f"missing {dep_rel}")
                            else:
                                live_sha = sha256_file(dep_file)
                                if live_sha != expected_hashes.get(dep_mod):
                                    kind = "own-source" if dep_rel == own_rel else "dependency"
                                    problems.append(f"stale {kind}: {dep_rel}")

        is_stale = bool(problems)
        if is_stale:
            stale_modules.append(mod_name)
        audits.append(
            {
                "module": mod_name,
                "status": status,
                "utc": utc,
                "stale": is_stale,
                "problems": problems,
            }
        )

    if count_mode == "dynamic":
        if mathlib_count <= 0:
            base_errors.append(f"Tier B periphery has {mathlib_count} Mathlib modules in dynamic mode")
        if non_mathlib_count <= 0:
            base_errors.append(f"Tier B periphery has {non_mathlib_count} non-Mathlib modules in dynamic mode")
        if not duplicate_modules and (mathlib_count + non_mathlib_count) != len(entries):
            base_errors.append(
                f"Tier B periphery split ({mathlib_count} + {non_mathlib_count}) != total {len(entries)}"
            )
        missing_mothers = [m for m in required_mother_modules if m not in seen_modules]
        if missing_mothers:
            base_errors.append(
                f"Tier B periphery missing required mother module(s): {missing_mothers}"
            )
    elif count_mode == "at_least":
        if mathlib_count < int(expected_mathlib):
            base_errors.append(
                f"Tier B periphery has {mathlib_count} Mathlib modules, expected at least {int(expected_mathlib)}"
            )
        if non_mathlib_count < int(expected_non_mathlib):
            base_errors.append(
                f"Tier B periphery has {non_mathlib_count} non-Mathlib modules, expected at least {int(expected_non_mathlib)}"
            )
        if not duplicate_modules and (mathlib_count + non_mathlib_count) != len(entries):
            base_errors.append(
                f"Tier B periphery split ({mathlib_count} + {non_mathlib_count}) != total {len(entries)}"
            )
    else:
        if mathlib_count != int(expected_mathlib):
            base_errors.append(
                f"Tier B periphery has {mathlib_count} Mathlib modules, expected exactly {int(expected_mathlib)}"
            )
        if non_mathlib_count != int(expected_non_mathlib):
            base_errors.append(
                f"Tier B periphery has {non_mathlib_count} non-Mathlib modules, expected exactly {int(expected_non_mathlib)}"
            )

    if len(stale_modules) > max_stale:
        base_errors.append(
            f"Tier B periphery has {len(stale_modules)} stale/failing module(s): {stale_modules}"
        )

    if expected_layers is not None:
        exp_norm = {str(k): int(v) for k, v in expected_layers.items()}
        if count_mode == "dynamic":
            unknown_layers = sorted(set(layer_counts) - set(exp_norm))
            if unknown_layers:
                base_errors.append(f"Tier B unexpected layer name(s): {unknown_layers}")
        elif count_mode == "at_least":
            unknown_layers = sorted(set(layer_counts) - set(exp_norm))
            if unknown_layers:
                base_errors.append(f"Tier B unexpected layer name(s): {unknown_layers}")
            short_layers = {
                k: (layer_counts.get(k, 0), v)
                for k, v in exp_norm.items()
                if layer_counts.get(k, 0) < v
            }
            if short_layers:
                base_errors.append(
                    f"Tier B layer counts below floor: {short_layers} (got {layer_counts}, floor {exp_norm})"
                )
        elif layer_counts != exp_norm:
            base_errors.append(
                f"Tier B layer counts {layer_counts} != expected {exp_norm}"
            )

    return {
        "path": manifest_rel,
        "present": True,
        "count_mode": count_mode,
        "total": len(entries),
        "unique_modules": len(seen_modules),
        "duplicate_modules": duplicate_modules,
        "mathlib_count": mathlib_count,
        "non_mathlib_count": non_mathlib_count,
        "layer_counts": layer_counts,
        "stale_count": len(stale_modules),
        "stale": stale_modules,
        "modules": audits,
    }


def check_lake_workspace(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    """Validate unified single-toolchain Lake workspace and lean-architecture.json."""
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    bar3 = _find_bar(spec, "bar_3_three_tier_contracts")
    tier_a_cfg = bar3.get("tier_a") if isinstance(bar3.get("tier_a"), dict) else {}
    expected_tc = tier_a_cfg.get("expected_toolchain", "leanprover/lean4:v4.30.0-rc2")

    tc_rel = paths_cfg.get("lean_toolchain")
    lake_rel = paths_cfg.get("lakefile")
    arch_rel = paths_cfg.get("lean_architecture")
    if not (tc_rel or lake_rel or arch_rel):
        return {"checked": False}

    present: dict[str, bool] = {}
    for key, rel in (("lean_toolchain", tc_rel), ("lakefile", lake_rel), ("lean_architecture", arch_rel)):
        if isinstance(rel, str) and rel:
            p = repo_root / rel
            present[key] = p.is_file()
            if not p.is_file():
                base_errors.append(f"Lake workspace missing {key}: {rel}")

    if isinstance(tc_rel, str) and tc_rel and (repo_root / tc_rel).is_file():
        tc_val = (repo_root / tc_rel).read_text(encoding="utf-8").strip()
        if tc_val != expected_tc:
            base_errors.append(f"Workspace lean-toolchain is {tc_val!r}, expected {expected_tc!r}")
        becoming_tc = (repo_root / tc_rel).parent / "becoming/lean-toolchain"
        if becoming_tc.is_file():
            b_val = becoming_tc.read_text(encoding="utf-8").strip()
            if b_val != expected_tc:
                base_errors.append(f"becoming/lean-toolchain is {b_val!r}, expected {expected_tc!r}")
        lake_manifest = (repo_root / tc_rel).parent / "lake-manifest.json"
        present["lake_manifest"] = lake_manifest.is_file()
        if not lake_manifest.is_file():
            base_errors.append(f"Lake workspace missing lake-manifest.json beside {tc_rel}")

    if isinstance(arch_rel, str) and arch_rel and (repo_root / arch_rel).is_file():
        arch = _load_json(repo_root / arch_rel, "lean-architecture.json", base_errors)
        if isinstance(arch, dict):
            if arch.get("toolchain") != expected_tc:
                base_errors.append(
                    f"lean-architecture.json toolchain is {arch.get('toolchain')!r}, expected {expected_tc!r}"
                )
            req_k = tier_a_cfg.get("required_kernel_modules")
            if isinstance(req_k, list) and req_k:
                arch_k = arch.get("kernel_modules")
                if not isinstance(arch_k, list) or sorted(str(x) for x in arch_k) != sorted(str(x) for x in req_k):
                    base_errors.append("lean-architecture.json kernel_modules != required_kernel_modules")

    return {"checked": True, "present": present, "expected_toolchain": expected_tc}


def check_tier_c_paths(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    bar3 = _find_bar(spec, "bar_3_three_tier_contracts")
    tier_c_cfg = bar3.get("tier_c") if isinstance(bar3.get("tier_c"), dict) else {}

    missing_paths: list[str] = []
    checked_paths: list[str] = []

    for key, expect_dir in (
        ("runtime_dir", True),
        ("evidence_replay_dir", True),
        ("recognition_auditor", False),
    ):
        rel = tier_c_cfg.get(key)
        if not isinstance(rel, str) or not rel:
            missing_paths.append(f"{key}:<missing>")
            base_errors.append(f"Tier C config missing {key}")
            continue
        checked_paths.append(rel)
        target = repo_root / rel
        ok = target.is_dir() if expect_dir else target.is_file()
        if not ok:
            missing_paths.append(rel)
            base_errors.append(f"Tier C missing path ({key}): {rel}")

    tamper_suites = tier_c_cfg.get("tamper_suites")
    if not isinstance(tamper_suites, list) or not tamper_suites:
        missing_paths.append("tamper_suites:<empty>")
        base_errors.append("Tier C config missing nonempty tamper_suites list")
        tamper_suites = []
    else:
        for rel in tamper_suites:
            if not isinstance(rel, str) or not rel:
                missing_paths.append(f"tamper_suite:{rel!r}")
                base_errors.append(f"Tier C invalid tamper_suite path: {rel!r}")
                continue
            checked_paths.append(rel)
            if not (repo_root / rel).is_file():
                missing_paths.append(rel)
                base_errors.append(f"Tier C missing tamper_suite file: {rel}")

    return {
        "checked_count": len(checked_paths),
        "tamper_suites_count": len(tamper_suites),
        "missing_paths": missing_paths,
    }


def check_completion(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
) -> dict[str, Any]:
    paths_cfg = spec.get("paths") if isinstance(spec.get("paths"), dict) else {}
    cov_rel = paths_cfg.get("coverage_json", "theories/becoming/results/completion/COVERAGE.json")
    comp_rel = paths_cfg.get("completion_md", "theories/becoming/results/completion/COMPLETION.md")

    cov_data = _load_json(repo_root / cov_rel, "COVERAGE.json", base_errors)
    rows_total = 0
    unproved_rows: list[str] = []
    if cov_data is not None:
        rows = cov_data.get("rows")
        if not isinstance(rows, list) or not rows:
            base_errors.append("COVERAGE.json missing nonempty 'rows' list")
        else:
            rows_total = len(rows)
            for row in rows:
                if not isinstance(row, dict):
                    base_errors.append("COVERAGE.json contains non-object row")
                    continue
                if row.get("status") != "proved":
                    unproved_rows.append(str(row.get("id", "<unknown>")))
                if not row.get("declarations"):
                    base_errors.append(f"COVERAGE.json row {row.get('id')!r} has no declarations")
                if not row.get("records"):
                    base_errors.append(f"COVERAGE.json row {row.get('id')!r} has no records")
            if unproved_rows:
                base_errors.append(f"COVERAGE.json has non-proved row(s): {unproved_rows}")

    bar5 = _find_bar(spec, "bar_5_full_gate_and_cross_model_verification")
    required_k = bar5.get("required_k_criteria") or ["K1", "K2", "K3", "K4", "K5", "K6", "K7"]
    comp_path = repo_root / comp_rel
    k_status: dict[str, dict[str, Any]] = {}
    if not comp_path.is_file():
        base_errors.append(f"missing COMPLETION.md: {comp_rel}")
    else:
        comp_text = comp_path.read_text(encoding="utf-8")
        row_re = re.compile(r"^\|\s*(K[1-7])\s*\|\s*[^|]+\|\s*(yes|no)\s*\|\s*(\d+)\s*\|$", re.M)
        for m in row_re.finditer(comp_text):
            k_status[m.group(1)] = {"met": m.group(2) == "yes", "findings": int(m.group(3))}
        for k in required_k:
            info = k_status.get(k)
            if info is None:
                base_errors.append(f"COMPLETION.md missing summary row for {k}")
            elif not info["met"] or info["findings"] != 0:
                base_errors.append(
                    f"COMPLETION.md criterion {k} not clean: met={info['met']}, findings={info['findings']}"
                )

    return {
        "coverage_path": cov_rel,
        "completion_path": comp_rel,
        "coverage_rows": rows_total,
        "unproved_rows": unproved_rows,
        "k_criteria": k_status,
    }


_CALL_OPEN_DELIMS = {"(": ")", "{": "}", "[": "]", "⟨": "⟩", "⦃": "⦄"}
_CALL_CLOSE_DELIMS = set(_CALL_OPEN_DELIMS.values())
_CALL_STOP_2 = (":=", "->", "/\\", "\\/", "=>")
_CALL_STOP_1 = set(",∧∨↔→|)]}⟩⦄;=≠:↦")
_CALL_LAMBDA_STOP_2 = (":=", "->", "/\\", "\\/")
_CALL_LAMBDA_STOP_1 = set(",∧∨↔→|)]}⟩⦄;=≠")
_CALL_STOP_WORDS = (
    "by",
    "where",
    "in",
    "then",
    "else",
    "with",
    "do",
    "have",
    "let",
    "show",
    "from",
    "calc",
    "match",
    "if",
)
_CALL_STOP_WORD_RE = re.compile(
    r"(?:" + "|".join(_CALL_STOP_WORDS) + r")(?!(?:[\w'.]|«))"
)


def _skip_guillemet(code_only: str, pos: int, limit: int) -> int:
    """Advance past an atomic `«...»` identifier within `code_only[pos:limit]`."""
    end = code_only.find("»", pos + 1, limit)
    return end + 1 if end >= 0 else limit


def _unwrap_span_parens(code_only: str, start: int, end: int) -> tuple[int, int]:
    """Trim whitespace and matching outer `( ... )` wrappers within `code_only[start:end]`."""
    s, e = start, end
    while s < e and code_only[s].isspace():
        s += 1
    while e > s and code_only[e - 1].isspace():
        e -= 1
    while e - s >= 2 and code_only[s] == "(" and code_only[e - 1] == ")":
        depth = 0
        matched = True
        idx = s
        while idx < e:
            ch = code_only[idx]
            if ch == "«":
                idx = _skip_guillemet(code_only, idx, e)
                continue
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx != e - 1:
                    matched = False
                    break
            idx += 1
        if not matched or depth != 0:
            break
        s += 1
        e -= 1
        while s < e and code_only[s].isspace():
            s += 1
        while e > s and code_only[e - 1].isspace():
            e -= 1
    return s, e


_ANCHOR_LAW_SPECS: dict[str, tuple[str, tuple[str, ...], tuple[str, ...]]] = {
    "K6EthicsFirewallProp": (
        "MasterLaw",
        ("_p", "_f", "MasterLaw"),
        ("Pos", "F", "_p", "_f", "D", "MasterLaw"),
    ),
    "masterSpine_cannot_entail_unrestricted": (
        "MasterLaw",
        ("MasterLaw", "p", "f", "holds"),
        ("Pos", "F", "D", "MasterLaw", "p", "f", "d", "holds"),
    ),
    "seamLoop_metaethical_firewall": (
        "SeamLaw",
        ("p", "f", "SeamLaw", "holds", "sig", "outside"),
        ("Pos", "F", "D", "p", "f", "SeamLaw", "d", "holds", "sig", "region", "outside"),
    ),
}


def _at_call_stop(code_only: str, pos: int, lambda_mode: bool = False) -> bool:
    if lambda_mode and code_only.startswith("=>", pos):
        return False
    stop_2 = _CALL_LAMBDA_STOP_2 if lambda_mode else _CALL_STOP_2
    stop_1 = _CALL_LAMBDA_STOP_1 if lambda_mode else _CALL_STOP_1
    for tok in stop_2:
        if code_only.startswith(tok, pos):
            return True
    if code_only[pos] in stop_1:
        return True
    prev_ok = pos == 0 or (not code_only[pos - 1] in _IDENT_CONT and code_only[pos - 1] != "»")
    if prev_ok and _CALL_STOP_WORD_RE.match(code_only, pos):
        return True
    return False


_ANCHOR_WRAPPER_EXPR_INTRODUCERS = frozenset(
    {
        "by",
        "exact",
        "have",
        "let",
        "show",
        "in",
        "then",
        "else",
        "return",
        "do",
        "from",
        "not",
        "where",
        "with",
    }
)


_NON_IDENT_UNICODE = frozenset(
    "λΠΣ∀∃→←↔∧∨¬↦≠≤≥⟨⟩⦃⦄«»×∘∙∈∉⊆⊇∩∪⊢⊨≃≈≡⊕⊗▸◂·•…"
)


def _is_ident_char(ch: str) -> bool:
    if ch in _IDENT_CONT:
        return True
    cp = ord(ch)
    if cp < 128 or ch in _NON_IDENT_UNICODE:
        return False
    if 0x2100 <= cp <= 0x214F or 0x1D400 <= cp <= 0x1D7FF:
        return True
    cat = unicodedata.category(ch)
    return cat[0] in ("L", "N") or cat == "Pc"


def _find_next_decl_boundary(code_only: str, start: int) -> int:
    """Find next top-level declaration boundary outside `«...»` guillemet spans."""
    n = len(code_only)
    pos = start
    while pos < n:
        ch = code_only[pos]
        if ch == "«":
            pos = _skip_guillemet(code_only, pos, n)
            continue
        if ch == "\n" and _NEXT_DECL_BOUNDARY_RE.match(code_only, pos):
            return pos
        pos += 1
    return n


def _count_anchor_wrapper_parens(code_only: str, head_start: int) -> int:
    """Count unmatched `(` wrapping an anchor partial application rather than an outer call arg."""
    open_count = 0
    idx = head_start - 1
    while idx >= 0:
        if code_only[idx].isspace():
            idx -= 1
            continue
        if code_only[idx] == "(":
            open_count += 1
            idx -= 1
            continue
        break
    if open_count == 0:
        return 0
    prev = idx
    if prev >= 0 and (_is_ident_char(code_only[prev]) or code_only[prev] in "»)]}⟩⦄"):
        w_start = prev
        while w_start > 0 and _is_ident_char(code_only[w_start - 1]):
            w_start -= 1
        word = code_only[w_start : prev + 1]
        if _is_ident_char(code_only[prev]) and word in _ANCHOR_WRAPPER_EXPR_INTRODUCERS:
            return open_count
        return open_count - 1
    return open_count


_RAW_STR_START_RE = re.compile(r"(?<![\w.'!?«»" + _LEAN_ID_EXTRA + r'])r#*"')
_INTERP_STR_START_RE = re.compile(
    r"(?<![\w.'!?«»" + _LEAN_ID_EXTRA + r'])(?:s|f|println)!\s*"'
)


def _skip_interp_string(code_only: str, pos: int, end_limit: int) -> int:
    """Advance past an interpolated string body `..."` supporting nested `{ ... }` expressions."""
    istack: list[list[Any]] = [["interp_str"]]
    while pos < end_limit and istack:
        top = istack[-1]
        c = code_only[pos]
        if top[0] == "interp_str":
            if c == "{" and not _is_escaped_quote(code_only, pos):
                istack.append(["interp_expr", 0])
            elif c == '"' and not _is_escaped_quote(code_only, pos):
                istack.pop()
            pos += 1
        else:
            if c == "«":
                pos = _skip_guillemet(code_only, pos, end_limit)
            elif (raw_m := _RAW_STR_START_RE.match(code_only, pos)) is not None:
                num_hashes = len(raw_m.group(0)) - 2
                term = '"' + "#" * num_hashes
                raw_end = code_only.find(term, raw_m.end(), end_limit)
                pos = raw_end + len(term) if raw_end >= 0 else end_limit
            elif (im := _INTERP_STR_START_RE.match(code_only, pos)) is not None:
                istack.append(["interp_str"])
                pos = im.end()
            elif c == '"':
                pos += 1
                while pos < end_limit:
                    if code_only[pos] == '"' and not _is_escaped_quote(code_only, pos):
                        pos += 1
                        break
                    pos += 1
            elif c == "{":
                top[1] += 1
                pos += 1
            elif c == "}":
                if top[1] == 0:
                    istack.pop()
                else:
                    top[1] -= 1
                pos += 1
            else:
                pos += 1
    return pos


def _iter_anchor_call_arg_spans(
    code_only: str,
    start: int,
    max_close_wrappers: int = 0,
) -> list[tuple[int, int]]:
    """Extract direct curried argument spans `[start, end)` following a firewall anchor call."""
    end_limit = _find_next_decl_boundary(code_only, start)
    args: list[tuple[int, int]] = []
    wrappers_left = max_close_wrappers
    after_pipe = False
    pos = start
    while pos < end_limit:
        while pos < end_limit and code_only[pos].isspace():
            pos += 1
        if pos < end_limit and code_only[pos] == ")" and wrappers_left > 0:
            wrappers_left -= 1
            after_pipe = False
            pos += 1
            continue
        if (
            pos < end_limit
            and wrappers_left > 0
            and code_only[pos] == ":"
            and not code_only.startswith(":=", pos)
        ):
            pos += 1
            tstack: list[str] = []
            while pos < end_limit:
                c = code_only[pos]
                if c == "«":
                    pos = _skip_guillemet(code_only, pos, end_limit)
                elif tstack:
                    if c in _CALL_OPEN_DELIMS:
                        tstack.append(_CALL_OPEN_DELIMS[c])
                    elif c == tstack[-1]:
                        tstack.pop()
                    pos += 1
                elif c in _CALL_OPEN_DELIMS:
                    tstack.append(_CALL_OPEN_DELIMS[c])
                    pos += 1
                elif c == ")":
                    pos += 1
                    wrappers_left -= 1
                    break
                elif c in _CALL_CLOSE_DELIMS:
                    break
                else:
                    pos += 1
            after_pipe = False
            continue
        if pos < end_limit and code_only.startswith("<|", pos):
            after_pipe = True
            pos += 2
            continue
        if pos < end_limit and code_only[pos] == "$":
            after_pipe = True
            pos += 1
            continue
        allow_pipe_kw = after_pipe
        after_pipe = False
        pipe_show = _SHOW_KW_RE.match(code_only, pos) if allow_pipe_kw else None
        pipe_by = _BY_EXACT_RE.match(code_only, pos) if allow_pipe_kw else None
        if pos >= end_limit or (
            _at_call_stop(code_only, pos, lambda_mode=False)
            and not (pipe_show or pipe_by)
        ):
            break
        ch = code_only[pos]
        if ch == '"':
            arg_start = pos
            pos += 1
            while pos < end_limit:
                if code_only[pos] == '"' and not _is_escaped_quote(code_only, pos):
                    pos += 1
                    break
                pos += 1
            args.append((arg_start, pos))
        elif (raw_m := _RAW_STR_START_RE.match(code_only, pos)) is not None:
            arg_start = pos
            num_hashes = len(raw_m.group(0)) - 2
            term = '"' + "#" * num_hashes
            raw_end = code_only.find(term, raw_m.end(), end_limit)
            pos = raw_end + len(term) if raw_end >= 0 else end_limit
            args.append((arg_start, pos))
        elif (interp_m := _INTERP_STR_START_RE.match(code_only, pos)) is not None:
            arg_start = pos
            pos = _skip_interp_string(code_only, interp_m.end(), end_limit)
            args.append((arg_start, pos))
        elif ch in _CALL_OPEN_DELIMS:
            arg_start = pos
            stack = [_CALL_OPEN_DELIMS[ch]]
            pos += 1
            while pos < end_limit and stack:
                c = code_only[pos]
                if c == "«":
                    pos = _skip_guillemet(code_only, pos, end_limit)
                    continue
                if c in _CALL_OPEN_DELIMS:
                    stack.append(_CALL_OPEN_DELIMS[c])
                elif c == stack[-1]:
                    stack.pop()
                pos += 1
            if stack:
                break
            args.append((arg_start, pos))
        elif _FUN_KW_RE.match(code_only, pos):
            arg_start = pos
            stack = []
            while pos < end_limit:
                c = code_only[pos]
                if c == "«":
                    pos = _skip_guillemet(code_only, pos, end_limit)
                    continue
                if stack:
                    if c in _CALL_OPEN_DELIMS:
                        stack.append(_CALL_OPEN_DELIMS[c])
                    elif c == stack[-1]:
                        stack.pop()
                    pos += 1
                    continue
                if code_only.startswith("=>", pos):
                    pos += 2
                    continue
                if c in _CALL_OPEN_DELIMS:
                    stack.append(_CALL_OPEN_DELIMS[c])
                    pos += 1
                    continue
                if _at_call_stop(code_only, pos, lambda_mode=True):
                    break
                pos += 1
            args.append((arg_start, pos))
            break
        elif pipe_show is not None:
            arg_start = pos
            stack = []
            saw_from = False
            while pos < end_limit:
                c = code_only[pos]
                if c == "«":
                    pos = _skip_guillemet(code_only, pos, end_limit)
                    continue
                if stack:
                    if c in _CALL_OPEN_DELIMS:
                        stack.append(_CALL_OPEN_DELIMS[c])
                    elif c == stack[-1]:
                        stack.pop()
                    pos += 1
                    continue
                if c in _CALL_OPEN_DELIMS:
                    stack.append(_CALL_OPEN_DELIMS[c])
                    pos += 1
                    continue
                if not saw_from:
                    fm_kw = _FROM_KW_RE.match(code_only, pos)
                    if fm_kw and (pos == arg_start or not _is_ident_char(code_only[pos - 1])):
                        saw_from = True
                        pos = fm_kw.end()
                        continue
                    if c in _CALL_CLOSE_DELIMS or c in ",;":
                        break
                    pos += 1
                    continue
                if code_only.startswith("=>", pos):
                    pos += 2
                    continue
                if _at_call_stop(code_only, pos, lambda_mode=True):
                    break
                pos += 1
            args.append((arg_start, pos))
            break
        elif pipe_by is not None:
            arg_start = pos
            pos = pipe_by.end()
            stack = []
            while pos < end_limit:
                c = code_only[pos]
                if c == "«":
                    pos = _skip_guillemet(code_only, pos, end_limit)
                    continue
                if stack:
                    if c in _CALL_OPEN_DELIMS:
                        stack.append(_CALL_OPEN_DELIMS[c])
                    elif c == stack[-1]:
                        stack.pop()
                    pos += 1
                    continue
                if code_only.startswith("=>", pos):
                    pos += 2
                    continue
                if c in _CALL_OPEN_DELIMS:
                    stack.append(_CALL_OPEN_DELIMS[c])
                    pos += 1
                    continue
                if _at_call_stop(code_only, pos, lambda_mode=True):
                    break
                pos += 1
            args.append((arg_start, pos))
            break
        else:
            arg_start = pos
            while pos < end_limit:
                c = code_only[pos]
                if c == "«":
                    pos = _skip_guillemet(code_only, pos, end_limit)
                    continue
                if c == '"':
                    close_q = code_only.find('"', pos + 1, end_limit)
                    pos = close_q + 1 if close_q >= 0 else end_limit
                    continue
                if c.isspace() or c in _CALL_OPEN_DELIMS or c in _CALL_CLOSE_DELIMS or c == "$":
                    break
                if code_only.startswith("<|", pos):
                    break
                if any(code_only.startswith(tok, pos) for tok in _CALL_STOP_2) or c in _CALL_STOP_1:
                    break
                pos += 1
            if pos == arg_start:
                break
            args.append((arg_start, pos))
    return args


def _unwrap_law_expr_span(code_only: str, start: int, end: int) -> tuple[int, int]:
    """Unwrap outer parens, trailing depth-0 `: Type` annotations, and `show ... from` / `by exact`."""
    s, e = start, end
    while True:
        s2, e2 = _unwrap_span_parens(code_only, s, e)
        changed = (s2, e2) != (s, e)
        s, e = s2, e2
        if s >= e or _FUN_KW_RE.match(code_only, s):
            break
        sm = _SHOW_KW_RE.match(code_only, s)
        if sm is not None:
            stack: list[str] = []
            idx = sm.end()
            from_end: int | None = None
            while idx < e:
                c = code_only[idx]
                if c == "«":
                    idx = _skip_guillemet(code_only, idx, e)
                elif stack:
                    if c in _CALL_OPEN_DELIMS:
                        stack.append(_CALL_OPEN_DELIMS[c])
                    elif c == stack[-1]:
                        stack.pop()
                    idx += 1
                elif c in _CALL_OPEN_DELIMS:
                    stack.append(_CALL_OPEN_DELIMS[c])
                    idx += 1
                else:
                    fm_kw = _FROM_KW_RE.match(code_only, idx)
                    if fm_kw is not None and not _is_ident_char(code_only[idx - 1]):
                        from_end = fm_kw.end()
                        break
                    idx += 1
            if from_end is not None and from_end <= e:
                s = from_end
                continue
        bm = _BY_EXACT_RE.match(code_only, s)
        if bm is not None and bm.end() <= e:
            s = bm.end()
            continue
        stack = []
        idx = s
        colon_pos: int | None = None
        while idx < e:
            c = code_only[idx]
            if c == "«":
                idx = _skip_guillemet(code_only, idx, e)
            elif stack:
                if c in _CALL_OPEN_DELIMS:
                    stack.append(_CALL_OPEN_DELIMS[c])
                elif c == stack[-1]:
                    stack.pop()
                idx += 1
            elif c in _CALL_OPEN_DELIMS:
                stack.append(_CALL_OPEN_DELIMS[c])
                idx += 1
            elif c == ":" and not code_only.startswith(":=", idx):
                colon_pos = idx
                break
            else:
                idx += 1
        if colon_pos is not None and colon_pos > s:
            e = colon_pos
            continue
        if not changed:
            break
    while s < e and code_only[s].isspace():
        s += 1
    while e > s and code_only[e - 1].isspace():
        e -= 1
    return s, e


def _split_named_arg(code_only: str, start: int, end: int) -> tuple[str, int, int] | None:
    """If `code_only[start:end]` is `<ident> := <expr>`, return `(name, rhs_start, end)`."""
    pos = start
    while pos < end and code_only[pos].isspace():
        pos += 1
    bm = _BINDER_IDENT_RE.match(code_only, pos)
    if bm is None or bm.end() >= end:
        return None
    name = ".".join(_split_lean_name(bm.group(0)))
    pos = bm.end()
    while pos < end and code_only[pos].isspace():
        pos += 1
    if not code_only.startswith(":=", pos) or pos + 2 > end:
        return None
    rhs_start = pos + 2
    while rhs_start < end and code_only[rhs_start].isspace():
        rhs_start += 1
    return (name, rhs_start, end)


def _extract_anchor_law_arg_span(
    anchor_name: str,
    code_only: str,
    am_start: int,
    am_end: int,
) -> tuple[int, int] | None:
    """Bind positional/named/implicit arguments to an anchor and return its law predicate span."""
    spec_entry = _ANCHOR_LAW_SPECS.get(anchor_name)
    if spec_entry is None:
        return None
    law_param, explicit_params, all_params = spec_entry
    k = am_start - 1
    while k >= 0 and (_is_ident_char(code_only[k]) or code_only[k] in "«»"):
        k -= 1
    at_prefixed = k >= 0 and code_only[k] == "@"
    head_start = k if at_prefixed else k + 1
    call_start = am_end + 1 if am_end < len(code_only) and code_only[am_end] == "»" else am_end
    wrapper_parens = _count_anchor_wrapper_parens(code_only, head_start)
    remaining = list(all_params if at_prefixed else explicit_params)
    bound: dict[str, tuple[int, int]] = {}
    for a_start, a_end in _iter_anchor_call_arg_spans(
        code_only,
        call_start,
        max_close_wrappers=wrapper_parens,
    ):
        opener = code_only[a_start]
        if opener in ("{", "⦃") and not at_prefixed:
            inner_s, inner_e = _unwrap_span_parens(code_only, a_start + 1, a_end - 1)
            named = _split_named_arg(code_only, inner_s, inner_e)
            if named is not None:
                name, rhs_s, rhs_e = named
                bound[name] = (rhs_s, rhs_e)
                if name in remaining:
                    remaining.remove(name)
            continue
        if opener == "(":
            in_s, in_e = _unwrap_span_parens(code_only, a_start, a_end)
            named = _split_named_arg(code_only, in_s, in_e)
            if named is not None:
                name, rhs_s, rhs_e = named
                bound[name] = (rhs_s, rhs_e)
                if name in remaining:
                    remaining.remove(name)
                continue
        if remaining:
            pname = remaining.pop(0)
            bound[pname] = (a_start, a_end)
    return bound.get(law_param)


def _is_lean_unit_ident(token: str) -> bool:
    return _split_lean_name(token) in (("Unit",), ("_root_", "Unit"))


def _match_hollow_unit_lambda(
    code_only: str,
    fun_pos: int,
    require_unit_type: bool = True,
) -> int | None:
    """Match `(fun|λ) (binder : Unit) => True` supporting arbitrary nested parens/spaces."""
    n = len(code_only)
    pos = fun_pos
    while pos < n and code_only[pos].isspace():
        pos += 1
    open_binder_parens = 0
    while pos < n and code_only[pos] == "(":
        open_binder_parens += 1
        pos += 1
        while pos < n and code_only[pos].isspace():
            pos += 1
    binder_m = _BINDER_IDENT_RE.match(code_only, pos)
    if binder_m is None:
        return None
    pos = binder_m.end()
    while pos < n and code_only[pos].isspace():
        pos += 1
    if pos < n and code_only[pos] == ":":
        pos += 1
        while pos < n and code_only[pos].isspace():
            pos += 1
        open_type_parens = 0
        while pos < n and code_only[pos] == "(":
            open_type_parens += 1
            pos += 1
            while pos < n and code_only[pos].isspace():
                pos += 1
        ident_m = _LEAN_IDENT_RE.match(code_only, pos)
        if ident_m is None or not _is_lean_unit_ident(ident_m.group(0)):
            return None
        after_unit = ident_m.end()
        if after_unit < n and (code_only[after_unit] in _IDENT_CONT or code_only[after_unit] == "«"):
            return None
        pos = after_unit
        for _ in range(open_type_parens):
            while pos < n and code_only[pos].isspace():
                pos += 1
            if pos >= n or code_only[pos] != ")":
                return None
            pos += 1
    elif require_unit_type:
        return None
    for _ in range(open_binder_parens):
        while pos < n and code_only[pos].isspace():
            pos += 1
        if pos >= n or code_only[pos] != ")":
            return None
        pos += 1
    while pos < n and code_only[pos].isspace():
        pos += 1
    if code_only.startswith("=>", pos):
        arrow_end = pos + 2
    elif code_only.startswith("↦", pos):
        arrow_end = pos + 1
    else:
        return None
    return _match_bare_true_body(code_only, arrow_end)


def _match_bare_true_body(code_only: str, body_start: int) -> int | None:
    """Match bare or parenthesized `True`/`_root_.True` (including guillemet spellings) after `=>`/`↦`."""
    n = len(code_only)
    pos = body_start
    while pos < n and code_only[pos].isspace():
        pos += 1
    open_parens = 0
    while pos < n and code_only[pos] == "(":
        open_parens += 1
        pos += 1
        while pos < n and code_only[pos].isspace():
            pos += 1
    ident_m = _LEAN_IDENT_RE.match(code_only, pos)
    if ident_m is None or not _is_lean_true_ident(ident_m.group(0)):
        return None
    after_true = ident_m.end()
    if after_true < n and (code_only[after_true] in _IDENT_CONT or code_only[after_true] == "«"):
        return None
    pos = after_true
    for _ in range(open_parens):
        while pos < n and code_only[pos].isspace():
            pos += 1
        if pos >= n or code_only[pos] != ")":
            return None
        pos += 1
    peek = pos
    while peek < n and code_only[peek].isspace():
        peek += 1
    for tok in _COMPOUND_NEXT:
        if code_only.startswith(tok, peek):
            return None
    return pos


def _unwrap_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx != len(s) - 1:
                    matched = False
                    break
        if not matched or depth != 0:
            break
        s = s[1:-1].strip()
    return s


def _find_top_level_decl_split(code_only: str, start: int) -> tuple[int, int] | None:
    """Walk from end of declaration name at bracket depth 0 to find (colon_idx, body_start_idx)."""
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    stack: list[str] = []
    colon_idx = -1
    idx = start
    n = len(code_only)
    while idx < n:
        ch = code_only[idx]
        if ch == "«":
            idx = _skip_guillemet(code_only, idx, n)
            continue
        if ch in pairs:
            stack.append(pairs[ch])
            idx += 1
            continue
        if stack:
            if ch == stack[-1]:
                stack.pop()
            idx += 1
            continue
        if ch == ":" and code_only.startswith(":=", idx):
            return (colon_idx, idx)
        if code_only.startswith("where", idx):
            prev_ok = idx == 0 or not (code_only[idx - 1].isalnum() or code_only[idx - 1] in "_'.")
            next_idx = idx + 5
            next_ok = next_idx >= n or not (code_only[next_idx].isalnum() or code_only[next_idx] in "_'.")
            if prev_ok and next_ok:
                return (colon_idx, idx)
        if ch == ":" and colon_idx < 0:
            colon_idx = idx
        idx += 1
    return None


def _is_trivial_true_decl(code_only: str, match_end: int) -> bool:
    split = _find_top_level_decl_split(code_only, match_end)
    if split is None:
        return True
    colon_idx, body_idx = split
    if colon_idx < 0:
        return True
    ret_type = _unwrap_outer_parens(code_only[colon_idx + 1 : body_idx])
    ident_m = _LEAN_IDENT_RE.fullmatch(ret_type)
    return bool(ident_m and _is_lean_true_ident(ident_m.group(0)))


def scan_flagship_lean_files(
    repo_root: Path,
    spec: dict[str, Any],
    base_errors: list[str],
    post_surgery_gaps: list[str],
    tier_a_decls_by_module: dict[str, set[str]],
) -> dict[str, Any]:
    bar1 = _find_bar(spec, "bar_1_six_seam_loop")
    bar2 = _find_bar(spec, "bar_2_subtraction_honesty_surgery")

    flagship_files = list(spec.get("flagship_lean_files") or [])
    tracked_files = list(bar2.get("surgery_tracked_lean_files") or flagship_files)
    all_scan_files: list[str] = []
    for rel in flagship_files + tracked_files:
        if rel not in all_scan_files:
            all_scan_files.append(rel)

    forbidden_tokens = bar2.get("forbidden_code_tokens") or ["sorry", "admit", "native_decide"]
    forbidden_re = re.compile(
        r"\b(" + "|".join(re.escape(tok) for tok in forbidden_tokens) + r")\b"
    )

    file_reports: list[dict[str, Any]] = []
    total_forbidden_hits = 0
    total_hollow_hits = 0
    hollow_files: list[str] = []

    for rel in all_scan_files:
        fpath = repo_root / rel
        if not fpath.is_file():
            base_errors.append(f"missing flagship/tracked Lean file: {rel}")
            file_reports.append({"path": rel, "exists": False, "forbidden_hits": [], "hollow_firewall_hits": []})
            continue
        raw_text = fpath.read_text(encoding="utf-8")
        code_only = strip_lean_comments(raw_text)
        code_lines = code_only.splitlines()

        f_hits: list[dict[str, Any]] = []
        for idx, line in enumerate(code_lines, start=1):
            for fm in forbidden_re.finditer(line):
                f_hits.append({"line": idx, "token": fm.group(1), "snippet": line.strip()[:160]})

        h_hits: list[dict[str, Any]] = []
        seen_ends: set[int] = set()
        for fm in _FUN_KW_RE.finditer(code_only):
            body_end = _match_hollow_unit_lambda(code_only, fm.end(), require_unit_type=True)
            if body_end is not None and body_end not in seen_ends:
                seen_ends.add(body_end)
                line_num = code_only.count("\n", 0, fm.start()) + 1
                collapsed = re.sub(r"\s+", " ", code_only[fm.start() : body_end]).strip()[:160]
                h_hits.append({"line": line_num, "snippet": collapsed})
        for am in _ANCHOR_FIREWALL_RE.finditer(code_only):
            law_span = _extract_anchor_law_arg_span(
                am.group(0), code_only, am.start(), am.end()
            )
            if law_span is None:
                continue
            a_start, a_end = law_span
            in_start, in_end = _unwrap_law_expr_span(code_only, a_start, a_end)
            fm = _FUN_KW_RE.match(code_only, in_start)
            if fm is None:
                continue
            body_end = _match_hollow_unit_lambda(code_only, fm.end(), require_unit_type=False)
            if (
                body_end is not None
                and body_end <= in_end
                and code_only[body_end:in_end].strip() == ""
                and body_end not in seen_ends
            ):
                seen_ends.add(body_end)
                line_num = code_only.count("\n", 0, fm.start()) + 1
                collapsed = re.sub(r"\s+", " ", code_only[am.start() : a_end]).strip()[:160]
                h_hits.append({"line": line_num, "snippet": collapsed})
        h_hits.sort(key=lambda h: h["line"])

        if f_hits:
            total_forbidden_hits += len(f_hits)
            base_errors.append(
                f"forbidden proof token(s) in {rel}: "
                + ", ".join(f"{h['token']}@L{h['line']}" for h in f_hits[:5])
            )
        if h_hits:
            total_hollow_hits += len(h_hits)
            hollow_files.append(rel)
            post_surgery_gaps.append(
                f"hollow firewall (`fun _ : Unit => True`) in {rel} at lines {[h['line'] for h in h_hits]}"
            )

        file_reports.append(
            {
                "path": rel,
                "exists": True,
                "is_flagship": rel in flagship_files,
                "forbidden_hits": f_hits,
                "hollow_firewall_hits": h_hits,
            }
        )

    part_c_cfg = bar1.get("part_c_target") if isinstance(bar1.get("part_c_target"), dict) else {}
    part_c_mod = str(part_c_cfg.get("module", "Becoming.EndogenousDetectionRace"))
    part_c_rel = part_c_cfg.get(
        "file",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean",
    )
    decl_patterns = part_c_cfg.get("promotion_declaration_patterns") or [
        r"\b(?:theorem|lemma|def|structure|inductive)\s+[\w']*(?:[Pp]artC|part_c|[Ee]ndogenousDiscovery|endogenous_discovery)[\w']*"
    ]
    allow_ns = bool(part_c_cfg.get("allow_part_c_namespace", True))
    allow_sec = bool(part_c_cfg.get("allow_part_c_section", True))
    reject_trivial = bool(part_c_cfg.get("reject_trivial_true_stub", True))
    require_receipt_decl = bool(part_c_cfg.get("require_in_core_receipt", True))

    raw_matched_decls: list[str] = []
    part_c_rejected_trivial: list[str] = []
    part_c_receipt_matched: list[str] = []
    part_c_path = repo_root / part_c_rel
    if part_c_path.is_file():
        part_c_code = strip_lean_comments(part_c_path.read_text(encoding="utf-8"))
        for pat in decl_patterns:
            for dm in re.finditer(pat, part_c_code):
                name_match = _DECL_NAME_RE.search(dm.group(0))
                if not name_match:
                    continue
                decl_name = name_match.group(1)
                if reject_trivial and _is_trivial_true_decl(part_c_code, dm.end()):
                    if decl_name not in part_c_rejected_trivial:
                        part_c_rejected_trivial.append(decl_name)
                    continue
                if decl_name not in raw_matched_decls:
                    raw_matched_decls.append(decl_name)

        pc_stack: list[tuple[int, str, str | None, bool]] = []
        pc_gid = 0
        for sm in _SCOPE_DECL_SCAN_RE.finditer(part_c_code):
            if sm.group(1) == "namespace":
                pc_gid += 1
                comps = _split_lean_name(sm.group(2))
                for comp in comps:
                    pc_stack.append((pc_gid, "ns", comp, allow_ns and (comp == "PartC")))
            elif sm.group(3) == "section":
                pc_gid += 1
                sec_name = sm.group(4)
                if sec_name:
                    comps = _split_lean_name(sec_name)
                    for comp in comps:
                        pc_stack.append((pc_gid, "sec", comp, allow_sec and (comp == "PartC")))
                else:
                    pc_stack.append((pc_gid, "sec", None, False))
            elif sm.group(5) == "end":
                _pop_lean_scope(pc_stack, sm.group(6))
            elif sm.group(7) in ("theorem", "lemma") and any(is_pc for _, _, _, is_pc in pc_stack):
                first_pc = next(i for i, (_, _, _, is_pc) in enumerate(pc_stack) if is_pc)
                ns_parts = [
                    comp
                    for _, kind, comp, _ in pc_stack[first_pc:]
                    if kind == "ns" and comp is not None
                ]
                tok = sm.group(8)
                q_name = ".".join(ns_parts + [tok]) if ns_parts else tok
                if reject_trivial and _is_trivial_true_decl(part_c_code, sm.end()):
                    if q_name not in part_c_rejected_trivial:
                        part_c_rejected_trivial.append(q_name)
                elif q_name not in raw_matched_decls:
                    raw_matched_decls.append(q_name)

        rejected_set = set(part_c_rejected_trivial)
        part_c_matched_decls = [d for d in raw_matched_decls if d not in rejected_set]

        receipt_decls = tier_a_decls_by_module.get(part_c_mod, set())
        receipt_tuples = [_split_lean_name(rn) for rn in receipt_decls]
        for decl_name in part_c_matched_decls:
            d_tup = _split_lean_name(decl_name)
            if any(
                r_tup == d_tup or (len(r_tup) > len(d_tup) and r_tup[-len(d_tup):] == d_tup)
                for r_tup in receipt_tuples
            ):
                part_c_receipt_matched.append(decl_name)
    else:
        part_c_matched_decls = []

    if require_receipt_decl:
        part_c_promoted = len(part_c_receipt_matched) > 0
    else:
        part_c_promoted = len(part_c_matched_decls) > 0

    if not part_c_promoted:
        post_surgery_gaps.append(
            f"EndogenousDetectionRace Part C target not yet promoted in {part_c_rel}"
        )

    return {
        "scanned_count": len(all_scan_files),
        "forbidden_hits_total": total_forbidden_hits,
        "hollow_firewall_hits_total": total_hollow_hits,
        "hollow_firewall_files": hollow_files,
        "part_c_target_file": part_c_rel,
        "part_c_promoted": part_c_promoted,
        "part_c_matched_decls": part_c_matched_decls,
        "part_c_rejected_trivial": part_c_rejected_trivial,
        "part_c_receipt_matched": part_c_receipt_matched,
        "files": file_reports,
    }


def evaluate_freeze(
    repo_root: Path,
    spec_path: Path | None = None,
    strict_post_surgery: bool = False,
) -> dict[str, Any]:
    repo_root = repo_root.resolve()
    resolved_spec = spec_path.resolve() if spec_path is not None else (repo_root / DEFAULT_SPEC_REL)

    base_errors: list[str] = []
    post_surgery_gaps: list[str] = []

    spec = _load_json(resolved_spec, "FOUNDATION-FREEZE-v1.json", base_errors)
    if spec is None:
        return {
            "schema_version": 1,
            "mode": "strict-post-surgery" if strict_post_surgery else "default",
            "ok": False,
            "base_invariants_ok": False,
            "post_surgery_ready": False,
            "base_errors": base_errors,
            "post_surgery_gaps": post_surgery_gaps,
        }

    open_frontier_report = check_spec_and_open_frontier(repo_root, spec, base_errors)
    tier_a_report, decls_by_module = check_tier_a_core(repo_root, spec, base_errors, post_surgery_gaps)
    tier_b_report = check_tier_b_periphery(repo_root, spec, base_errors)
    lake_report = check_lake_workspace(repo_root, spec, base_errors)
    tier_c_report = check_tier_c_paths(repo_root, spec, base_errors)
    completion_report = check_completion(repo_root, spec, base_errors)
    flagship_report = scan_flagship_lean_files(
        repo_root, spec, base_errors, post_surgery_gaps, decls_by_module
    )

    base_invariants_ok = len(base_errors) == 0
    post_surgery_ready = base_invariants_ok and (len(post_surgery_gaps) == 0)
    ok = post_surgery_ready if strict_post_surgery else base_invariants_ok

    return {
        "schema_version": spec.get("schema_version", 1),
        "mode": "strict-post-surgery" if strict_post_surgery else "default",
        "ok": ok,
        "base_invariants_ok": base_invariants_ok,
        "post_surgery_ready": post_surgery_ready,
        "base_errors": base_errors,
        "post_surgery_gaps": post_surgery_gaps,
        "tier_a_core": tier_a_report,
        "tier_b_periphery": tier_b_report,
        "lake_workspace": lake_report,
        "tier_c": tier_c_report,
        "completion": completion_report,
        "open_frontier": open_frontier_report,
        "flagship_scan": flagship_report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Lean Foundation v1 Freeze invariants.")
    parser.add_argument(
        "--spec",
        type=Path,
        default=None,
        help="Path to FOUNDATION-FREEZE-v1.json (defaults to <repo-root>/_process/FOUNDATION-FREEZE-v1.json).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Repository root directory (defaults to two levels above tools/research/).",
    )
    parser.add_argument(
        "--strict-post-surgery",
        action="store_true",
        help="Fail (exit 1) if any hollow `fun _ : Unit => True` firewall, unpromoted Part C gap, or post-surgery debt remains.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root if args.repo_root is not None else Path(__file__).resolve().parents[2]
    report = evaluate_freeze(
        repo_root=repo_root,
        spec_path=args.spec,
        strict_post_surgery=bool(args.strict_post_surgery),
    )
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
