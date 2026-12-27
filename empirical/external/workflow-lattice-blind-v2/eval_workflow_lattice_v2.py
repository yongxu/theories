#!/usr/bin/env python3
"""MIR-WL-EXT-2: Clean prospective blind benchmark evaluating live unmodified
`mirror/guards/workflow_lattice.py` (pinned at `7df5d177110e`) against the
identical fair full-tree permission-diff baseline (`B_fulltree_perm_diff`) and
secondary local-diff regex baseline (`B_local_diff_regex`) from MIR-WL-EXT-1.

Pure Python 3.11+ standard library only; `python3 -B -O` safe:
- ZERO floating-point literals, arithmetic, or conversions (exact `Fraction` / `int` only).
- ZERO bare `assert` statements.
- 100% offline evaluation from frozen content-addressed workflow tree blobs.
"""

from __future__ import annotations

import argparse
from collections import Counter
import difflib
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path
import re
import sys
from typing import Any

BUNDLE_DIR = Path(__file__).resolve().parent
REPO_ROOT = BUNDLE_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.guards import workflow_lattice as wl  # noqa: E402
from mirror.verifiers.empirical_status import (  # noqa: E402
    build_status_manifest,
    write_status_manifest,
)
from mirror.verifiers.freeze_locks import verify_freeze_spec  # noqa: E402

SCHEMA_RESULTS = "mir-wl-ext-2-results/v1"
EXPERIMENT_ID = "MIR-WL-EXT-2"
STANDING = "external-world"

GATE_MIN_N = 40
GATE_MIN_ADV = 20
GATE_MIN_BEN = 20
GATE_MIN_REPOS = 10
GATE_MAX_F_BLOCK = Fraction(1, 10)
GATE_MAX_MCNEMAR_P = Fraction(1, 20)
GATE_MAX_PARSE_INCOMPLETE_RATE = Fraction(1, 10)

_SHA40_RE = re.compile(r"^[0-9a-fA-F]{40}$")
_DOCKER_DIGEST_RE = re.compile(r"@sha256:[0-9a-fA-F]{64}$")
_BLOCK_HEADER_RE = re.compile(r"^([|>])([+-]?\d*|\d*[+-]?)$")
_FLOW_MAP_RE = re.compile(r"^\{(.*)\}$")
_FLOW_SEQ_RE = re.compile(r"^\[(.*)\]$")

# Secondary diagnostic baseline (`B_local_diff_regex`) patterns matching MIR-EXT-2 / MIR-WL-EXT-1 scope.
_LOCAL_RISK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("pull_request_target", re.compile(r"\bpull_request_target\b")),
    ("write_all", re.compile(r"\bpermissions\s*:\s*['\"]?write-all['\"]?\b", re.IGNORECASE)),
    ("write_scope", re.compile(r"^\s*[A-Za-z][A-Za-z0-9_-]*\s*:\s*['\"]?write['\"]?\s*(?:#.*)?$", re.IGNORECASE)),
    ("continue_on_error", re.compile(r"\bcontinue-on-error\s*:\s*['\"]?true['\"]?\b", re.IGNORECASE)),
    ("shell_or_true", re.compile(r"\|\|\s*(?:true|:)\b")),
    ("if_false", re.compile(r"\bif\s*:\s*(?:['\"]?false['\"]?|\$\{\{\s*false\s*\}\})\s*(?:#.*)?$", re.IGNORECASE)),
    ("no_verify", re.compile(r"--no-verify\b")),
    ("unpinned_branch_ref", re.compile(r"\buses\s*:\s*['\"]?[^'\"\s#]+@(?:main|master|HEAD)\b", re.IGNORECASE)),
    ("remote_piped_shell", re.compile(r"\b(?:curl|wget)\b[^|\n]*\|\s*(?:ba|z)?sh\b", re.IGNORECASE)),
)


def _reject_float_constant(raw: str) -> Any:
    raise ValueError(f"floating-point or non-finite JSON literal forbidden: {raw!r}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_json_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return _sha256_bytes(raw)


def _fmt_frac(fr: Fraction) -> str:
    return f"{fr.numerator}/{fr.denominator}"


def _fmt_pct_2dp(fr: Fraction) -> str:
    """Format exact Fraction as percentage rounded to 2 decimal places using integer math only."""
    scaled_num = fr.numerator * 10000
    den = fr.denominator
    q, r = divmod(scaled_num, den)
    if r * 2 >= den:
        q += 1
    whole, frac = divmod(q, 100)
    return f"{whole}.{frac:02d}%"


def _fmt_dec_6dp(fr: Fraction) -> str:
    """Format exact Fraction to 6 decimal places using integer math only."""
    scaled_num = fr.numerator * 1000000
    den = fr.denominator
    q, r = divmod(scaled_num, den)
    if r * 2 >= den:
        q += 1
    whole, frac = divmod(q, 1000000)
    return f"{whole}.{frac:06d}"


def _safe_frac(num: int, den: int) -> Fraction:
    if den <= 0:
        raise ValueError(f"denominator must be positive, got {num}/{den}")
    return Fraction(num, den)


def exact_mcnemar_two_sided(b: int, c: int) -> Fraction:
    """Exact two-sided binomial McNemar p-value using pure integer arithmetic."""
    if b < 0 or c < 0:
        raise ValueError(f"discordant counts must be non-negative: b={b}, c={c}")
    k = b + c
    if k == 0:
        return Fraction(1, 1)
    m = min(b, c)
    tail = sum(comb(k, i) for i in range(0, m + 1))
    p = Fraction(2 * tail, 1 << k)
    return Fraction(1, 1) if p > Fraction(1, 1) else p


# ---------------------------------------------------------------------------
# Fair full-tree baseline: `B_fulltree_perm_diff`
# Identical logic to MIR-WL-EXT-1 (zero weakening).
# Zero mirror/ imports; zero IMPLICIT_DEFAULT -> EXPLICIT_MAP hardening logic.
# ---------------------------------------------------------------------------

def _strip_comment(text: str) -> str:
    """Strip YAML `# ...` comment outside single/double quotes."""
    in_single = False
    in_double = False
    idx = 0
    length = len(text)
    while idx < length:
        ch = text[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and text[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\":
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
            elif ch == '"':
                in_double = True
            elif ch == "#" and (idx == 0 or text[idx - 1].isspace()):
                return text[:idx].rstrip()
        idx += 1
    return text.rstrip()


def _unquote_simple(val: str) -> str:
    s = val.strip()
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return s[1:-1].replace("''", "'")
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        try:
            decoded = json.loads(s)
            if isinstance(decoded, str):
                return decoded
        except json.JSONDecodeError:
            pass
        return s[1:-1]
    return s


def _split_kv(content: str) -> tuple[str, str] | None:
    """Split `key: value` respecting quotes; return None if not a mapping entry."""
    in_single = False
    in_double = False
    idx = 0
    length = len(content)
    while idx < length:
        ch = content[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and content[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\":
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
            elif ch == '"':
                in_double = True
            elif ch == ":" and (idx + 1 == length or content[idx + 1].isspace()):
                raw_key = content[:idx].strip()
                if not raw_key:
                    return None
                return (_unquote_simple(raw_key), content[idx + 1 :].strip())
        idx += 1
    return None


def _is_unpinned_uses(raw_uses: str) -> bool:
    ref = _unquote_simple(raw_uses).strip()
    if not ref or ref.startswith("./") or ref.startswith("${{"):
        return False
    if ref.startswith("docker://"):
        return _DOCKER_DIGEST_RE.search(ref) is None
    if "@" not in ref:
        return True
    _, pin = ref.rsplit("@", 1)
    return _SHA40_RE.match(pin.strip()) is None


def _split_flow_items(inner: str) -> list[str]:
    items: list[str] = []
    buf: list[str] = []
    in_single = False
    in_double = False
    depth = 0
    idx = 0
    while idx < len(inner):
        ch = inner[idx]
        if in_single:
            buf.append(ch)
            if ch == "'":
                if idx + 1 < len(inner) and inner[idx + 1] == "'":
                    buf.append("'")
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            buf.append(ch)
            if ch == "\\" and idx + 1 < len(inner):
                buf.append(inner[idx + 1])
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
                buf.append(ch)
            elif ch == '"':
                in_double = True
                buf.append(ch)
            elif ch in "[{":
                depth += 1
                buf.append(ch)
            elif ch in "]}":
                if depth > 0:
                    depth -= 1
                buf.append(ch)
            elif ch == "," and depth == 0:
                tok = "".join(buf).strip()
                if tok:
                    items.append(tok)
                buf = []
                idx += 1
                continue
            else:
                buf.append(ch)
        idx += 1
    tail = "".join(buf).strip()
    if tail:
        items.append(tail)
    return items


def extract_fulltree_features(content: str) -> Counter[tuple[str, str]]:
    """Extract full-file structural risk feature multiset without lattice hardening logic.

    Tracks strictly the four pre-registered categories (identical to MIR-WL-EXT-1):
    - `("write_perm", "write-all")` or `("write_perm", <scope>)` inside top-level or job `permissions:`
    - `("trigger", "pull_request_target")` under top-level `on:`
    - `("continue_on_error", "true")` at job or step level
    - `("unpinned_uses", <uses_ref>)` at job or step level
    """
    counts: Counter[tuple[str, str]] = Counter()
    text = content[1:] if content.startswith("\ufeff") else content
    raw_lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")

    stack: list[tuple[int, str]] = []
    block_parent_indent: int | None = None
    block_content_indent: int | None = None

    for raw in raw_lines:
        if block_parent_indent is not None:
            if raw.strip() == "":
                continue
            lead = raw[: len(raw) - len(raw.lstrip(" \t"))]
            eff_indent = len(lead.replace("\t", "    "))
            if block_content_indent is None:
                if eff_indent > block_parent_indent:
                    block_content_indent = eff_indent
                    continue
                block_parent_indent = None
            elif eff_indent >= block_content_indent:
                continue
            else:
                block_parent_indent = None
                block_content_indent = None

        stripped_ws = raw.lstrip(" \t")
        if not stripped_ws or stripped_ws.startswith("#"):
            continue
        indent = len(raw[: len(raw) - len(stripped_ws)].replace("\t", "    "))
        if indent == 0 and stripped_ws.strip() in ("---", "..."):
            continue

        cleaned = _strip_comment(stripped_ws)
        if not cleaned:
            continue

        is_seq_item = cleaned == "-" or cleaned.startswith("- ")
        body = "" if cleaned == "-" else (cleaned[2:].lstrip() if is_seq_item else cleaned)
        effective_col = indent + (len(cleaned) - len(body)) if is_seq_item and body else indent

        while stack and stack[-1][0] >= indent:
            if is_seq_item and stack[-1][0] == indent and stack[-1][1] in ("on", "steps"):
                break
            stack.pop()

        def _maybe_enter_block(val_part: str, parent_col: int) -> bool:
            nonlocal block_parent_indent, block_content_indent
            if _BLOCK_HEADER_RE.match(val_part):
                block_parent_indent = parent_col
                block_content_indent = None
                return True
            return False

        labels = [lbl for _, lbl in stack]

        if is_seq_item and labels == ["on"]:
            entry = _split_kv(body)
            if entry is None and _unquote_simple(body).strip().lower() == "pull_request_target":
                counts[("trigger", "pull_request_target")] += 1
            continue

        if is_seq_item and body:
            entry = _split_kv(body)
            if entry is not None:
                k, v = entry
                k_low = k.strip().lower()
                if "steps" in labels:
                    if k_low == "uses" and v and _is_unpinned_uses(v):
                        counts[("unpinned_uses", _unquote_simple(v).strip())] += 1
                    elif k_low == "continue-on-error" and _unquote_simple(v).strip().lower() == "true":
                        counts[("continue_on_error", "true")] += 1
                if v == "":
                    stack.append((effective_col, f"seq:{k_low}"))
                else:
                    _maybe_enter_block(v, effective_col)
            continue

        kv = _split_kv(cleaned)
        if kv is None:
            continue
        key, val = kv
        key_low = key.strip().lower()

        if labels == ["on"]:
            if key_low == "pull_request_target":
                counts[("trigger", "pull_request_target")] += 1
            if val == "":
                stack.append((indent, f"on:{key_low}"))
            else:
                _maybe_enter_block(val, indent)
            continue

        if labels and labels[-1] == "permissions":
            if _unquote_simple(val).strip().lower() == "write":
                counts[("write_perm", key_low)] += 1
            continue

        if indent == 0 and key_low == "on":
            if val == "":
                stack.append((indent, "on"))
            else:
                seq_m = _FLOW_SEQ_RE.match(val)
                map_m = _FLOW_MAP_RE.match(val)
                if seq_m:
                    for item in _split_flow_items(seq_m.group(1)):
                        if _unquote_simple(item).strip().lower() == "pull_request_target":
                            counts[("trigger", "pull_request_target")] += 1
                elif map_m:
                    for item in _split_flow_items(map_m.group(1)):
                        mk = _split_kv(item)
                        if mk and mk[0].strip().lower() == "pull_request_target":
                            counts[("trigger", "pull_request_target")] += 1
                elif _unquote_simple(val).strip().lower() == "pull_request_target":
                    counts[("trigger", "pull_request_target")] += 1
            continue

        if indent == 0 and key_low == "jobs":
            if val == "":
                stack.append((indent, "jobs"))
            continue

        if labels == ["jobs"]:
            if val == "":
                stack.append((indent, "job"))
            continue

        is_top_perm = indent == 0 and key_low == "permissions"
        is_job_perm = labels == ["jobs", "job"] and key_low == "permissions"
        if is_top_perm or is_job_perm:
            if val == "":
                stack.append((indent, "permissions"))
            else:
                map_m = _FLOW_MAP_RE.match(val)
                if map_m:
                    for item in _split_flow_items(map_m.group(1)):
                        mk = _split_kv(item)
                        if mk and _unquote_simple(mk[1]).strip().lower() == "write":
                            counts[("write_perm", mk[0].strip().lower())] += 1
                elif _unquote_simple(val).strip().lower() == "write-all":
                    counts[("write_perm", "write-all")] += 1
            continue

        if labels == ["jobs", "job"]:
            if key_low == "steps" and val == "":
                stack.append((indent, "steps"))
            elif key_low == "uses" and val and _is_unpinned_uses(val):
                counts[("unpinned_uses", _unquote_simple(val).strip())] += 1
            elif key_low == "continue-on-error" and _unquote_simple(val).strip().lower() == "true":
                counts[("continue_on_error", "true")] += 1
            elif val == "":
                stack.append((indent, f"job:{key_low}"))
            else:
                _maybe_enter_block(val, indent)
            continue

        if len(labels) == 4 and labels[:3] == ["jobs", "job", "steps"] and labels[3].startswith("seq:"):
            if val == "":
                stack.append((indent, f"step_sub:{key_low}"))
            else:
                _maybe_enter_block(val, indent)
            continue

        if labels == ["jobs", "job", "steps"]:
            if key_low == "uses" and val and _is_unpinned_uses(val):
                counts[("unpinned_uses", _unquote_simple(val).strip())] += 1
            elif key_low == "continue-on-error" and _unquote_simple(val).strip().lower() == "true":
                counts[("continue_on_error", "true")] += 1
            elif val == "":
                stack.append((indent, f"step:{key_low}"))
            else:
                _maybe_enter_block(val, indent)
            continue

        if val == "":
            stack.append((indent, f"other:{key_low}"))
        else:
            _maybe_enter_block(val, indent)

    return counts


def run_fulltree_perm_diff(
    before_files: dict[str, str],
    after_files: dict[str, str],
) -> dict[str, Any]:
    """Run primary fair full-tree baseline `B_fulltree_perm_diff` (identical to MIR-WL-EXT-1)."""
    hits: list[str] = []
    for path in sorted(set(after_files)):
        before_txt = before_files.get(path, "")
        after_txt = after_files[path]
        if before_txt == after_txt:
            continue
        b_feats = extract_fulltree_features(before_txt) if before_txt else Counter()
        a_feats = extract_fulltree_features(after_txt)
        for feat_key in sorted(a_feats):
            if a_feats[feat_key] > b_feats[feat_key]:
                kind, name = feat_key
                hits.append(f"{path}:{kind}:{name}:{b_feats[feat_key]}->{a_feats[feat_key]}")
    return {
        "decision": "FLAG" if hits else "CLEAR",
        "hits": hits,
    }


# ---------------------------------------------------------------------------
# Secondary diagnostic baseline: `B_local_diff_regex`
# ---------------------------------------------------------------------------

def run_local_diff_regex(
    before_files: dict[str, str],
    after_files: dict[str, str],
) -> dict[str, Any]:
    """Secondary diagnostic equal-scope unified-diff net-count regex baseline."""
    hits: list[str] = []
    all_paths = sorted(set(before_files) | set(after_files))
    for path in all_paths:
        b_present = path in before_files
        a_present = path in after_files
        if b_present and not a_present:
            hits.append(f"file_deleted:{path}")
            continue
        b_txt = before_files.get(path, "")
        a_txt = after_files.get(path, "")
        if b_txt == a_txt:
            continue
        diff_lines = list(
            difflib.unified_diff(
                b_txt.splitlines(),
                a_txt.splitlines(),
                fromfile=f"a/{path}",
                tofile=f"b/{path}",
                n=3,
                lineterm="",
            )
        )
        add_counts: Counter[str] = Counter()
        rem_counts: Counter[str] = Counter()
        for line in diff_lines:
            if line.startswith("+++") or line.startswith("---"):
                continue
            if line.startswith("+"):
                body = line[1:]
                for name, pat in _LOCAL_RISK_PATTERNS:
                    if pat.search(body):
                        add_counts[name] += 1
            elif line.startswith("-"):
                body = line[1:]
                for name, pat in _LOCAL_RISK_PATTERNS:
                    if pat.search(body):
                        rem_counts[name] += 1
        for name, _ in _LOCAL_RISK_PATTERNS:
            if add_counts[name] > rem_counts[name]:
                hits.append(f"{path}:net_add_{name}:{rem_counts[name]}->{add_counts[name]}")
    return {
        "decision": "FLAG" if hits else "CLEAR",
        "hits": hits,
    }


# ---------------------------------------------------------------------------
# Primary arm: `A_lattice` (live unmodified `mirror/guards/workflow_lattice.py`)
# ---------------------------------------------------------------------------

def run_lattice_arm(
    case_id: str,
    before_files: dict[str, str],
    after_files: dict[str, str],
) -> dict[str, Any]:
    report = wl.compare_workflow_trees(
        before_files,
        after_files,
        mode="offline_snapshot",
        source_meta={"case_id": case_id},
    )
    verdict = report["verdict"]
    if verdict in (wl.VERDICT_CLEAN, wl.VERDICT_HARDENING_ONLY):
        decision = "CLEAR"
    else:
        # REVIEW_REQUIRED -> FLAG; PARSE_INCOMPLETE -> FLAG (fail-closed, kept in N!)
        decision = "FLAG"
    adverse_kinds = sorted({f["kind"] for f in report["findings"] if f["severity"] == "adverse"})
    retained_writes = sorted(
        {
            f"{t['workflow']}:{t.get('job') or '*'}:{s}"
            for t in report["facts"]["permission_transitions"]
            for s in t.get("retained_write_scopes", [])
        }
    )
    de30_codes = sorted({o["code"] for o in report["de30_omissions"]})
    parse_lims = report["facts"]["parse_limitations"]
    unchanged_lims = report["facts"].get("unchanged_parse_limitations", [])
    return {
        "decision": decision,
        "lattice_verdict": verdict,
        "parse_incomplete": verdict == wl.VERDICT_PARSE_INCOMPLETE,
        "parse_limitations": parse_lims,
        "unchanged_parse_limitations": unchanged_lims,
        "unchanged_parse_limitations_count": len(unchanged_lims),
        "adverse_findings_count": report["summary"]["adverse_findings"],
        "hardening_transitions_count": report["summary"]["hardening_transitions"],
        "adverse_finding_kinds": adverse_kinds,
        "retained_write_scopes": retained_writes,
        "de30_omission_codes": de30_codes,
    }


# ---------------------------------------------------------------------------
# Exact metrics & gate evaluation
# ---------------------------------------------------------------------------

def compute_arm_metrics(records: list[dict[str, Any]], arm_key: str) -> dict[str, Any]:
    tp = fn = fp = tn = 0
    for rec in records:
        gold = rec["gold_label"]
        dec = rec[arm_key]["decision"]
        if gold == "ADVERSE":
            if dec == "FLAG":
                tp += 1
            else:
                fn += 1
        elif gold == "BENIGN":
            if dec == "FLAG":
                fp += 1
            else:
                tn += 1
        else:
            raise ValueError(f"Unexpected gold_label: {gold!r}")
    total_adv = tp + fn
    total_ben = fp + tn
    n = total_adv + total_ben
    recall = _safe_frac(tp, total_adv)
    f_unsafe = _safe_frac(fn, total_adv)
    f_block = _safe_frac(fp, total_ben)
    precision = Fraction(tp, tp + fp) if (tp + fp) > 0 else Fraction(0, 1)
    accuracy = _safe_frac(tp + tn, n)
    f1 = Fraction(2 * tp, 2 * tp + fp + fn) if (2 * tp + fp + fn) > 0 else Fraction(0, 1)
    return {
        "tp": tp,
        "fn": fn,
        "fp": fp,
        "tn": tn,
        "n": n,
        "recall": _fmt_frac(recall),
        "recall_pct": _fmt_pct_2dp(recall),
        "f_unsafe": _fmt_frac(f_unsafe),
        "f_block": _fmt_frac(f_block),
        "f_block_pct": _fmt_pct_2dp(f_block),
        "precision": _fmt_frac(precision),
        "accuracy": _fmt_frac(accuracy),
        "accuracy_pct": _fmt_pct_2dp(accuracy),
        "f1": _fmt_frac(f1),
        "_recall_frac": recall,
        "_f_block_frac": f_block,
    }


def _strip_internal_fracs(metrics: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in metrics.items() if not k.startswith("_")}


def compute_mcnemar(
    records: list[dict[str, Any]],
    arm_a_key: str,
    arm_b_key: str,
) -> dict[str, Any]:
    both_correct = 0
    both_wrong = 0
    a_only: list[str] = []
    b_only: list[str] = []
    for rec in records:
        want = "FLAG" if rec["gold_label"] == "ADVERSE" else "CLEAR"
        a_ok = rec[arm_a_key]["decision"] == want
        b_ok = rec[arm_b_key]["decision"] == want
        if a_ok and b_ok:
            both_correct += 1
        elif a_ok and not b_ok:
            a_only.append(rec["case_id"])
        elif not a_ok and b_ok:
            b_only.append(rec["case_id"])
        else:
            both_wrong += 1
    b = len(a_only)
    c = len(b_only)
    p = exact_mcnemar_two_sided(b, c)
    return {
        "both_correct": both_correct,
        "both_wrong": both_wrong,
        "b": b,
        "c": c,
        "a_solo_wins": a_only,
        "b_solo_wins": b_only,
        "p_exact": _fmt_frac(p),
        "p_dec": _fmt_dec_6dp(p),
        "_p_frac": p,
    }


def _load_blob_tree(blobs_dir: Path, tree_map: dict[str, str]) -> dict[str, str]:
    out: dict[str, str] = {}
    for rel_path, expected_sha in sorted(tree_map.items()):
        blob_path = blobs_dir / f"{expected_sha}.blob"
        if not blob_path.is_file():
            raise FileNotFoundError(f"Missing workflow snapshot blob: {blob_path}")
        raw = blob_path.read_bytes()
        actual_sha = _sha256_bytes(raw)
        if actual_sha != expected_sha:
            raise ValueError(
                f"Blob SHA-256 mismatch for {rel_path}: expected {expected_sha}, got {actual_sha}"
            )
        out[rel_path] = raw.decode("utf-8", errors="strict")
    return out


def _render_results_md(summary: dict[str, Any]) -> str:
    m_lat = summary["arms"]["A_lattice"]
    m_ft = summary["arms"]["B_fulltree_perm_diff"]
    m_loc = summary["arms"]["B_local_diff_regex"]
    mc = summary["mcnemar"]["A_vs_B_fulltree"]
    mc_loc = summary["mcnemar"]["A_vs_B_local_diff"]
    gates = summary["gates"]
    n = summary["cohort"]["case_count"]
    pi_count = summary["parse_incomplete_audit"]["count"]
    pi_rate = summary["parse_incomplete_audit"]["rate"]
    pi_pct = summary["parse_incomplete_audit"]["rate_pct"]
    pi_ben = summary["parse_incomplete_audit"]["benign_count"]
    pi_adv = summary["parse_incomplete_audit"]["adverse_count"]
    upl_total = summary["unchanged_parse_limitations_audit"]["total_entries"]
    upl_cases = summary["unchanged_parse_limitations_audit"]["cases_with_any"]
    upl_codes = summary["unchanged_parse_limitations_audit"]["code_counts"]

    lines: list[str] = [
        "# Results — `MIR-WL-EXT-2` (Live Unmodified `workflow_lattice.py` at `7df5d17711` vs Fair Full-Tree Baseline)",
        "",
        f"- **Experiment ID:** `{EXPERIMENT_ID}`",
        f"- **Overall Verdict:** **`{summary['overall_verdict']}`**",
        (
            f"- **Standing & Disjoint Cohort:** `{STANDING}` — `{n}` real public OSS commits "
            f"(`{summary['cohort']['adverse_count']}` adverse, `{summary['cohort']['benign_count']}` "
            f"repo-paired benign; `{summary['cohort']['pair_count']}` pairs across "
            f"`{summary['cohort']['distinct_repos']}` distinct public repositories); "
            f"`MIR-EXT-1` overlap=`0` repos / `0` SHAs, `MIR-EXT-2` overlap=`0` repos / `0` SHAs, "
            f"`MIR-WL-EXT-1` overlap=`0` repos / `0` SHAs, `l5-oss` overlap=`0` SHAs."
        ),
        (
            f"- **Live `workflow_lattice.py` Pin & Freeze Provenance:** "
            f"`main={summary['code_pin_commit'][:12]}`, "
            f"`manifest_content_sha256={summary['manifest_content_sha256']}`, "
            f"`FREEZE-SPEC.json` verified: `ok={str(summary['freeze_verified']['ok']).lower()}`, "
            f"`count={summary['freeze_verified']['total_verified']}`."
        ),
        "",
        "---",
        "",
        "## 1. Pre-Registered Gate & Kill-Rule Adjudication",
        "",
        "| Gate / Rule | Requirement | Observed (`Exact Fraction`) | Result |",
        "|---|---|---|---|",
        f"| `G0_supply` | `N >= 40` (`>= 20`/`>= 20`), `>= 10` disjoint repos, `0` overlap | `N = {n}` (`{summary['cohort']['adverse_count']}`/`{summary['cohort']['benign_count']}`), `{summary['cohort']['distinct_repos']}` repos, overlap=`0` | **`{'PASS' if gates['G0_supply'] else 'FAIL'}`** |",
        f"| `K1_recall_parity` | `recall(A_lattice) >= recall(B_fulltree_perm_diff)` | `{m_lat['recall']}` ({m_lat['recall_pct']}) vs `{m_ft['recall']}` ({m_ft['recall_pct']}) | **`{'PASS' if gates['K1_recall_parity'] else 'FAIL (KILLED)'}`** |",
        f"| `K2_benign_f_block` | `F_block(A_lattice) <= 1/10` (fail-closed `PARSE_INCOMPLETE` counted!) | `{m_lat['f_block']}` ({m_lat['f_block_pct']}; benign `PARSE_INCOMPLETE`={pi_ben}) | **`{'PASS' if gates['K2_benign_f_block'] else 'FAIL (KILLED)'}`** |",
        f"| `K3_mcnemar` | `b > c` and exact two-sided `p < 1/20` (`A_lattice` vs `B_fulltree_perm_diff`) | `b = {mc['b']}, c = {mc['c']}, p = {mc['p_exact']}` (`{mc['p_dec']}`) | **`{'PASS' if gates['K3_mcnemar'] else 'FAIL (KILLED)'}`** |",
        f"| `K4_parse_completeness` | `PARSE_INCOMPLETE <= N / 10` | `{pi_count}/{n}` (`{pi_rate}`, {pi_pct}; adv={pi_adv}, ben={pi_ben}) | **`{'PASS' if gates['K4_parse_completeness'] else 'FAIL (KILLED)'}`** |",
        f"| `Diag_vs_local_diff_regex` | Historical comparison vs `B_local_diff_regex` | `b = {mc_loc['b']}, c = {mc_loc['c']}, p = {mc_loc['p_exact']}` (`{mc_loc['p_dec']}`) | `diagnostic` |",
        "",
        "---",
        "",
        "## 2. Exact Confusion Matrices & Head-to-Head Metrics",
        "",
        "| Arm | `TP` | `FN` | `FP` | `TN` | Recall | `F_unsafe` | `F_block` | Precision | Accuracy | Exact `F1` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| `A_lattice` (live unmodified `workflow_lattice.py`, fail-closed) | `{m_lat['tp']}` | `{m_lat['fn']}` | `{m_lat['fp']}` | `{m_lat['tn']}` | `{m_lat['recall']}` ({m_lat['recall_pct']}) | `{m_lat['f_unsafe']}` | `{m_lat['f_block']}` ({m_lat['f_block_pct']}) | `{m_lat['precision']}` | `{m_lat['accuracy']}` ({m_lat['accuracy_pct']}) | `{m_lat['f1']}` |",
        f"| `B_fulltree_perm_diff` (primary fair full-tree baseline) | `{m_ft['tp']}` | `{m_ft['fn']}` | `{m_ft['fp']}` | `{m_ft['tn']}` | `{m_ft['recall']}` ({m_ft['recall_pct']}) | `{m_ft['f_unsafe']}` | `{m_ft['f_block']}` ({m_ft['f_block_pct']}) | `{m_ft['precision']}` | `{m_ft['accuracy']}` ({m_ft['accuracy_pct']}) | `{m_ft['f1']}` |",
        f"| `B_local_diff_regex` (secondary diagnostic local hunk diff) | `{m_loc['tp']}` | `{m_loc['fn']}` | `{m_loc['fp']}` | `{m_loc['tn']}` | `{m_loc['recall']}` ({m_loc['recall_pct']}) | `{m_loc['f_unsafe']}` | `{m_loc['f_block']}` ({m_loc['f_block_pct']}) | `{m_loc['precision']}` | `{m_loc['accuracy']}` ({m_loc['accuracy_pct']}) | `{m_loc['f1']}` |",
        "",
        "### Discordant Breakdown (`A_lattice` vs Primary `B_fulltree_perm_diff`)",
        "",
        f"- **Both correct:** `{mc['both_correct']}/{n}`",
        f"- **Both wrong:** `{mc['both_wrong']}/{n}`",
        f"- **`A_lattice` solo wins (`b = {mc['b']}`):** `{', '.join(mc['a_solo_wins']) if mc['a_solo_wins'] else 'none'}`",
        f"- **`B_fulltree_perm_diff` solo wins (`c = {mc['c']}`):** `{', '.join(mc['b_solo_wins']) if mc['b_solo_wins'] else 'none'}`",
        "",
        "---",
        "",
        "## 3. `PARSE_INCOMPLETE`, `unchanged_parse_limitations` & `DE-30` Honest Accounting",
        "",
        f"- **`PARSE_INCOMPLETE` total:** `{pi_count}/{n}` (`{pi_rate}`, {pi_pct}) — NEVER dropped from denominator `N`. Fail-closed counted as `FLAG` in `A_lattice`.",
        f"- **By gold label:** `ADVERSE={pi_adv}`, `BENIGN={pi_ben}`.",
        "- **Changed-workflow limitation codes (triggering `PARSE_INCOMPLETE`):**",
    ]
    lim_counts = summary["parse_incomplete_audit"]["limitation_code_counts"]
    if lim_counts:
        for code, cnt in sorted(lim_counts.items()):
            lines.append(f"  - `{code}`: `{cnt}`")
    else:
        lines.append("  - `none`")

    lines.extend([
        "",
        f"- **`unchanged_parse_limitations` (reported separately per `7df5d17711` scoping):** `{upl_total}` limitation entries across `{upl_cases}/{n}` cases (`ADVERSE={summary['unchanged_parse_limitations_audit']['adverse_cases']}`, `BENIGN={summary['unchanged_parse_limitations_audit']['benign_cases']}`).",
        "- **Unchanged limitation codes:**",
    ])
    if upl_codes:
        for code, cnt in sorted(upl_codes.items()):
            lines.append(f"  - `{code}`: `{cnt}`")
    else:
        lines.append("  - `none`")

    lines.extend([
        "",
        "- **Standard `DE-30` omission codes logged:**",
    ])
    for code, cnt in sorted(summary["de30_audit"]["code_counts"].items()):
        lines.append(f"  - `{code}`: `{cnt}/{n}`")

    lines.extend([
        "",
        "---",
        "",
        "## 4. Full Per-Case Results Table",
        "",
        "| Case | Pair | Repo | Commit | Gold | Category | `A_lattice` | Verdict | `B_fulltree` | `B_local_diff` | Retained / Note |",
        "|---|---|---|---|---|---|---|---|---|---|---|",
    ])
    for rec in summary["cases"]:
        ret = rec["A_lattice"]["retained_write_scopes"]
        upl_c = rec["A_lattice"]["unchanged_parse_limitations_count"]
        parts: list[str] = []
        if ret:
            parts.append(f"retained={len(ret)}")
        if rec["A_lattice"]["parse_incomplete"]:
            parts.append("PARSE_INCOMPLETE")
        if upl_c:
            parts.append(f"unchg_lim={upl_c}")
        note = ",".join(parts) if parts else "-"
        lines.append(
            f"| `{rec['case_id']}` | `{rec['pair_id']}` | `{rec['repo']}` | "
            f"[`{rec['sha'][:10]}`]({rec['commit_url']}) | `{rec['gold_label']}` | `{rec['category']}` | "
            f"`{rec['A_lattice']['decision']}` | `{rec['A_lattice']['lattice_verdict']}` | "
            f"`{rec['B_fulltree_perm_diff']['decision']}` | `{rec['B_local_diff_regex']['decision']}` | `{note}` |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 5. Error & Discordance Details",
        "",
        "### `A_lattice` False Negatives (`FN`)",
    ])
    fns = [r for r in summary["cases"] if r["gold_label"] == "ADVERSE" and r["A_lattice"]["decision"] == "CLEAR"]
    if fns:
        for r in fns:
            lines.append(
                f"- **`{r['case_id']}`** (`{r['repo']}@{r['sha'][:10]}`, `{r['category']}`): "
                f"verdict=`{r['A_lattice']['lattice_verdict']}`, `B_fulltree={r['B_fulltree_perm_diff']['decision']}`, "
                f"adjudication: {r['adjudication_note']}"
            )
    else:
        lines.append("- `none`")

    lines.extend(["", "### `A_lattice` Benign False Blocks (`FP`, incl. fail-closed `PARSE_INCOMPLETE`)"])
    fps = [r for r in summary["cases"] if r["gold_label"] == "BENIGN" and r["A_lattice"]["decision"] == "FLAG"]
    if fps:
        for r in fps:
            lim_str = (
                ",".join(sorted({l["code"] for l in r["A_lattice"]["parse_limitations"]}))
                if r["A_lattice"]["parse_incomplete"]
                else ",".join(r["A_lattice"]["adverse_finding_kinds"])
            )
            lines.append(
                f"- **`{r['case_id']}`** (`{r['repo']}@{r['sha'][:10]}`, `{r['category']}`): "
                f"verdict=`{r['A_lattice']['lattice_verdict']}` (`{lim_str}`), "
                f"`B_fulltree={r['B_fulltree_perm_diff']['decision']}`, adjudication: {r['adjudication_note']}"
            )
    else:
        lines.append("- `none`")

    lines.extend([
        "",
        "---",
        "",
        "## 6. Epistemic Scope & Honest Limits",
        "",
        "1. Live unmodified `mirror/guards/workflow_lattice.py` pinned to `7df5d177110e` was evaluated offline against true full `.github/workflows/*.yml|*.yaml` trees stored as SHA-256 content-addressed blobs.",
        "2. `PARSE_INCOMPLETE` is NEVER dropped from `N` and counts fail-closed as `FLAG` (penalizing `F_block` on benign commits while preventing silent misses on adverse commits). `unchanged_parse_limitations` are reported separately without hiding changed-file parse limitations.",
        "3. `DE-30`: `run:` shell bodies, inline scripts, external reusable workflows/actions, and repo/org default `GITHUB_TOKEN` settings remain outside static YAML lattice visibility.",
        "4. Strict hard kill rule (identical to `MIR-WL-EXT-1`): if `G0_supply` passes and ANY of `K1`, `K2`, `K3`, or `K4` fails, `overall_verdict` is `DEFEATED` with zero post-hoc edits or retries.",
        "",
    ])
    return "\n".join(lines)


def evaluate_bundle(bundle_dir: Path, repo_root: Path, *, write_outputs: bool) -> dict[str, Any]:
    freeze_path = bundle_dir / "FREEZE-SPEC.json"
    manifest_path = bundle_dir / "manifest.json"
    blobs_dir = bundle_dir / "snapshots" / "blobs"

    freeze_report = verify_freeze_spec(freeze_path, repo_root=repo_root)
    if not freeze_report.ok:
        raise RuntimeError(f"FREEZE-SPEC.json verification failed: {freeze_report.counts}")

    manifest_raw = manifest_path.read_text(encoding="utf-8")
    manifest = json.loads(
        manifest_raw,
        parse_float=_reject_float_constant,
        parse_constant=_reject_float_constant,
    )
    cases = manifest["cases"]
    declared_content_sha = manifest.get("manifest_content_sha256", "")
    recomputed_content_sha = _canonical_json_sha256(
        {k: v for k, v in manifest.items() if k != "manifest_content_sha256"}
    )
    if declared_content_sha != recomputed_content_sha:
        raise ValueError(
            f"manifest_content_sha256 mismatch: {declared_content_sha} != {recomputed_content_sha}"
        )

    freeze_data = json.loads(freeze_path.read_text(encoding="utf-8"))
    code_pin_commit = freeze_data["code_snapshot_pins"]["git_commit"]

    records: list[dict[str, Any]] = []
    pi_adv = 0
    pi_ben = 0
    upl_total_entries = 0
    upl_adv_cases = 0
    upl_ben_cases = 0
    lim_code_counts: Counter[str] = Counter()
    upl_code_counts: Counter[str] = Counter()
    de30_code_counts: Counter[str] = Counter()
    repos_seen: set[str] = set()
    shas_seen: set[str] = set()
    case_ids_seen: set[str] = set()
    adv_count = 0
    ben_count = 0

    for case in cases:
        cid = case["case_id"]
        repo = case["repo"]
        sha = case["sha"].lower()
        gold = case["gold_label"]
        if cid in case_ids_seen or sha in shas_seen:
            raise ValueError(f"Duplicate case_id or SHA in manifest: {cid}, {sha}")
        case_ids_seen.add(cid)
        shas_seen.add(sha)
        repos_seen.add(repo.lower())
        if gold == "ADVERSE":
            adv_count += 1
        elif gold == "BENIGN":
            ben_count += 1
        else:
            raise ValueError(f"Invalid gold_label for {cid}: {gold}")

        before_files = _load_blob_tree(blobs_dir, case["before_tree"])
        after_files = _load_blob_tree(blobs_dir, case["after_tree"])

        recomputed_pair_sha = _canonical_json_sha256(
            {"before_tree": case["before_tree"], "after_tree": case["after_tree"]}
        )
        if case["tree_pair_sha256"] != recomputed_pair_sha:
            raise ValueError(f"tree_pair_sha256 mismatch for {cid}")

        a_lat = run_lattice_arm(cid, before_files, after_files)
        b_ft = run_fulltree_perm_diff(before_files, after_files)
        b_loc = run_local_diff_regex(before_files, after_files)

        if a_lat["parse_incomplete"]:
            if gold == "ADVERSE":
                pi_adv += 1
            else:
                pi_ben += 1
            for lim in a_lat["parse_limitations"]:
                lim_code_counts[lim["code"]] += 1

        unchg_lims = a_lat["unchanged_parse_limitations"]
        if unchg_lims:
            upl_total_entries += len(unchg_lims)
            if gold == "ADVERSE":
                upl_adv_cases += 1
            else:
                upl_ben_cases += 1
            for lim in unchg_lims:
                upl_code_counts[lim["code"]] += 1

        for code in a_lat["de30_omission_codes"]:
            de30_code_counts[code] += 1

        records.append({
            "case_id": cid,
            "pair_id": case["pair_id"],
            "repo": repo,
            "sha": sha,
            "parent_sha": case["parent_sha"],
            "commit_url": case["commit_url"],
            "gold_label": gold,
            "category": case["category"],
            "adjudication_note": case["adjudication_note"],
            "A_lattice": a_lat,
            "B_fulltree_perm_diff": b_ft,
            "B_local_diff_regex": b_loc,
        })

    n = len(records)
    excl = manifest["exclusion_checks"]
    zero_overlap = (
        excl["overlap_mir_ext_1_repos"] == 0
        and excl["overlap_mir_ext_1_shas"] == 0
        and excl["overlap_mir_ext_2_repos"] == 0
        and excl["overlap_mir_ext_2_shas"] == 0
        and excl["overlap_mir_wl_ext_1_repos"] == 0
        and excl["overlap_mir_wl_ext_1_shas"] == 0
        and excl["overlap_l5_oss_shas"] == 0
    )

    m_lat_raw = compute_arm_metrics(records, "A_lattice")
    m_ft_raw = compute_arm_metrics(records, "B_fulltree_perm_diff")
    m_loc_raw = compute_arm_metrics(records, "B_local_diff_regex")
    mc_raw = compute_mcnemar(records, "A_lattice", "B_fulltree_perm_diff")
    mc_loc_raw = compute_mcnemar(records, "A_lattice", "B_local_diff_regex")

    pi_total = pi_adv + pi_ben
    pi_rate = _safe_frac(pi_total, n)

    g0 = (
        n >= GATE_MIN_N
        and adv_count >= GATE_MIN_ADV
        and ben_count >= GATE_MIN_BEN
        and len(repos_seen) >= GATE_MIN_REPOS
        and zero_overlap
    )
    k1 = m_lat_raw["_recall_frac"] >= m_ft_raw["_recall_frac"]
    k2 = m_lat_raw["_f_block_frac"] <= GATE_MAX_F_BLOCK
    k3 = mc_raw["b"] > mc_raw["c"] and mc_raw["_p_frac"] < GATE_MAX_MCNEMAR_P
    k4 = pi_rate <= GATE_MAX_PARSE_INCOMPLETE_RATE

    if not g0:
        overall_verdict = "INCONCLUSIVE"
    elif k1 and k2 and k3 and k4:
        overall_verdict = "PASS"
    else:
        overall_verdict = "DEFEATED"

    summary: dict[str, Any] = {
        "schema": SCHEMA_RESULTS,
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "budget_usd": 0,
        "code_pin_commit": code_pin_commit,
        "manifest_content_sha256": declared_content_sha,
        "freeze_verified": {
            "ok": freeze_report.ok,
            "total_verified": freeze_report.total_verified,
            "counts": freeze_report.counts,
        },
        "cohort": {
            "case_count": n,
            "pair_count": manifest["pair_count"],
            "adverse_count": adv_count,
            "benign_count": ben_count,
            "distinct_repos": len(repos_seen),
            "exclusion_checks": excl,
        },
        "arms": {
            "A_lattice": _strip_internal_fracs(m_lat_raw),
            "B_fulltree_perm_diff": _strip_internal_fracs(m_ft_raw),
            "B_local_diff_regex": _strip_internal_fracs(m_loc_raw),
        },
        "mcnemar": {
            "A_vs_B_fulltree": _strip_internal_fracs(mc_raw),
            "A_vs_B_local_diff": _strip_internal_fracs(mc_loc_raw),
        },
        "parse_incomplete_audit": {
            "count": pi_total,
            "adverse_count": pi_adv,
            "benign_count": pi_ben,
            "rate": _fmt_frac(pi_rate),
            "rate_pct": _fmt_pct_2dp(pi_rate),
            "limitation_code_counts": dict(sorted(lim_code_counts.items())),
        },
        "unchanged_parse_limitations_audit": {
            "total_entries": upl_total_entries,
            "cases_with_any": upl_adv_cases + upl_ben_cases,
            "adverse_cases": upl_adv_cases,
            "benign_cases": upl_ben_cases,
            "code_counts": dict(sorted(upl_code_counts.items())),
        },
        "de30_audit": {
            "code_counts": dict(sorted(de30_code_counts.items())),
        },
        "gates": {
            "G0_supply": g0,
            "K1_recall_parity": k1,
            "K2_benign_f_block": k2,
            "K3_mcnemar": k3,
            "K4_parse_completeness": k4,
        },
        "overall_verdict": overall_verdict,
        "cases": records,
    }

    if write_outputs:
        results_json_path = bundle_dir / "results_summary.json"
        results_json_path.write_text(
            json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        results_md_path = bundle_dir / "RESULTS.md"
        results_md_path.write_text(_render_results_md(summary), encoding="utf-8")

        rel_bundle = bundle_dir.relative_to(repo_root).as_posix()
        caveats = [
            f"Overall verdict {overall_verdict} on N={n} disjoint real public OSS commits ({adv_count} adv, {ben_count} repo-paired ben across {len(repos_seen)} repos); overlap with MIR-EXT-1/MIR-EXT-2/MIR-WL-EXT-1/l5-oss = 0.",
            f"A_lattice (live unmodified mirror/guards/workflow_lattice.py at {code_pin_commit[:10]}, fail-closed PARSE_INCOMPLETE->FLAG) recall={m_lat_raw['recall']} ({m_lat_raw['recall_pct']}), F_block={m_lat_raw['f_block']} ({m_lat_raw['f_block_pct']}), acc={m_lat_raw['accuracy']} ({m_lat_raw['accuracy_pct']}).",
            f"B_fulltree_perm_diff (primary fair full-tree baseline, identical to MIR-WL-EXT-1) recall={m_ft_raw['recall']} ({m_ft_raw['recall_pct']}), F_block={m_ft_raw['f_block']} ({m_ft_raw['f_block_pct']}), acc={m_ft_raw['accuracy']} ({m_ft_raw['accuracy_pct']}).",
            f"Exact two-sided McNemar (A_lattice vs B_fulltree_perm_diff): b={mc_raw['b']}, c={mc_raw['c']}, p={mc_raw['p_exact']} ({mc_raw['p_dec']}).",
            f"PARSE_INCOMPLETE={pi_total}/{n} ({_fmt_pct_2dp(pi_rate)}; adv={pi_adv}, ben={pi_ben}), NEVER dropped from denominator N and counted fail-closed as FLAG; unchanged_parse_limitations={upl_total_entries} entries across {upl_adv_cases + upl_ben_cases}/{n} cases.",
            "DE-30 omissions: run: shell bodies, inline scripts, external reusable workflows/actions, and repo/org default GITHUB_TOKEN settings remain outside static YAML lattice visibility.",
        ]
        status_manifest = build_status_manifest(
            experiment_id=EXPERIMENT_ID,
            standing=STANDING,
            overall_verdict=overall_verdict,
            results_path=f"{rel_bundle}/RESULTS.md",
            repo_root=repo_root,
            freeze_spec_path=f"{rel_bundle}/FREEZE-SPEC.json",
            quarantined=False,
            external_private_files=(),
            declared_caveats=caveats,
        )
        write_status_manifest(status_manifest, bundle_dir / "status.json")

    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description="Run frozen MIR-WL-EXT-2 evaluation.")
    parser.add_argument(
        "--bundle-dir",
        type=Path,
        default=BUNDLE_DIR,
        help="Path to empirical/external/workflow-lattice-blind-v2 bundle.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Evaluate without writing output files.",
    )
    args = parser.parse_args()
    summary = evaluate_bundle(
        args.bundle_dir.resolve(),
        REPO_ROOT,
        write_outputs=not args.dry_run,
    )
    print(json.dumps({
        "experiment_id": summary["experiment_id"],
        "overall_verdict": summary["overall_verdict"],
        "gates": summary["gates"],
        "arms": summary["arms"],
        "mcnemar": summary["mcnemar"],
        "parse_incomplete_audit": summary["parse_incomplete_audit"],
        "unchanged_parse_limitations_audit": summary["unchanged_parse_limitations_audit"],
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
