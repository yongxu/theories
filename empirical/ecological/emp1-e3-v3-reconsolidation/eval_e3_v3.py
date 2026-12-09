"""Pre-registered blind evaluator for EMP1-E3 v3: Zenodo 5014942 SCRdataAndGroup.xlsx ($0 CPU, pure stdlib)."""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import io
import json
import math
from pathlib import Path
import random
import re
import subprocess
import sys
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
RAW_LARGE_DIR = HERE / "data" / "raw_large"
RESULTS_DIR = HERE / "results"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"

FROZEN_FILES = ("PROTOCOL.md", "eval_e3_v3.py")
ZENODO_5014942_URL = "https://zenodo.org/api/records/5014942/files/Data.zip/content"
TARGET_XLSX_MEMBER = "Data/SCRdataAndGroup/SCRdataAndGroup.xlsx"

PERM_SEED = 20261209
N_PERM = 10000

_CELL_REF_RE = re.compile(r"^([A-Za-z]+)(\d+)$")
_SHEET_NUM_RE = re.compile(r"(\d+)")


def sha256_file(path: Path) -> str:
    """Compute hex SHA-256 of a file in 1 MiB chunks."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                return h.hexdigest()
            h.update(chunk)


def sha256_bytes(data: bytes) -> str:
    """Compute hex SHA-256 of in-memory bytes."""
    return hashlib.sha256(data).hexdigest()


def _download_if_missing(url: str, dest: Path) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_file() and dest.stat().st_size > 0:
        return dest
    req = urllib.request.Request(url, headers={"User-Agent": "theories-research/1.0"})
    with urllib.request.urlopen(req, timeout=120) as resp:
        data = resp.read()
    tmp = dest.with_name(f".{dest.name}.tmp")
    tmp.write_bytes(data)
    tmp.replace(dest)
    return dest


# ---------------------------------------------------------------------------
# Pure-Stdlib OOXML (.xlsx) Parser (zipfile + xml.etree.ElementTree)
# ---------------------------------------------------------------------------
def _local_tag(tag: str) -> str:
    return tag.rsplit("}", 1)[-1] if "}" in tag else tag


def _col_letters_to_idx(letters: str) -> int:
    col = 0
    for ch in letters.upper():
        col = col * 26 + (ord(ch) - ord("A") + 1)
    return max(0, col - 1)


def _extract_rich_text(elem: ET.Element) -> str:
    """Concatenate <t> and <r><t> text inside <si> or <is>, skipping <rPh>."""
    parts: list[str] = []
    for child in elem:
        ctag = _local_tag(child.tag)
        if ctag == "t":
            if child.text:
                parts.append(child.text)
        elif ctag == "r":
            for sub in child:
                if _local_tag(sub.tag) == "t" and sub.text:
                    parts.append(sub.text)
    return "".join(parts)


def _parse_shared_strings(xml_bytes: bytes) -> list[str]:
    root = ET.fromstring(xml_bytes)
    strings: list[str] = []
    for child in root:
        if _local_tag(child.tag) == "si":
            strings.append(_extract_rich_text(child))
    return strings


def _resolve_sheet_entries(zf: zipfile.ZipFile) -> list[tuple[str, str]]:
    """Return ordered list of (sheet_name, zip_member_path) inside an .xlsx archive."""
    names_by_lower = {n.lower(): n for n in zf.namelist() if not n.endswith("/")}
    wb_key = names_by_lower.get("xl/workbook.xml")
    rels_key = names_by_lower.get("xl/_rels/workbook.xml.rels")

    if wb_key and rels_key:
        rel_targets: dict[str, str] = {}
        rels_root = ET.fromstring(zf.read(rels_key))
        for rel in rels_root:
            if _local_tag(rel.tag) != "Relationship":
                continue
            rid = rel.attrib.get("Id", "")
            target = rel.attrib.get("Target", "").lstrip("/")
            if not target:
                continue
            if not target.lower().startswith("xl/"):
                target = f"xl/{target}"
            resolved = names_by_lower.get(target.lower())
            if rid and resolved:
                rel_targets[rid] = resolved

        ordered: list[tuple[str, str]] = []
        wb_root = ET.fromstring(zf.read(wb_key))
        for elem in wb_root.iter():
            if _local_tag(elem.tag) == "sheet":
                sname = elem.attrib.get("name", "") or f"Sheet{len(ordered) + 1}"
                rid = next((v for k, v in elem.attrib.items() if _local_tag(k) == "id"), "")
                if rid in rel_targets:
                    ordered.append((sname, rel_targets[rid]))
        if ordered:
            return ordered

    # Fallback: natural sort of xl/worksheets/sheet*.xml
    ws_members = [
        orig
        for low, orig in names_by_lower.items()
        if low.startswith("xl/worksheets/sheet") and low.endswith(".xml")
    ]

    def _nat_key(p: str) -> tuple[int, str]:
        m = _SHEET_NUM_RE.search(Path(p).stem)
        return (int(m.group(1)) if m else 0, p)

    ws_members.sort(key=_nat_key)
    return [(Path(m).stem, m) for m in ws_members]


def _parse_worksheet_rows(xml_bytes: bytes, shared_strings: list[str]) -> list[list[str]]:
    root = ET.fromstring(xml_bytes)
    sheet_data = None
    for child in root:
        if _local_tag(child.tag) == "sheetData":
            sheet_data = child
            break
    if sheet_data is None:
        return []

    rows_sparse: dict[int, dict[int, str]] = {}
    max_col = -1
    seq_row = 0

    for row_elem in sheet_data:
        if _local_tag(row_elem.tag) != "row":
            continue
        r_attr = row_elem.attrib.get("r")
        row_idx = (int(r_attr) - 1) if (r_attr and r_attr.isdigit()) else seq_row
        seq_row = row_idx + 1
        row_cells = rows_sparse.setdefault(row_idx, {})
        next_col = 0

        for c_elem in row_elem:
            if _local_tag(c_elem.tag) != "c":
                continue
            ref = c_elem.attrib.get("r", "")
            m = _CELL_REF_RE.match(ref)
            if m:
                col_idx = _col_letters_to_idx(m.group(1))
            else:
                col_idx = next_col
            next_col = col_idx + 1

            ctype = c_elem.attrib.get("t", "n")
            val_text = ""
            v_elem = None
            is_elem = None
            for sub in c_elem:
                stag = _local_tag(sub.tag)
                if stag == "v":
                    v_elem = sub
                elif stag == "is":
                    is_elem = sub

            if ctype == "s":
                if v_elem is not None and v_elem.text is not None:
                    try:
                        s_idx = int(v_elem.text.strip())
                        if 0 <= s_idx < len(shared_strings):
                            val_text = shared_strings[s_idx]
                    except ValueError:
                        val_text = ""
            elif ctype == "inlineStr":
                if is_elem is not None:
                    val_text = _extract_rich_text(is_elem)
            elif ctype == "b":
                if v_elem is not None and v_elem.text is not None:
                    val_text = "TRUE" if v_elem.text.strip() == "1" else "FALSE"
            else:
                if v_elem is not None and v_elem.text is not None:
                    val_text = v_elem.text.strip()

            if val_text != "":
                row_cells[col_idx] = val_text
                if col_idx > max_col:
                    max_col = col_idx

    if max_col < 0:
        return []

    out_rows: list[list[str]] = []
    for r_idx in sorted(rows_sparse):
        cells = rows_sparse[r_idx]
        if not cells:
            continue
        row_list = [cells.get(c, "") for c in range(max_col + 1)]
        if any(cell.strip() != "" for cell in row_list):
            out_rows.append(row_list)
    return out_rows


def parse_xlsx_bytes(xlsx_bytes: bytes) -> dict[str, list[list[str]]]:
    """Parse an .xlsx archive in memory into {sheet_name: list_of_rows}."""
    with zipfile.ZipFile(io.BytesIO(xlsx_bytes), "r") as zf:
        names_by_lower = {n.lower(): n for n in zf.namelist() if not n.endswith("/")}
        ss_key = names_by_lower.get("xl/sharedstrings.xml")
        shared_strings = _parse_shared_strings(zf.read(ss_key)) if ss_key else []
        sheets: dict[str, list[list[str]]] = {}
        for sname, member in _resolve_sheet_entries(zf):
            sheets[sname] = _parse_worksheet_rows(zf.read(member), shared_strings)
        return sheets


# ---------------------------------------------------------------------------
# Permutation Tests (10,000 resamples, fixed seed)
# ---------------------------------------------------------------------------
def two_sample_perm_p_gt(
    group_hi: list[float],
    group_lo: list[float],
    seed: int = PERM_SEED,
    n_perm: int = N_PERM,
) -> float:
    """One-sided permutation p-value for H1: mean(group_hi) > mean(group_lo)."""
    if not group_hi or not group_lo:
        return 1.0
    pooled = list(group_hi) + list(group_lo)
    n_hi = len(group_hi)
    n_lo = len(group_lo)
    obs = (sum(group_hi) / n_hi) - (sum(group_lo) / n_lo)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(pooled)
        m_hi = sum(pooled[:n_hi]) / n_hi
        m_lo = sum(pooled[n_hi:]) / n_lo
        if (m_hi - m_lo) >= obs - 1e-15:
            ge += 1
    return (ge + 1) / (n_perm + 1)


def paired_perm_p_gt(
    diffs: list[float],
    seed: int = PERM_SEED,
    n_perm: int = N_PERM,
) -> float:
    """One-sided sign-flip permutation p-value for H1: mean(diffs) > 0."""
    if not diffs:
        return 1.0
    obs = sum(diffs) / len(diffs)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        s = sum(d if rng.random() < 0.5 else -d for d in diffs) / len(diffs)
        if s >= obs - 1e-15:
            ge += 1
    return (ge + 1) / (n_perm + 1)


# ---------------------------------------------------------------------------
# Fail-Closed Blind Schema Resolution & Evaluation
# ---------------------------------------------------------------------------
def _try_float(val: str) -> float | None:
    s = val.strip()
    if s.lower() in ("", "na", "nan", "none", "null", "n/a", "."):
        return None
    try:
        fv = float(s)
    except ValueError:
        return None
    return fv if math.isfinite(fv) else None


def _norm_tokens(text: str) -> str:
    s = re.sub(r"([a-z])([A-Z])", r"\1 \2", text.strip())
    s = re.sub(r"(\d)([A-Za-z])", r"\1 \2", s)
    s = re.sub(r"([A-Za-z])(\d)", r"\1 \2", s)
    s = re.sub(r"[^a-z0-9]+", " ", s.lower()).strip()
    return s


def _classify_group(val: str, legend: dict[str, str] | None = None) -> str | None:
    raw = val.strip()
    if not raw:
        return None
    if legend and raw in legend:
        return legend[raw]
    s = _norm_tokens(raw)
    if not s:
        return None
    # Explicit negation of reactivation/reminder -> standard extinction
    if re.search(r"\b(no|non|without)\s*(rem|remind|reminder|react|reactivation|rec|recon|ret)\b", s):
        return "extinction"
    has_rec = bool(
        re.search(
            r"\b(rec|recon|reconsolidation|react|reactivation|remind|reminder|within|10\s*m|10\s*min|10\s*minute|paired)\b",
            s,
        )
    )
    has_ext = bool(
        re.search(
            r"\b(ext|extinction|outside|control|ctrl|delay|delayed|6\s*h|6\s*hr|6\s*hour|standard|alone|unpaired)\b",
            s,
        )
    )
    if has_rec:
        return "reconsolidation"
    if has_ext:
        return "extinction"
    return None


def _extract_workbook_group_legend(sheets: dict[str, list[list[str]]]) -> dict[str, str]:
    """Extract explicit numeric code legend ONLY if unambiguously stated in text cells."""
    legend: dict[str, str] = {}
    pattern = re.compile(r"(?:^|\b)(\d+)\s*(?:=|:|-|->)\s*([A-Za-z0-9_+/\- ]{2,40})")
    for rows in sheets.values():
        for row in rows[:25]:
            for cell in row:
                for m in pattern.finditer(cell):
                    code, label = m.group(1).strip(), m.group(2).strip()
                    cls = _classify_group(label)
                    if cls is not None:
                        if code in legend and legend[code] != cls:
                            return {}
                        legend[code] = cls
    return legend


def _extract_table(rows: list[list[str]]) -> tuple[list[str], list[dict[str, str]]] | None:
    """Locate the header row and build dict rows cleanly."""
    header_idx: int | None = None
    for idx, row in enumerate(rows[:10]):
        non_empty = [c.strip() for c in row if c.strip() != ""]
        alpha_cells = [c for c in non_empty if re.search(r"[A-Za-z]", c) and _try_float(c) is None]
        if len(non_empty) >= 2 and len(alpha_cells) >= 2:
            header_idx = idx
            break
    if header_idx is None:
        return None

    raw_headers = rows[header_idx]
    headers: list[str] = []
    seen: dict[str, int] = {}
    for i, h in enumerate(raw_headers):
        base = h.strip() or f"col_{i}"
        count = seen.get(base, 0) + 1
        seen[base] = count
        headers.append(base if count == 1 else f"{base}__{count}")

    dict_rows: list[dict[str, str]] = []
    for row in rows[header_idx + 1 :]:
        padded = row + [""] * max(0, len(headers) - len(row))
        rec = {headers[i]: padded[i].strip() for i in range(len(headers))}
        if any(v != "" for v in rec.values()):
            dict_rows.append(rec)
    return headers, dict_rows


def _is_cs_plus(header: str) -> bool:
    low = header.lower()
    if "cs+" in low or "cs_+" in low or "csplus" in low or "cs_plus" in low:
        return True
    toks = _norm_tokens(header).split()
    return "csp" in toks or ("cs" in toks and "plus" in toks)


def _is_cs_minus(header: str) -> bool:
    low = header.lower()
    if "cs-" in low or "cs_-" in low or "csminus" in low or "cs_minus" in low:
        return True
    toks = _norm_tokens(header).split()
    return "csm" in toks or ("cs" in toks and "minus" in toks)


def _is_diff_col(header: str) -> bool:
    low = header.lower()
    if "cs+-cs-" in low.replace(" ", "") or "cs+ - cs-" in low:
        return True
    toks = set(_norm_tokens(header).split())
    return bool(toks & {"diff", "differential", "delta", "contrast", "rof", "return", "recovery"})


def _is_return_phase(header: str) -> bool:
    toks = set(_norm_tokens(header).split())
    low = header.lower()
    if any(k in low for k in ("return", "reinst", "renew", "follow", "18m", "18_m", "18mo", "reacq", "reext", "retest")):
        return True
    return bool(toks & {"rof", "recovery", "retention", "recall", "spont", "test"})


def _is_ext_phase(header: str) -> bool:
    low = header.lower()
    if "reext" in low or "re_ext" in low or "re-ext" in low:
        return False
    toks = set(_norm_tokens(header).split())
    return any(k in low for k in ("ext", "extinction")) or bool(toks & {"ex", "ext", "extinction"})


def _find_group_col(headers: list[str], rows: list[dict[str, str]], legend: dict[str, str]) -> str | None:
    group_priors = [
        h
        for h in headers
        if re.search(r"\b(group|cond|condition|arm|treatment|exp\s*grou)\b", _norm_tokens(h))
    ]
    candidates = group_priors if group_priors else headers
    best_col: str | None = None
    best_score = (0, 0)
    for col in candidates:
        n_ext = 0
        n_rec = 0
        for r in rows:
            cls = _classify_group(r.get(col, ""), legend)
            if cls == "extinction":
                n_ext += 1
            elif cls == "reconsolidation":
                n_rec += 1
        if n_ext >= 5 and n_rec >= 5:
            score = (min(n_ext, n_rec), n_ext + n_rec)
            if score > best_score:
                best_score = score
                best_col = col
    return best_col


def _find_id_col(headers: list[str], group_col: str) -> str | None:
    for h in headers:
        if h == group_col:
            continue
        toks = set(_norm_tokens(h).split())
        if toks & {"id", "sub", "subj", "subject", "participant", "pp", "vp", "pat", "case", "subid"}:
            return h
    return None


def _resolve_wide_return_of_fear(
    headers: list[str],
    rows: list[dict[str, str]],
    group_col: str,
    legend: dict[str, str],
) -> tuple[str, list[float], list[float]] | None:
    """Resolve unambiguous return-of-fear metric in wide (1-row-per-subject) format."""
    grouped_rows: list[tuple[str, dict[str, str]]] = []
    for r in rows:
        cls = _classify_group(r.get(group_col, ""), legend)
        if cls in ("extinction", "reconsolidation"):
            grouped_rows.append((cls, r))
    if not grouped_rows:
        return None

    num_cols: list[str] = []
    for h in headers:
        if h == group_col:
            continue
        vals = [_try_float(r.get(h, "")) for _, r in grouped_rows]
        if sum(v is not None for v in vals) >= max(10, int(0.5 * len(grouped_rows))):
            num_cols.append(h)

    if not num_cols:
        return None

    # Helper to extract two group value lists given a per-row extractor
    def _collect(extractor: Any) -> tuple[list[float], list[float]] | None:
        ext_v: list[float] = []
        rec_v: list[float] = []
        for cls, r in grouped_rows:
            val = extractor(r)
            if val is None or not math.isfinite(val):
                continue
            if cls == "extinction":
                ext_v.append(val)
            else:
                rec_v.append(val)
        if len(ext_v) >= 5 and len(rec_v) >= 5:
            return ext_v, rec_v
        return None

    # Mode 1: Single explicit return-of-fear / contrast column (e.g. Return, ROF, Reinst_diff)
    ret_cols = [h for h in num_cols if _is_return_phase(h)]
    bare_ret_contrasts = [
        h for h in ret_cols if _is_diff_col(h) or (not _is_cs_plus(h) and not _is_cs_minus(h))
    ]
    explicit_rof = [
        h
        for h in bare_ret_contrasts
        if any(k in h.lower() for k in ("return", "rof", "recovery")) or _is_diff_col(h)
    ]
    if len(explicit_rof) == 1 and not any(_is_cs_plus(h) or _is_cs_minus(h) for h in ret_cols):
        col = explicit_rof[0]
        res = _collect(lambda r, c=col: _try_float(r.get(c, "")))
        if res is not None:
            return f"column:{col}", res[0], res[1]

    # Mode 2: Matched (Test CS+ - Test CS-) - (Ext CS+ - Ext CS-) or Test - Ext
    ret_plus = [h for h in ret_cols if _is_cs_plus(h) and not _is_cs_minus(h)]
    ret_minus = [h for h in ret_cols if _is_cs_minus(h) and not _is_cs_plus(h)]
    ext_cols = [h for h in num_cols if _is_ext_phase(h) and not _is_return_phase(h)]
    ext_plus = [h for h in ext_cols if _is_cs_plus(h) and not _is_cs_minus(h)]
    ext_minus = [h for h in ext_cols if _is_cs_minus(h) and not _is_cs_plus(h)]

    if len(ret_plus) == 1 and len(ret_minus) == 1 and len(ext_plus) == 1 and len(ext_minus) == 1:
        rp, rm, ep, em = ret_plus[0], ret_minus[0], ext_plus[0], ext_minus[0]

        def _did_ext(r: dict[str, str]) -> float | None:
            a, b, c, d = _try_float(r.get(rp, "")), _try_float(r.get(rm, "")), _try_float(r.get(ep, "")), _try_float(r.get(em, ""))
            if None in (a, b, c, d):
                return None
            return (a - b) - (c - d)  # type: ignore[operator]

        res = _collect(_did_ext)
        if res is not None:
            return f"({rp} - {rm}) - ({ep} - {em})", res[0], res[1]

    # Mode 2b: Unique return phase column minus unique extinction phase column
    ext_contrasts = [h for h in ext_cols if _is_diff_col(h) or (not _is_cs_plus(h) and not _is_cs_minus(h))]
    if len(bare_ret_contrasts) == 1 and len(ext_contrasts) == 1:
        rc, ec = bare_ret_contrasts[0], ext_contrasts[0]

        def _diff_phases(r: dict[str, str]) -> float | None:
            a, b = _try_float(r.get(rc, "")), _try_float(r.get(ec, ""))
            return None if (a is None or b is None) else (a - b)

        res = _collect(_diff_phases)
        if res is not None:
            return f"({rc} - {ec})", res[0], res[1]

    # Mode 3: Matched return-phase CS+ - CS- differential
    if len(ret_plus) == 1 and len(ret_minus) == 1 and not ext_cols:
        rp, rm = ret_plus[0], ret_minus[0]

        def _cs_diff(r: dict[str, str]) -> float | None:
            a, b = _try_float(r.get(rp, "")), _try_float(r.get(rm, ""))
            return None if (a is None or b is None) else (a - b)

        res = _collect(_cs_diff)
        if res is not None:
            return f"({rp} - {rm})", res[0], res[1]

    # Mode 4: Single unambiguous return-phase column (when no separate Ext or CS+/CS- columns exist)
    if len(bare_ret_contrasts) == 1 and not ext_cols and not ret_plus and not ret_minus:
        col = bare_ret_contrasts[0]
        res = _collect(lambda r, c=col: _try_float(r.get(c, "")))
        if res is not None:
            return f"column:{col}", res[0], res[1]

    return None


def _resolve_long_return_of_fear(
    headers: list[str],
    rows: list[dict[str, str]],
    group_col: str,
    id_col: str,
    legend: dict[str, str],
) -> tuple[str, list[float], list[float]] | None:
    """Aggregate repeated-row long tables per subject ONLY if phase + stimulus/value are unambiguous."""
    phase_col = next(
        (h for h in headers if re.search(r"\b(phase|session|stage|time|day|period)\b", _norm_tokens(h))),
        None,
    )
    stim_col = next(
        (h for h in headers if re.search(r"\b(stim|stimulus|cs|cue|type)\b", _norm_tokens(h))),
        None,
    )
    val_cols = [
        h
        for h in headers
        if h not in (group_col, id_col, phase_col, stim_col)
        and any(k in h.lower() for k in ("scr", "eda", "resp", "amp", "score", "val", "diff"))
    ]
    if not phase_col or len(val_cols) != 1:
        return None
    val_col = val_cols[0]

    sub_group: dict[str, str] = {}
    by_sub: dict[str, dict[str, dict[str, list[float]]]] = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))

    for r in rows:
        sid = r.get(id_col, "").strip()
        cls = _classify_group(r.get(group_col, ""), legend)
        ph_raw = r.get(phase_col, "").strip()
        fv = _try_float(r.get(val_col, ""))
        if not sid or cls is None or fv is None:
            continue
        if _is_return_phase(ph_raw):
            ph_key = "return"
        elif _is_ext_phase(ph_raw):
            ph_key = "ext"
        else:
            continue

        if stim_col:
            st_raw = r.get(stim_col, "").strip()
            if _is_cs_plus(st_raw) or st_raw in ("1", "+"):
                st_key = "csp"
            elif _is_cs_minus(st_raw) or st_raw in ("2", "0", "-"):
                st_key = "csm"
            else:
                continue
        else:
            st_key = "diff"
        sub_group[sid] = cls
        by_sub[sid][ph_key][st_key].append(fv)

    ext_vals: list[float] = []
    rec_vals: list[float] = []
    for sid, ph_map in by_sub.items():
        if "return" not in ph_map:
            continue
        if stim_col:
            if "csp" not in ph_map["return"] or "csm" not in ph_map["return"]:
                continue
            ret_score = (sum(ph_map["return"]["csp"]) / len(ph_map["return"]["csp"])) - (
                sum(ph_map["return"]["csm"]) / len(ph_map["return"]["csm"])
            )
            if "ext" in ph_map and "csp" in ph_map["ext"] and "csm" in ph_map["ext"]:
                ext_score = (sum(ph_map["ext"]["csp"]) / len(ph_map["ext"]["csp"])) - (
                    sum(ph_map["ext"]["csm"]) / len(ph_map["ext"]["csm"])
                )
                score = ret_score - ext_score
            else:
                score = ret_score
        else:
            ret_vals = ph_map["return"]["diff"]
            ret_score = sum(ret_vals) / len(ret_vals)
            if "ext" in ph_map and ph_map["ext"]["diff"]:
                ext_score = sum(ph_map["ext"]["diff"]) / len(ph_map["ext"]["diff"])
                score = ret_score - ext_score
            else:
                score = ret_score

        if sub_group[sid] == "extinction":
            ext_vals.append(score)
        else:
            rec_vals.append(score)

    if len(ext_vals) >= 5 and len(rec_vals) >= 5:
        return f"long_agg:{val_col}(by {phase_col})", ext_vals, rec_vals
    return None


def evaluate_xlsx_bytes_blind(xlsx_bytes: bytes, *, source_label: str = TARGET_XLSX_MEMBER) -> dict[str, Any]:
    """Evaluate a parsed .xlsx workbook against the two pre-registered blind gates."""
    sheets = parse_xlsx_bytes(xlsx_bytes)
    legend = _extract_workbook_group_legend(sheets)
    sheet_summaries: list[dict[str, Any]] = []

    for sname, raw_rows in sheets.items():
        extracted = _extract_table(raw_rows)
        if extracted is None:
            sheet_summaries.append({"sheet": sname, "n_rows": len(raw_rows), "status": "no_table_header"})
            continue
        headers, dict_rows = extracted
        group_col = _find_group_col(headers, dict_rows, legend)
        sheet_summaries.append(
            {
                "sheet": sname,
                "n_rows": len(dict_rows),
                "headers": headers,
                "detected_group_col": group_col,
            }
        )
        if not group_col:
            continue

        id_col = _find_id_col(headers, group_col)
        resolved: tuple[str, list[float], list[float]] | None = None
        if id_col:
            ids = [r.get(id_col, "").strip() for r in dict_rows if r.get(id_col, "").strip()]
            if ids and len(set(ids)) < 0.8 * len(ids):
                resolved = _resolve_long_return_of_fear(headers, dict_rows, group_col, id_col, legend)
            else:
                resolved = _resolve_wide_return_of_fear(headers, dict_rows, group_col, legend)
        else:
            resolved = _resolve_wide_return_of_fear(headers, dict_rows, group_col, legend)

        if resolved is None:
            continue

        metric_expr, ext_vals, rec_vals = resolved
        mean_ext = sum(ext_vals) / len(ext_vals)
        mean_rec = sum(rec_vals) / len(rec_vals)
        diff = mean_ext - mean_rec
        p_h1 = two_sample_perm_p_gt(ext_vals, rec_vals)
        p_rec_gt_0 = paired_perm_p_gt(rec_vals)
        p_ext_gt_0 = paired_perm_p_gt(ext_vals)

        h1_pass = (diff > 0.0) and (p_h1 < 0.05)
        h2_pass = (len(rec_vals) >= 5) and (p_rec_gt_0 >= 0.05)

        return {
            "epistemic_status": "PRE_REGISTERED_BLIND",
            "source_member": source_label,
            "xlsx_sha256": sha256_bytes(xlsx_bytes),
            "sheet_used": sname,
            "group_col": group_col,
            "metric_resolved": metric_expr,
            "n_extinction": len(ext_vals),
            "n_reconsolidation": len(rec_vals),
            "mean_extinction_return": round(mean_ext, 6),
            "mean_reconsolidation_return": round(mean_rec, 6),
            "diff_extinction_minus_reconsolidation": round(diff, 6),
            "p_h1_extinction_gt_reconsolidation": round(p_h1, 6),
            "p_h2_reconsolidation_return_gt_0": round(p_rec_gt_0, 6),
            "p_diagnostic_extinction_return_gt_0": round(p_ext_gt_0, 6),
            "sheets_inspected": sheet_summaries,
            "verdicts": {
                "E3v3_H1_standard_extinction_returns_more_than_reconsolidation": "PASS" if h1_pass else "DEFEATED",
                "E3v3_H2_reconsolidation_group_lacks_significant_return": "PASS" if h2_pass else "DEFEATED",
            },
        }

    return {
        "epistemic_status": "PRE_REGISTERED_BLIND",
        "source_member": source_label,
        "xlsx_sha256": sha256_bytes(xlsx_bytes),
        "sheets_inspected": sheet_summaries,
        "reason": "Fail-closed VOID: workbook columns lack unambiguous return-of-fear and standard-extinction vs reconsolidation group contrast.",
        "verdicts": {
            "E3v3_H1_standard_extinction_returns_more_than_reconsolidation": "VOID",
            "E3v3_H2_reconsolidation_group_lacks_significant_return": "VOID",
        },
    }


def eval_zenodo_5014942_xlsx_blind() -> dict[str, Any]:
    """Download Data.zip (post-freeze) and evaluate SCRdataAndGroup.xlsx blind."""
    zpath = _download_if_missing(ZENODO_5014942_URL, RAW_LARGE_DIR / "zenodo_5014942" / "Data.zip")
    zsha = sha256_file(zpath)
    with zipfile.ZipFile(zpath, "r") as zf:
        members = [info.filename for info in zf.infolist() if not info.is_dir()]
        target = next((m for m in members if m == TARGET_XLSX_MEMBER), None)
        if target is None:
            target = next((m for m in members if m.lower().endswith("scrdataandgroup.xlsx")), None)
        if target is None:
            return {
                "epistemic_status": "PRE_REGISTERED_BLIND",
                "dataset_sha256": zsha,
                "archive_members": members,
                "reason": f"Fail-closed VOID: {TARGET_XLSX_MEMBER} not found inside Data.zip.",
                "verdicts": {
                    "E3v3_H1_standard_extinction_returns_more_than_reconsolidation": "VOID",
                    "E3v3_H2_reconsolidation_group_lacks_significant_return": "VOID",
                },
            }
        xlsx_bytes = zf.read(target)

    res = evaluate_xlsx_bytes_blind(xlsx_bytes, source_label=target)
    res["dataset_sha256"] = zsha
    return res


# ---------------------------------------------------------------------------
# Freeze & Daoli Audit
# ---------------------------------------------------------------------------
def write_freeze() -> dict[str, Any]:
    """Write FREEZE-SPEC.json locking PROTOCOL.md and eval_e3_v3.py before downloading Data.zip."""
    hashes = {rel: sha256_file(HERE / rel) for rel in FROZEN_FILES}
    spec = {
        "schema": "emp1-e3-v3-freeze-v1",
        "experiment": "EMP1-E3 v3 (Zenodo 5014942 SCRdataAndGroup.xlsx Blind Reconsolidation vs Extinction Follow-Up)",
        "file_sha256": hashes,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze() -> dict[str, Any]:
    """Verify FROZEN_FILES match FREEZE-SPEC.json SHA-256 hashes."""
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, expected in spec["file_sha256"].items():
        actual = sha256_file(HERE / rel)
        if actual != expected:
            raise RuntimeError(f"Freeze mismatch on {rel}: {actual} != {expected}")
    return spec


def run_daoli_audit(recon_res: dict[str, Any]) -> dict[str, Any]:
    """Run tools/daoli.py audit-trajectory --json on the pre-registered blind verdicts."""
    verdicts = recon_res["verdicts"]
    obs = [1 if v == "PASS" else 0 for v in verdicts.values() if v in ("PASS", "DEFEATED")]
    if not obs:
        obs = [0]

    n_ext = recon_res.get("n_extinction", 0)
    n_rec = recon_res.get("n_reconsolidation", 0)
    daoli_spec = {
        "dataset": "emp1_e3_v3_zenodo_5014942_reconsolidation",
        "alpha": "1/20",
        "arch_premises": [
            {
                "premise_id": "P_E3V3_BLIND_SEPARATION",
                "statement": "PROTOCOL.md and eval_e3_v3.py SHA-256 frozen before downloading Zenodo 5014942 Data.zip; fail-closed VOID on ambiguous schemas",
                "evidence_basis": f"n_extinction={n_ext}, n_reconsolidation={n_rec}, xlsx_sha256={recon_res.get('xlsx_sha256', 'none')[:12]}",
                "mechanism": "SHA-256 freeze lock + pure-stdlib OOXML reader + 10,000-resampling permutation tests",
                "scope_condition": "CC0-1.0 Zenodo 5014942 Data/SCRdataAndGroup/SCRdataAndGroup.xlsx",
                "lean_ref": "DualTraceExtinction.extinction_lid_preserves_conditioned_trace",
            }
        ],
        "streams": [
            {
                "premise_id": "P_E3V3_BLIND_STREAM",
                "statement": "Third-round pre-registered blind test on 18-month human amygdala reconsolidation vs standard extinction follow-up",
                "method": "betting_kt",
                "p0": "1/2",
                "observations": obs,
                "lean_ref": "DualTraceExtinction.dual_trace_beats_single_scalar",
                "notes": f"Verdicts verbatim: {json.dumps(verdicts, sort_keys=True)}",
            }
        ],
        "blind_spot_premises": [
            {
                "premise_id": "P_E3V3_RECONSOLIDATION_LATENT_TRACE_SCOPE",
                "statement": "Surface 18-month peripheral SCR contrast alone cannot distinguish permanent engram erasure from residual subcortical reactivation capacity under unprobed stressors or pharmacological reinstatement",
                "evidence_basis": "Agren/Bjorkstrand 18-month SCR follow-up observational boundary",
                "blind_channel": "18m_peripheral_scr_without_direct_engram_or_pharmacological_probe",
                "hidden_state_or_witness": "latent_subcortical_amygdala_engram_reactivation_potential",
                "indistinguishable_tv": 0,
                "required_external_probe": "independent_preregistered_reconsolidation_replication_with_multi_modal_stress_challenge",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            }
        ],
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    spec_path = RESULTS_DIR / "daoli_spec.json"
    spec_path.write_text(json.dumps(daoli_spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(REPO_ROOT / "tools" / "daoli.py"), "audit-trajectory", str(spec_path), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


def main() -> None:
    parser = argparse.ArgumentParser(description="EMP1-E3 v3 pre-registered blind evaluator")
    parser.add_argument("--mode", choices=("freeze", "run"), required=True)
    args = parser.parse_args()

    if args.mode == "freeze":
        spec = write_freeze()
        print("FROZEN", json.dumps(spec["file_sha256"]))
        return

    verify_freeze()
    recon_res = eval_zenodo_5014942_xlsx_blind()
    ledger = run_daoli_audit(recon_res)

    report = {
        "schema": "emp1-e3-v3-report-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "pre_registered_blind": recon_res,
        "daoli_audit": ledger,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    (RESULTS_DIR / "e3_v3_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(
        json.dumps(ledger, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print("E3_V3_DONE verdicts:", json.dumps(recon_res["verdicts"]))


if __name__ == "__main__":
    main()
