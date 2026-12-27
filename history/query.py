#!/usr/bin/env python3
"""Read-only query CLI: has this been done before, in the present library or an earlier one?

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert`` statements, ZERO floating-point literals).

Five views, one command (``--all`` searches all of them):
  1. Atlas       ``history/archaeology/data/atlas.json`` (curated cards, ``DE-01..DE-47`` red cards,
                 per-card ``status`` / ``resolved_by`` verdict freshness)
  2. Pieces      ``history/pieces/MANIFEST.json`` (unpacked, sanitized source files)
  3. Branches    ``history/branches/MANIFEST.json`` (diff overlays of unmerged branches)
  4. Explorations ``history/explorations/INVENTORY.json`` (frozen payload paths)
  5. Salvage     ``history/SALVAGE-INDEX.json`` (``refs/salvage/*`` snapshot metadata)

Backlinks (``--refs KEY``) are derived live from ``docs/KEYS.toml`` (namespace names only), from
``formal/Dao/**/*.lean`` declarations, and from a literal scan: nothing is hand-maintained.

A query of two or more words (or eight Chinese characters) is also looked for inside the files: the
present Lean, the Lean kept in ``history/`` and in the commit of ``archive/v1-final``, and the old
library's results as told in words. Not read: ``refs/salvage``, scripts, Wen files, the Lean in
``wen/scripts`` and ``wen/tests``, and drafts and working copies in the archive. With a filter such
as ``--pieces`` the files are not looked into. One word looks in names and cards only; add ``--text`` to look
inside. This ranks files by shared words: a hit may be unrelated, and finding nothing that fits does
not show that a result is new. The Lean files are in English. What works best is the statement itself;
then ask again in other words, such as its mathematical terms.

Examples:
  python3 -B -O history/query.py "Where someone sees only a reading, the largest set of states \
      from which one action can always be chosen that keeps the guard"
  python3 -B -O history/query.py UmegakiDPI
  python3 -B -O history/query.py --all 大同
  python3 -B -O history/query.py DE-06
  python3 -B -O history/query.py --red-cards --numbered --limit 44
  python3 -B -O history/query.py --refs splitPassesBad
  python3 -B -O history/query.py --branches 29d6783ebd
  python3 -B -O history/query.py --domain physics-quantum --grade A
"""
from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

sys.dont_write_bytecode = True
from typing import Any

try:
    import tomllib
except ImportError:  # pragma: no cover - Python < 3.11
    tomllib = None  # type: ignore[assignment]

VALID_GRADES: tuple[str, ...] = ("A", "B", "C", "D")
VALID_ACTIONS: tuple[str, ...] = ("keep", "harvest", "archive_ref", "freeze_retire")
VALID_LENSES: tuple[str, ...] = ("truth", "farthest", "connection", "wisdom", "dynamics")
VALID_STATUSES: tuple[str, ...] = ("standing", "narrowed", "resolved")

_GRADE_RANK: dict[str, int] = {"A": 0, "B": 1, "C": 2, "D": 3}

HISTORY_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HISTORY_DIR.parent
ATLAS_PATH: Path = HISTORY_DIR / "archaeology" / "data" / "atlas.json"
MANIFEST_PATH: Path = HISTORY_DIR / "pieces" / "MANIFEST.json"
INVENTORY_PATH: Path = HISTORY_DIR / "explorations" / "INVENTORY.json"
BRANCHES_MANIFEST_PATH: Path = HISTORY_DIR / "branches" / "MANIFEST.json"
SALVAGE_INDEX_PATH: Path = HISTORY_DIR / "SALVAGE-INDEX.json"
KEYS_PATH: Path = REPO_ROOT / "docs" / "KEYS.toml"
# The commit archive/v1-final points to. A fresh clone may lack the tag, not the commit.
ARCHIVE_COMMIT: str = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
DYNAMICS_GIT_SPEC: str = f"{ARCHIVE_COMMIT}:theories/becoming/results/atlas/entries/dynamics.json"
PRESENT_LEAN_ROOTS: tuple[str, ...] = ("formal/Dao", "wen/proofs", "wen/bridges")
EARLIER_LEAN_ROOTS: tuple[str, ...] = (
    "history",
    "wen/history",
    "docs/design/formal-spine-review",
    "empirical/synthetic",
)
UNREAD_LEAN_ROOTS: tuple[str, ...] = ("wen/scripts", "wen/tests")
NEVER_READ: str = f"refs/salvage, scripts, Wen files, and the Lean in {' and '.join(UNREAD_LEAN_ROOTS)}"
OLD_RECORDS_ROOT: str = "theories/becoming/results/records"
OLD_WORKING_COPIES_RE: re.Pattern[str] = re.compile(
    r"/runs?/|-runs/|/history/(?!becoming/)|/development/|/sources/|-verification/"
)

RED_CARD_ID_RE: re.Pattern[str] = re.compile(r"^DE-(?:0[1-9]|[1-9]\d+)$", re.ASCII)

# Bilingual / spelling aliases: a query equal (case-insensitive) to any member searches all members.
ALIAS_GROUPS: tuple[tuple[str, ...], ...] = (
    ("大同", "大同未来", "datong"),
    ("中华变化论", "变化论", "zhonghua"),
    ("kernel-0", "kernel0"),
    ("meos1", "meos-1"),
)

# Atlas domain labels vs. history/pieces domain directory names.
DOMAIN_ALIAS_GROUPS: tuple[tuple[str, ...], ...] = (
    ("physics-quantum", "physics-and-quantum"),
    ("learning-ml", "learning-and-ml"),
    ("biology-ecology", "life-and-ecology"),
    ("foundation", "foundations-and-logic"),
    ("language-wen", "language-and-codes"),
    ("cognition-affect", "cognition-and-aesthetics"),
    ("alignment", "alignment-and-governance"),
)

# Provenance facts about branch source commits that a reader must not lose.
BRANCH_PROVENANCE: dict[str, str] = {
    "137138470c": (
        "commit message: 'Local recovery only ... (unreviewed working files, retain provenance, "
        "do not publish)'"
    ),
}

BRANCH_OVERLAY_NOTE: str = (
    "diff overlays relative to each branch's merge-base, not full repo copies"
)

# --refs scanning
_SCAN_SUFFIXES: frozenset[str] = frozenset(
    {".md", ".lean", ".py", ".rs", ".json", ".toml", ".wen", ".wen4", ".mjs", ".js", ".txt", ".yml", ".yaml"}
)
_SCAN_SKIP_FILES: frozenset[str] = frozenset(
    {"MANIFEST.json", "INVENTORY.json", "SALVAGE-INDEX.json", "atlas.json", "lean.json", "index.html"}
)
_SCAN_SKIP_PATHS: frozenset[str] = frozenset({"history/query.py", "history/test_query.py"})
_SCAN_MAX_BYTES: int = 3_000_000
_DEFAULT_SKIP_DIRS: tuple[str, ...] = (".git", ".lake", "target", "node_modules", "__pycache__", "dist")
_DEFAULT_SCAN_ROOTS: tuple[str, ...] = ("docs", "formal", "empirical", "wen", "mirror", "agent_guard", "history")
_LEAN_DECL_RE: re.Pattern[str] = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\s+([^\s:({\[]+)"
)


def _parse_multi_choice(
    raw_values: list[str] | None,
    *,
    allowed: tuple[str, ...],
    flag_name: str,
    uppercase: bool = False,
) -> tuple[str, ...]:
    if not raw_values:
        return ()
    allowed_set = set(allowed)
    picked: list[str] = []
    seen: set[str] = set()
    for raw in raw_values:
        for part in raw.split(","):
            token = part.strip()
            if not token:
                continue
            norm = token.upper() if uppercase else token.lower()
            if norm not in allowed_set:
                choices_str = ", ".join(allowed)
                raise ValueError(
                    f"Invalid value {token!r} for {flag_name}; expected one of: {choices_str}"
                )
            if norm not in seen:
                seen.add(norm)
                picked.append(norm)
    return tuple(picked)


def _load_json(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Required history index not found: {path}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path}")
    return data


def _expand_terms(query: str) -> tuple[str, ...]:
    """Lower-cased search terms for a query, expanded through the bilingual alias map."""
    q = query.strip().lower()
    if not q:
        return ()
    for group in ALIAS_GROUPS:
        if q in group:
            return group
    return (q,)


def _domain_terms(domain: str) -> tuple[str, ...]:
    d = domain.strip().lower()
    if not d:
        return ()
    for group in DOMAIN_ALIAS_GROUPS:
        if d in group:
            return group
    return (d,)


def _piece_domain_from_path(history_path: str) -> str:
    if not history_path.startswith("history/pieces/"):
        return ""
    parts = history_path.split("/")
    return parts[2].lower() if len(parts) >= 3 else ""


def _has(text_lower: str, terms: tuple[str, ...]) -> bool:
    return any(t in text_lower for t in terms)


def _index_manifest_for_item(
    history_path: str,
    manifest_entries: list[dict[str, Any]],
) -> list[str]:
    if not history_path:
        return []
    prefix = history_path.rstrip("/") + "/"
    matched: list[str] = []
    for entry in manifest_entries:
        ep = str(entry.get("path") or "")
        if ep == history_path or ep.startswith(prefix):
            matched.append(ep)
    return matched


def _item_match_rank(
    item: dict[str, Any],
    terms: tuple[str, ...],
    linked_manifest_paths: list[str],
) -> int | None:
    """Return a priority rank (lower is better) if item matches any term, else None."""
    if not terms:
        return 0

    item_id = str(item.get("id") or "").lower()
    if item_id in terms:
        return 0
    if _has(item_id, terms):
        return 1

    title = str(item.get("title") or "").lower()
    member_pkgs = [str(p).lower() for p in (item.get("member_packages") or [])]
    if _has(title, terms) or any(_has(pkg, terms) for pkg in member_pkgs):
        return 2

    history_path = str(item.get("history_path") or "").lower()
    location = str(item.get("location") or "").lower()
    head_rel_path = str(item.get("head_rel_path") or "").lower()
    related = [str(p).lower() for p in (item.get("related_paths") or [])]
    if (
        _has(history_path, terms)
        or _has(location, terms)
        or _has(head_rel_path, terms)
        or any(_has(rp, terms) for rp in related)
        or any(_has(mp.lower(), terms) for mp in linked_manifest_paths)
    ):
        return 3

    other_fields = (
        "domain",
        "era",
        "metrics",
        "what_it_did",
        "value_verdict",
        "status",
        "status_detail",
        "status_note",
        "resolved_by",
        "revision_note",
        "former_path",
        "superseded_by",
        "extracted_witnesses",
        "keywords",
        "failure_class",
        "rules_note",
    )
    if any(_has(str(item.get(f) or "").lower(), terms) for f in other_fields):
        return 4
    if any(_has(str(e).lower(), terms) for e in (item.get("evidence") or [])):
        return 4
    if any(_has(str(r).lower(), terms) for r in (item.get("rules") or [])):
        return 4
    raw_log = item.get("log")
    if isinstance(raw_log, list):
        for entry in raw_log:
            if not isinstance(entry, dict):
                continue
            for lf in ("note", "ref", "residual_defect", "kind", "commit"):
                if _has(str(entry.get(lf) or "").lower(), terms):
                    return 4
    return None


def _item_sort_key(
    item: dict[str, Any],
    rank: int,
    *,
    red_cards_mode: bool,
    original_index: int,
) -> tuple[int, int, int, str]:
    item_id = str(item.get("id") or "")
    kind = str(item.get("kind") or "")
    grade = str(item.get("grade") or "")
    if red_cards_mode:
        if item_id.startswith("DE-"):
            red_bucket = 0
        elif kind == "dead-end":
            red_bucket = 1
        else:
            red_bucket = 2
        return (rank, red_bucket, original_index, item_id)
    return (rank, _GRADE_RANK.get(grade, 9), original_index, item_id)


def _query_atlas_items(
    items: list[dict[str, Any]],
    manifest_entries: list[dict[str, Any]],
    *,
    query: str,
    grades: tuple[str, ...],
    domain: str,
    era: str,
    kind: str,
    actions: tuple[str, ...],
    lenses: tuple[str, ...],
    statuses: tuple[str, ...],
    red_cards: bool,
    numbered: bool,
    pieces_only: bool,
) -> list[dict[str, Any]]:
    terms = _expand_terms(query)
    domain_terms = _domain_terms(domain)
    era_lower = era.strip().lower()
    kind_lower = kind.strip().lower()
    grade_set = set(grades)
    action_set = set(actions)
    lens_set = set(lenses)
    status_set = set(statuses)

    scored: list[tuple[tuple[int, int, int, str], dict[str, Any]]] = []
    for idx, item in enumerate(items):
        item_id = str(item.get("id") or "")
        item_grade = str(item.get("grade") or "").upper()
        item_kind = str(item.get("kind") or "")
        item_domain = str(item.get("domain") or "")
        item_era = str(item.get("era") or "")
        item_action = str(item.get("action") or "").lower()
        item_lenses = [str(x).lower() for x in (item.get("lenses") or [])]
        history_path = str(item.get("history_path") or "")
        piece_domain = _piece_domain_from_path(history_path)

        if red_cards and not (item_kind == "dead-end" or item_grade == "D"):
            continue
        if numbered and not RED_CARD_ID_RE.fullmatch(item_id):
            continue
        if pieces_only and not history_path.startswith("history/pieces/"):
            continue
        if grade_set and item_grade not in grade_set:
            continue
        if domain_terms and not (
            _has(item_domain.lower(), domain_terms)
            or (piece_domain and _has(piece_domain, domain_terms))
        ):
            continue
        if era_lower and era_lower not in item_era.lower():
            continue
        if kind_lower and kind_lower not in item_kind.lower():
            continue
        if action_set and item_action not in action_set:
            continue
        if lens_set and not (lens_set & set(item_lenses)):
            continue
        if status_set and str(item.get("status") or "") not in status_set:
            continue

        linked_paths = (
            _index_manifest_for_item(history_path, manifest_entries)
            if (terms and history_path)
            else []
        )
        rank = _item_match_rank(item, terms, linked_paths)
        if rank is None:
            continue

        key = _item_sort_key(item, rank, red_cards_mode=red_cards, original_index=idx)
        scored.append((key, item))

    scored.sort(key=lambda pair: pair[0])
    return [item for _key, item in scored]


def _query_manifest_files(
    manifest_entries: list[dict[str, Any]],
    *,
    query: str,
    domain: str,
    has_atlas_only_filters: bool,
    include_empty_query: bool = False,
) -> list[dict[str, Any]]:
    terms = _expand_terms(query)
    domain_terms = _domain_terms(domain)
    if has_atlas_only_filters or (not terms and not include_empty_query):
        return []

    matches: list[dict[str, Any]] = []
    for entry in manifest_entries:
        path = str(entry.get("path") or "")
        source_path = str(entry.get("source_path") or "")
        entry_domain = str(entry.get("domain") or "")
        if domain_terms and not _has(entry_domain.lower(), domain_terms):
            continue
        if not terms or _has(path.lower(), terms) or _has(source_path.lower(), terms):
            matches.append(
                {
                    "path": path,
                    "domain": entry_domain,
                    "source_ref": str(entry.get("source_ref") or ""),
                    "source_path": source_path,
                    "size_bytes": int(entry.get("size_bytes") or 0),
                    "sanitized": bool(entry.get("sanitized", False)),
                }
            )
    return matches


def _query_exploration_files(
    inventory: dict[str, Any],
    *,
    query: str,
) -> list[str]:
    terms = _expand_terms(query)
    files = inventory.get("files") or []
    matches: list[str] = []
    for raw_path in files:
        p = str(raw_path)
        if not terms or _has(p.lower(), terms):
            matches.append(p)
    return matches


def _query_branch_files(
    branches_manifest: dict[str, Any],
    *,
    query: str,
) -> list[dict[str, Any]]:
    terms = _expand_terms(query)
    entries = branches_manifest.get("files") or []
    matches: list[dict[str, Any]] = []
    for raw in entries:
        if not isinstance(raw, dict):
            continue
        path = str(raw.get("path") or "")
        snap = str(raw.get("branch_snapshot") or "")
        src_path = str(raw.get("source_path") or "")
        src_ref = str(raw.get("source_ref") or "")
        src_commit = str(raw.get("source_commit") or "")
        blob = str(raw.get("orig_blob_sha") or "")
        haystacks = (snap, path, src_path, src_ref, src_commit, blob)
        if not terms or any(_has(h.lower(), terms) for h in haystacks):
            short_commit = src_commit[:10]
            matches.append(
                {
                    "path": path,
                    "branch_snapshot": snap,
                    "source_ref": src_ref,
                    "source_commit": src_commit,
                    "orig_blob_sha": blob,
                    "source_path": src_path,
                    "size_bytes": int(raw.get("size_bytes") or 0),
                    "sanitized": bool(raw.get("sanitized", False)),
                    "overlay_note": BRANCH_OVERLAY_NOTE,
                    "provenance_warning": BRANCH_PROVENANCE.get(short_commit, ""),
                }
            )
    return matches


def _branch_provenance_warnings(branch_files: list[dict[str, Any]]) -> dict[str, str]:
    warnings: dict[str, str] = {}
    for bf in branch_files:
        commit = str(bf.get("source_commit") or "")[:10]
        note = BRANCH_PROVENANCE.get(commit)
        if note:
            warnings[commit] = note
    return dict(sorted(warnings.items()))


def _salvage_match_rank(entry: dict[str, Any], terms: tuple[str, ...]) -> int | None:
    if not terms:
        return 0
    short_ref = str(entry.get("short_ref") or "").lower()
    ref_name = str(entry.get("ref") or "").lower()
    if short_ref in terms or ref_name in terms:
        return 0
    if _has(short_ref, terms) or _has(ref_name, terms):
        return 1
    if _has(str(entry.get("family") or "").lower(), terms):
        return 2
    if _has(str(entry.get("subject") or "").lower(), terms):
        return 3
    if _has(str(entry.get("object") or "").lower(), terms) or _has(
        str(entry.get("date") or "").lower(), terms
    ):
        return 4
    return None


def _query_salvage_refs(
    salvage_index: dict[str, Any],
    *,
    query: str,
    unique_only: bool,
) -> list[dict[str, Any]]:
    terms = _expand_terms(query)
    entries = salvage_index.get("refs") or []
    scored: list[tuple[tuple[int, int, str, str], dict[str, Any]]] = []
    for raw in entries:
        if not isinstance(raw, dict):
            continue
        reach = str(raw.get("reachability") or "")
        if unique_only and reach != "unique":
            continue
        rank = _salvage_match_rank(raw, terms)
        if rank is None:
            continue
        unique_bucket = 0 if reach == "unique" else 1
        dt = str(raw.get("date") or "")
        short_ref = str(raw.get("short_ref") or "")
        rev_date = "".join(chr(ord("0") + ord("9") - ord(c)) if "0" <= c <= "9" else c for c in dt)
        scored.append(((rank, unique_bucket, rev_date, short_ref), raw))
    scored.sort(key=lambda pair: pair[0])
    return [entry for _key, entry in scored]


def _extract_localized_text(val: Any) -> str:
    if isinstance(val, str):
        return val
    if isinstance(val, dict):
        parts = [str(v) for v in val.values() if isinstance(v, str) and v.strip()]
        return " ".join(parts)
    return ""


def _load_dynamics_entries(ref_spec: str = DYNAMICS_GIT_SPEC) -> list[dict[str, Any]]:
    """Read dynamics.json on demand via read-only `git show`; returns [] if ref is unavailable."""
    try:
        proc = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "-c", "core.fsmonitor=false", "show", ref_spec],
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError:
        return []
    if proc.returncode != 0 or not proc.stdout.strip():
        return []
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return []
    if not isinstance(parsed, list):
        return []
    return [entry for entry in parsed if isinstance(entry, dict)]


# --- Looking inside the files ---------------------------------------------------------------

_WORD_RE: re.Pattern[str] = re.compile(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[\u4e00-\u9fff]+")
_COMMON_WORDS: frozenset[str] = frozenset(
    "the and not nor are was were been being its this that these those there here what when where "
    "which who whom whose why how does did done can could may might must shall should will would "
    "then than such one ones each every any some all both either neither other others another same "
    "very too also just only ever still already you they she their them our your his her about into "
    "over under between among down out off again more most less least much many few has have having "
    "had get got make makes made let say says said for from with without within but".split()
)
_DECLARATION_RE: re.Pattern[str] = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec) +)*"
    r"(?:theorem|lemma|def|structure|inductive|abbrev) +([^\s:({\[]+)",
    re.MULTILINE,
)


TEXT_TERMS_USED: int = 40  # more did not find more in the cases tried


def _wants_text(query: str) -> bool:
    """A sentence or a statement, as opposed to one name or one short Chinese term."""
    return len(query.split()) >= 2 or len(re.findall(r"[\u4e00-\u9fff]", query)) >= 8


def _stem(word: str) -> str:
    if len(word) <= 5:
        return re.sub(r"(?<=[^siu])s$", "", word) if len(word) >= 4 else word
    if word in ("series", "species"):
        return word
    if word.endswith("ies"):
        stem = word[:-3] if len(word) >= 8 else word[:-3] + "y"
    elif word.endswith("ly") and len(word) >= 7:
        stem = word[:-2]
    elif word.endswith("y"):
        stem = word[:-1]
    else:
        stem = re.sub(r"(?:ing|ed|es|s)$", "", word)
    return stem if len(stem) >= 4 else word


def _text_terms(text: str) -> list[str]:
    """Word stems, names split at capitals and underscores, Chinese in overlapping pairs."""
    found: dict[str, None] = {}
    for word in _WORD_RE.findall(text):
        if word[0] >= "\u4e00":
            for start in range(max(1, len(word) - 1)):
                found[word[start : start + 2]] = None
            continue
        word = word.lower()
        if len(word) >= 3 and word not in _COMMON_WORDS:
            found[_stem(word)] = None
    return list(found)


def _read_archive(root: str, suffix: str) -> tuple[list[tuple[str, str]], int] | None:
    """Files under ``root`` in the archived tree, each content once, and how many drafts were left out.

    None when they cannot be read.
    """
    git = ["git", "-C", str(REPO_ROOT), "-c", "core.fsmonitor=false"]
    try:
        listing = subprocess.run(
            [*git, "ls-tree", "-r", "-z", "--full-tree", ARCHIVE_COMMIT, *([root] if root else [])],
            capture_output=True,
            check=False,
        )
        if listing.returncode != 0:
            return None
        blobs: dict[str, str] = {}
        drafts: set[str] = set()
        for row in listing.stdout.decode("utf-8").split("\0"):
            meta, _, path = row.partition("\t")
            if path.endswith(suffix):
                oid = meta.split()[2]
                if OLD_WORKING_COPIES_RE.search(path):
                    drafts.add(oid)
                else:
                    blobs.setdefault(oid, path)
        if not blobs:
            return None
        batch = subprocess.run(
            [*git, "cat-file", "--batch"],
            input="".join(f"{oid}\n" for oid in blobs).encode("ascii"),
            capture_output=True,
            check=False,
        )
    except OSError:
        return None
    raw, at, docs = batch.stdout, 0, []
    for path in blobs.values():
        end = raw.find(b"\n", at)
        header = raw[at:end].split()
        if end < 0 or len(header) != 3:
            return None
        size = int(header[2])
        docs.append((path, raw[end + 1 : end + 1 + size].decode("utf-8", "replace")))
        at = end + 1 + size + 1
    return docs, len(drafts - blobs.keys())


def _read_tree(root: str) -> list[tuple[str, str]]:
    return [
        (str(path.relative_to(REPO_ROOT)), path.read_text(encoding="utf-8", errors="replace"))
        for path in sorted((REPO_ROOT / root).rglob("*.lean"))
        if path.is_file()
    ]


def _rank_text(
    docs: list[tuple[str, str]], terms: list[str], count: int
) -> tuple[list[int], dict[str, Any]]:
    """Positions of the best files (Okapi BM25 on word stems) and the weight of each term."""
    bodies = [
        (" ".join(_WORD_RE.findall(path.rsplit("/", 1)[-1])) + " " + text).lower()
        for path, text in docs
    ]
    mean = max(1, sum(map(len, bodies)) // max(1, len(bodies)))
    scores: list[Any] = [0] * len(bodies)
    weights: dict[str, Any] = {}
    for term in terms:
        hits = [body.count(term) for body in bodies]
        having = sum(1 for n in hits if n)
        weights[term] = math.log(1 + (2 * (len(bodies) - having) + 1) / (2 * having + 1))
        for i, n in enumerate(hits):
            if n:
                damp = 6 * (1 + 3 * len(bodies[i]) / mean) / 20
                scores[i] += weights[term] * n / (n + damp)
    best = sorted((i for i, score in enumerate(scores) if score), key=lambda i: -scores[i])
    return best[:count], weights


def _nearest_declaration(text: str, weights: dict[str, Any]) -> tuple[int, str] | None:
    """Line and name of the declaration whose comment and statement share most with the query.

    None when the file declares nothing; line 0 when only the rest of the file shares words with it.
    """
    lines = text.lower().split("\n")
    code = _strip_lean_comments_preserve_lines(text)
    spans: list[tuple[int, int, str]] = []  # first line of its comment, own line, name
    previous = 0
    for match in _DECLARATION_RE.finditer(code):
        at = code.count("\n", 0, match.start(1))
        start = next((i for i in range(at, previous, -1) if lines[i].lstrip().startswith("/--")), at)
        spans.append((start, at, match.group(1).rstrip(".")))
        previous = at
    if not spans:
        return None
    best: tuple[Any, int, str] = (0, 0, "")
    for i, (start, at, name) in enumerate(spans):
        after = spans[i + 1][0] if i + 1 < len(spans) else len(lines)
        end = next(
            (n for n in range(at + 1, min(at + 8, after)) if lines[n].lstrip().startswith("/-")),
            max(at + 1, min(at + 8, after)),
        )
        block = "\n".join(lines[start:end])
        score = sum(weight for term, weight in weights.items() if term in block)
        if score > best[0]:
            best = (score, at + 1, name)
    return best[1], best[2]


def _search_text(query: str, count: int) -> dict[str, Any]:
    """Files nearest to ``query`` by words: present Lean, earlier Lean, earlier results in words."""
    every_term = _text_terms(query)
    terms = every_term[:TEXT_TERMS_USED]
    not_read: list[str] = [NEVER_READ]

    def tree(roots: tuple[str, ...]) -> list[tuple[str, str]]:
        docs: list[tuple[str, str]] = []
        for root in roots:
            found = _read_tree(root)
            docs += found
            if not found:
                not_read.append(root)
        return docs

    def archive(root: str, suffix: str, label: str) -> list[tuple[str, str]]:
        found = _read_archive(root, suffix)
        if found is None:
            not_read.append(f"{label} in the archive commit {ARCHIVE_COMMIT[:10]}")
            return []
        docs, drafts = found
        if drafts:
            not_read.append(f"{drafts} drafts and working copies in {ARCHIVE_COMMIT[:10]}")
        return docs

    def lean(docs: list[tuple[str, str]]) -> list[dict[str, Any]]:
        order, weights = _rank_text(docs, terms, 4 * count)
        rows: dict[tuple[str, str], dict[str, Any]] = {}
        for i in order:
            path, text = docs[i]
            nearest = _nearest_declaration(text, weights)
            # A file that only imports others proves nothing itself; versions of one file show once.
            if nearest is not None and len(rows) < count:
                row = {"path": path, "line": nearest[0], "declaration": nearest[1]}
                rows.setdefault((path.rsplit("/", 1)[-1], nearest[1]), row)
        return list(rows.values())

    present = tree(PRESENT_LEAN_ROOTS)
    earlier = {text: path for path, text in reversed(tree(EARLIER_LEAN_ROOTS))}
    for path, text in archive("", ".lean", "Lean files"):
        earlier.setdefault(text, f"{ARCHIVE_COMMIT[:10]}:{path}")
    records = archive(OLD_RECORDS_ROOT, ".json", "results in words")
    told: list[dict[str, Any]] = []
    for i in _rank_text(records, terms, count)[0]:
        path, text = records[i]
        try:
            title = _extract_localized_text(json.loads(text).get("title"))
        except (AttributeError, ValueError):
            title = ""
        told.append({"path": f"{ARCHIVE_COMMIT[:10]}:{path[: -len('.json')]}.md", "title": title})
    return {
        "words_used": terms,
        "words_in_query": len(every_term),
        "at_most": count,
        "files_read": {"present": len(present), "earlier": len(earlier), "earlier_in_words": len(records)},
        "not_read": not_read,
        "present": lean(present),
        "earlier": lean([(path, text) for text, path in earlier.items()]),
        "earlier_in_words": told,
    }


def _format_text_hits(found: dict[str, Any]) -> list[str]:
    lines = [
        "Inside the files, nearest by shared words. A hit may be unrelated, and finding nothing "
        "that fits does not show that a result is new."
    ]
    if not found["words_used"]:
        return [
            *lines,
            "  NOTHING WAS COMPARED: the query has no word to search for. Say it in English words.",
            "",
        ]
    used = len(found["words_used"])
    cut = f", the first {used} of {found['words_in_query']}" if used < found["words_in_query"] else ""
    lines.append(f"  Looked for{cut}: {' '.join(found['words_used'])}")
    for key, label in (
        ("present", "Present Lean"),
        ("earlier", "Earlier Lean (open a commit:path with `git show`)"),
        ("earlier_in_words", "Earlier results in words"),
    ):
        lines.append(f"  {label}, {found['files_read'][key]} files read, at most {found['at_most']} shown:")
        if not found["at_most"]:
            continue
        lines += [
            f"    - {row['title']}\n      {row['path']}"
            if key == "earlier_in_words"
            else f"    - {row['path']}  "
            + (f"line {row['line']}, {row['declaration']}" if row["line"] else "(not in any one declaration)")
            for row in found[key]
        ] or ["    (none of them shares a word with the query)"]
    lines += [f"  NOT READ: {source}." for source in found["not_read"]]
    if any("archive commit" in source for source in found["not_read"]):
        lines.append("  If this clone lacks that commit: git fetch origin tag archive/v1-final")
    return [*lines, ""]


def _project_dynamics_card(entry: dict[str, Any]) -> dict[str, Any]:
    decls = entry.get("declarations")
    return {
        "id": str(entry.get("id") or ""),
        "name": entry.get("name") if isinstance(entry.get("name"), (dict, str)) else {},
        "family": str(entry.get("family") or ""),
        "mechanism": entry.get("mechanism") if isinstance(entry.get("mechanism"), (dict, str)) else {},
        "declarations": [str(d) for d in decls] if isinstance(decls, list) else [],
        "base": entry.get("base"),
    }


def _dynamics_match_rank(entry: dict[str, Any], terms: tuple[str, ...]) -> int | None:
    if not terms:
        return 0
    entry_id = str(entry.get("id") or "").lower()
    family = str(entry.get("family") or "").lower()
    if entry_id in terms or family in terms:
        return 0
    name_text = _extract_localized_text(entry.get("name")).lower()
    if _has(entry_id, terms) or _has(name_text, terms):
        return 1
    decls = [str(d).lower() for d in (entry.get("declarations") or [])]
    if any(_has(d, terms) for d in decls):
        return 2
    mech_text = _extract_localized_text(entry.get("mechanism")).lower()
    base_text = str(entry.get("base") or "").lower()
    if _has(mech_text, terms) or _has(base_text, terms):
        return 3
    return None


def _query_dynamics_cards(
    entries: list[dict[str, Any]],
    *,
    query: str,
) -> list[dict[str, Any]]:
    terms = _expand_terms(query)
    scored: list[tuple[tuple[int, str, str], dict[str, Any]]] = []
    for entry in entries:
        rank = _dynamics_match_rank(entry, terms)
        if rank is None:
            continue
        card = _project_dynamics_card(entry)
        scored.append(((rank, card["family"], card["id"]), card))
    scored.sort(key=lambda pair: pair[0])
    return [card for _key, card in scored]


# ---------------------------------------------------------------------------
# Key registry (docs/KEYS.toml) and live backlinks
# ---------------------------------------------------------------------------


def _validate_key_registry(
    registry: Any,
    *,
    repo_root: Path = REPO_ROOT,
) -> list[tuple[dict[str, str], re.Pattern[str]]]:
    if not isinstance(registry, dict):
        raise ValueError("docs/KEYS.toml root must be a TOML table")
    entries = registry.get("keys")
    if not isinstance(entries, list) or len(entries) == 0:
        raise ValueError("docs/KEYS.toml must define a non-empty 'keys' list")

    root_resolved = repo_root.resolve()
    validated: list[tuple[dict[str, str], re.Pattern[str]]] = []
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            raise ValueError(f"docs/KEYS.toml keys[{idx}] must be a TOML table")
        for req in ("name", "pattern", "home"):
            val = entry.get(req)
            if not isinstance(val, str) or not val.strip():
                raise ValueError(
                    f"docs/KEYS.toml keys[{idx}] missing non-empty required field {req!r}"
                )
        name = entry["name"].strip()
        pattern = entry["pattern"].strip()
        home = entry["home"].strip()
        raw_note = entry.get("note", "")
        if not isinstance(raw_note, str):
            raise ValueError(f"docs/KEYS.toml keys[{idx}] ({name!r}) field 'note' must be a string")
        try:
            compiled = re.compile(pattern)
        except re.error as exc:
            raise ValueError(
                f"docs/KEYS.toml keys[{idx}] ({name!r}) has invalid regex {pattern!r}: {exc}"
            ) from exc
        home_path = (repo_root / home).resolve()
        try:
            home_path.relative_to(root_resolved)
        except ValueError as exc:
            raise ValueError(
                f"docs/KEYS.toml keys[{idx}] ({name!r}) home path escapes repo root: {home!r}"
            ) from exc
        if not home_path.exists():
            raise ValueError(
                f"docs/KEYS.toml keys[{idx}] ({name!r}) home path does not exist: {home!r}"
            )
        validated.append(
            (
                {
                    "name": name,
                    "pattern": pattern,
                    "home": home,
                    "note": raw_note.strip(),
                },
                compiled,
            )
        )
    return validated


def _load_key_registry() -> dict[str, Any]:
    if tomllib is None:
        raise RuntimeError("Python 3.11+ stdlib tomllib is required to read docs/KEYS.toml")
    if not KEYS_PATH.is_file():
        raise FileNotFoundError(f"Required key registry not found: {KEYS_PATH}")
    try:
        data = tomllib.loads(KEYS_PATH.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise ValueError(f"Malformed key registry {KEYS_PATH}: {exc}") from exc
    _validate_key_registry(data)
    return data


def _registry_candidates(key: str) -> list[str]:
    raw = key.strip()
    if not raw:
        return []
    candidates: list[str] = []
    seen: set[str] = set()

    def add(tok: str) -> None:
        if tok and tok not in seen:
            seen.add(tok)
            candidates.append(tok)

    add(raw)
    add(raw.upper())
    for alias in _expand_terms(raw):
        add(alias)
        add(alias.upper())
    no_hyphen = raw.replace("-", "")
    add(no_hyphen)
    add(no_hyphen.upper())
    return candidates


def _registry_match_details(
    key: str,
    registry: dict[str, Any],
    *,
    repo_root: Path = REPO_ROOT,
) -> tuple[list[dict[str, str]], str, bool]:
    validated = _validate_key_registry(registry, repo_root=repo_root)
    candidates = _registry_candidates(key)
    if not candidates:
        return [], key.strip(), False

    for cand in candidates:
        hits: list[dict[str, str]] = []
        for meta, compiled in validated:
            if compiled.fullmatch(cand) is not None:
                hits.append({"name": meta["name"], "home": meta["home"], "note": meta["note"]})
        if hits:
            return hits, cand, False

    for cand in candidates:
        hits = []
        for meta, _compiled in validated:
            if re.fullmatch(meta["pattern"], cand, re.IGNORECASE) is not None:
                hits.append({"name": meta["name"], "home": meta["home"], "note": meta["note"]})
        if hits:
            return hits, key.strip(), True

    return [], key.strip(), False


def _registry_matches(
    key: str,
    registry: dict[str, Any],
    *,
    repo_root: Path = REPO_ROOT,
) -> list[dict[str, str]]:
    hits, _canonical, _force_icase = _registry_match_details(key, registry, repo_root=repo_root)
    return hits


def _strip_lean_comments_preserve_lines(text: str) -> str:
    """Strip Lean line comments (`-- ...`) and nested block comments (`/- ... -/`), keeping line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                out.append(ch)
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        elif ch == '"':
            in_string = True
            out.append('"')
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


_LEAN_NS_RE: re.Pattern[str] = re.compile(r"^\s*namespace\s+([^\s]+)")
_LEAN_SEC_RE: re.Pattern[str] = re.compile(r"^\s*section(?:\s+([^\s]+))?\s*$")
_LEAN_END_RE: re.Pattern[str] = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")


def _pop_lean_scope(stack: list[tuple[str, list[str]]], end_name: str | None) -> None:
    if not stack:
        return
    if not end_name:
        stack.pop()
        return
    end_parts = [p for p in end_name.split(".") if p]
    if not end_parts:
        stack.pop()
        return
    for idx in range(len(stack) - 1, -1, -1):
        kind, parts = stack[idx]
        if kind == "sec" and parts == end_parts:
            del stack[idx:]
            return
        if kind == "ns":
            if parts == end_parts:
                del stack[idx:]
                return
            if len(parts) > len(end_parts) and parts[-len(end_parts) :] == end_parts:
                stack[idx] = ("ns", parts[: -len(end_parts)])
                del stack[idx + 1 :]
                return
    stack.pop()


def _harvest_dirs(patterns: list[str], key: str) -> list[str]:
    """Directories matching harvest globs whose own name equals `key` (paper slugs, packages)."""
    hits: list[str] = []
    for pat in patterns:
        for p in sorted(REPO_ROOT.glob(pat)):
            if p.is_dir() and p.name == key:
                hits.append(p.relative_to(REPO_ROOT).as_posix())
    return hits


def _lean_declarations(root_rel: str, key: str) -> list[dict[str, Any]]:
    root = REPO_ROOT / root_rel
    found: list[dict[str, Any]] = []
    if not root.is_dir():
        return found
    leaf = key.rsplit(".", 1)[-1]
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts or path.is_symlink():
            continue
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        if leaf not in text:
            continue
        stripped = _strip_lean_comments_preserve_lines(text)
        scope_stack: list[tuple[str, list[str]]] = []
        for lineno, line in enumerate(stripped.splitlines(), 1):
            m_ns = _LEAN_NS_RE.match(line)
            if m_ns:
                parts = [p for p in m_ns.group(1).split(".") if p]
                if parts:
                    scope_stack.append(("ns", parts))
                continue
            m_sec = _LEAN_SEC_RE.match(line)
            if m_sec:
                sec_name = m_sec.group(1)
                scope_stack.append(("sec", [sec_name] if sec_name else []))
                continue
            m_end = _LEAN_END_RE.match(line)
            if m_end:
                _pop_lean_scope(scope_stack, m_end.group(1))
                continue
            m = _LEAN_DECL_RE.match(line)
            if not m:
                continue
            name = m.group(2)
            ns_parts = [seg for kind, parts in scope_stack if kind == "ns" for seg in parts]
            ns_prefix = ".".join(ns_parts)
            if ns_prefix and not name.startswith(ns_prefix + "."):
                full_name = f"{ns_prefix}.{name}"
            else:
                full_name = name
            if (
                name == key
                or full_name == key
                or name.endswith("." + key)
                or full_name.endswith("." + key)
            ):
                found.append(
                    {
                        "path": path.relative_to(REPO_ROOT).as_posix(),
                        "line": lineno,
                        "kind": m.group(1),
                        "name": name,
                        "full_name": full_name,
                    }
                )
    return found


def _ref_category(rel: str) -> str:
    if rel.startswith("history/archaeology/ledgers/") or rel.endswith("dead_ends.json"):
        return "red-card"
    if rel.startswith("history/"):
        return "history"
    if rel.startswith("docs/question"):
        return "question"
    if rel.startswith("docs/"):
        return "docs"
    if rel.startswith("formal/"):
        return "formal"
    if rel.startswith("empirical/"):
        return "empirical"
    if rel.startswith(("wen/", "mirror/")):
        return "wen/mirror"
    return "root"


REF_CATEGORY_ORDER: tuple[str, ...] = (
    "question",
    "docs",
    "formal",
    "empirical",
    "wen/mirror",
    "root",
    "red-card",
    "history",
)


def _scan_literal_refs(
    key: str,
    *,
    scan_roots: tuple[str, ...],
    skip_dirs: frozenset[str],
    limit: int,
    force_ignore_case: bool = False,
) -> dict[str, dict[str, Any]]:
    """Literal whole-token scan; returns per-category file/line counts and first hits."""
    alias_terms = _expand_terms(key)
    ignore_case = force_ignore_case or len(alias_terms) > 1
    terms = alias_terms if len(alias_terms) > 1 else (key.strip(),)
    alt = "|".join(re.escape(t) for t in sorted(set(terms), key=len, reverse=True))
    pattern = re.compile(
        r"(?<![A-Za-z0-9_])(?:" + alt + r")(?![A-Za-z0-9_])",
        re.IGNORECASE if ignore_case else 0,
    )
    needles = [t.encode("utf-8").lower() if ignore_case else t.encode("utf-8") for t in terms]

    result: dict[str, dict[str, Any]] = {}

    def visit(path: Path) -> None:
        if path.name in _SCAN_SKIP_FILES or path.suffix not in _SCAN_SUFFIXES or path.is_symlink():
            return
        try:
            if path.stat().st_size > _SCAN_MAX_BYTES:
                return
            data = path.read_bytes()
        except OSError:
            return
        haystack = data.lower() if ignore_case else data
        if not any(n in haystack for n in needles):
            return
        text = data.decode("utf-8", errors="replace")
        rel = path.relative_to(REPO_ROOT).as_posix()
        if rel in _SCAN_SKIP_PATHS:
            return
        hit_lines: list[tuple[int, str]] = []
        for lineno, line in enumerate(text.splitlines(), 1):
            if pattern.search(line):
                hit_lines.append((lineno, line.strip()[:160]))
        if not hit_lines:
            return
        bucket = result.setdefault(
            _ref_category(rel), {"files": 0, "lines": 0, "hits": []}
        )
        bucket["files"] += 1
        bucket["lines"] += len(hit_lines)
        if len(bucket["hits"]) < limit:
            first_no, first_line = hit_lines[0]
            bucket["hits"].append(
                {"path": rel, "line": first_no, "text": first_line, "extra_lines": len(hit_lines) - 1}
            )

    for child in sorted(REPO_ROOT.iterdir()):
        if child.is_file() and child.suffix == ".md":
            visit(child)
    for root_name in scan_roots:
        root = REPO_ROOT / root_name
        if not root.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if d not in skip_dirs and not (Path(dirpath) / d).is_symlink()
            )
            for fn in sorted(filenames):
                visit(Path(dirpath) / fn)
    return result


def _build_refs_report(
    key: str,
    *,
    limit: int,
    atlas_items: list[dict[str, Any]],
) -> dict[str, Any]:
    registry = _load_key_registry()
    harvest = registry.get("harvest") if isinstance(registry.get("harvest"), dict) else {}
    scan_roots = tuple(str(x) for x in harvest.get("scan_roots") or _DEFAULT_SCAN_ROOTS)
    skip_dirs = frozenset(str(x) for x in harvest.get("skip_dirs") or _DEFAULT_SKIP_DIRS)
    lean_root = str(harvest.get("lean_root") or "formal/Dao/")
    slug_globs = [str(x) for x in (harvest.get("paper_slugs") or [])] + [
        str(x) for x in (harvest.get("piece_packages") or [])
    ]
    reg_hits, canonical_key, force_icase = _registry_match_details(key, registry)
    scan_key = canonical_key if reg_hits else key
    key_lowers = {key.strip().lower(), scan_key.strip().lower(), *_expand_terms(key)}
    cards = [
        {
            "id": str(it.get("id") or ""),
            "title": str(it.get("title") or ""),
            "status": str(it.get("status") or ""),
        }
        for it in atlas_items
        if str(it.get("id") or "").lower() in key_lowers
    ]
    return {
        "key": key,
        "canonical_key": scan_key,
        "registry": reg_hits,
        "atlas_cards": cards,
        "lean_declarations": _lean_declarations(lean_root, scan_key),
        "harvested_dirs": _harvest_dirs(slug_globs, scan_key),
        "backlinks": _scan_literal_refs(
            scan_key,
            scan_roots=scan_roots,
            skip_dirs=skip_dirs,
            limit=limit,
            force_ignore_case=force_icase,
        ),
    }


def _format_refs_report(report: dict[str, Any], atlas_meta: dict[str, Any], limit: int) -> str:
    lines: list[str] = [_format_atlas_header(atlas_meta), f"Backlinks for key {report['key']!r} (derived live; no hand-written graph)"]
    for reg in report["registry"]:
        lines.append(f"Key namespace: {reg['name']} -> home {reg['home']}  ({reg['note']})")
    for card in report["atlas_cards"]:
        status = f" [{card['status'].upper()}]" if card["status"] else ""
        lines.append(f"Atlas card: {card['id']}{status} {card['title']}")
    for d in report["harvested_dirs"]:
        lines.append(f"Harvested directory: {d}")
    decls = report["lean_declarations"]
    if decls:
        lines.append(f"Lean declarations in formal/Dao: {len(decls)}")
        for d in decls[:limit]:
            lines.append(f"  {d['path']}:{d['line']}  {d['kind']} {d['name']}")
    total_files = 0
    backlinks = report["backlinks"]
    for cat in REF_CATEGORY_ORDER:
        bucket = backlinks.get(cat)
        if not bucket:
            continue
        total_files += bucket["files"]
        tag = "history" if cat in ("history", "red-card") else "live"
        lines.append(f"[{cat}|{tag}] {bucket['files']} files, {bucket['lines']} lines (showing {len(bucket['hits'])}, limit {limit})")
        for hit in bucket["hits"]:
            more = f" (+{hit['extra_lines']} more)" if hit["extra_lines"] else ""
            lines.append(f"  {hit['path']}:{hit['line']}: {hit['text']}{more}")
    if not (report["registry"] or report["atlas_cards"] or report["harvested_dirs"] or decls or total_files):
        lines.append(
            "No references found (whole-token literal scan of docs, formal, empirical, wen, mirror, "
            "history and root *.md; bodies under history/ included)."
        )
    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Output
# ---------------------------------------------------------------------------


def _format_atlas_header(meta: dict[str, Any]) -> str:
    refreshed = str(meta.get("status_as_of") or "")
    tail = f" · red-card status refreshed @ {refreshed}" if refreshed else ""
    return (
        f"History atlas · snapshot_commit {meta.get('snapshot_commit') or 'unknown'}"
        f" · generated {meta.get('generated_at') or 'unknown'}{tail}"
        f" · {meta.get('total_items', 0)} cards"
    )


def _status_line(item: dict[str, Any]) -> str:
    status = str(item.get("status") or "")
    if not status:
        return ""
    by = str(item.get("resolved_by") or "")
    detail = str(item.get("status_detail") or "")
    if status == "resolved":
        return f"[RESOLVED by {by}]" if by else "[RESOLVED]"
    if status == "narrowed":
        return f"[NARROWED: {detail}] (by {by})" if by else f"[NARROWED: {detail}]"
    return f"[{status.upper()}]"


def _strip_revision_prefix(note: str) -> str:
    prefix = "Revision note:"
    return note[len(prefix) :].strip() if note.startswith(prefix) else note.strip()


def _branch_snapshot_summary(branch_files: list[dict[str, Any]]) -> list[str]:
    order: list[str] = []
    stats: dict[str, dict[str, Any]] = {}
    for bf in branch_files:
        snap = str(bf.get("branch_snapshot") or "")
        if snap not in stats:
            stats[snap] = {"files": 0, "commits": set()}
            order.append(snap)
        stats[snap]["files"] += 1
        if bf.get("source_commit"):
            stats[snap]["commits"].add(str(bf["source_commit"])[:10])
    lines: list[str] = []
    for snap in order:
        commits = ", ".join(sorted(stats[snap]["commits"])) or "-"
        lines.append(f"  Snapshot {snap}: {stats[snap]['files']} matched files from source commit(s) {commits}")
        for commit in sorted(stats[snap]["commits"]):
            note = BRANCH_PROVENANCE.get(commit)
            if note:
                lines.append(f"    Provenance {commit}: {note}")
    return lines


def _format_human_output(
    *,
    atlas_meta: dict[str, Any],
    query: str,
    filters: dict[str, Any],
    limit: int,
    atlas_total: int,
    atlas_items: list[dict[str, Any]],
    piece_total: int,
    piece_files: list[dict[str, Any]],
    include_explorations: bool,
    exploration_total: int,
    exploration_files: list[str],
    include_branches: bool,
    branch_total: int,
    branch_files: list[dict[str, Any]],
    branch_all_matches: list[dict[str, Any]],
    include_salvage: bool,
    salvage_total: int,
    salvage_refs: list[dict[str, Any]],
    include_dynamics: bool,
    dynamics_total: int,
    dynamics_cards: list[dict[str, Any]],
    other_views: dict[str, int],
    key_hits: list[dict[str, str]],
    text_hits: dict[str, Any] | None,
    can_look_inside: bool,
) -> str:
    lines: list[str] = [_format_atlas_header(atlas_meta)]
    active_parts: list[str] = []
    if query:
        active_parts.append(f"query={query!r}")
    for key, val in filters.items():
        if val:
            active_parts.append(f"{key}={val}")
    scope_desc = ", ".join(active_parts) if active_parts else "all items"

    for kh in key_hits:
        lines.append(f"Key namespace: {kh['name']} -> home {kh['home']}  ({kh['note']})")
    lines.append(
        f"Atlas matches: {atlas_total} (showing {len(atlas_items)}, limit {limit}) [{scope_desc}]"
    )

    if atlas_items:
        lines.append("")
        for item in atlas_items:
            item_id = str(item.get("id") or "")
            grade = str(item.get("grade") or "-")
            action = str(item.get("action") or "-")
            era = str(item.get("era") or "-")
            domain = str(item.get("domain") or "-")
            title = str(item.get("title") or "")
            lines.append(f"[{item_id} | {grade} | {action} | {era} | {domain}] {title}")

            status_text = _status_line(item)
            if status_text:
                lines.append(f"  Status:      {status_text}")
                as_of = str(item.get("status_as_of") or "")
                note = str(item.get("status_note") or "")
                if note:
                    suffix = f" (as of {as_of})" if as_of else ""
                    lines.append(f"  Status note: {note}{suffix}")

            fclass = str(item.get("failure_class") or "")
            item_rules = item.get("rules") or []
            if fclass or item_rules:
                meta_parts: list[str] = []
                if fclass:
                    meta_parts.append(f"class={fclass}")
                if item_rules:
                    meta_parts.append(f"rules={', '.join(str(r) for r in item_rules)}")
                lines.append(f"  Governance:  {' · '.join(meta_parts)}")
            item_log = item.get("log") or []
            if isinstance(item_log, list) and item_log:
                dict_entries = [e for e in item_log if isinstance(e, dict)]
                latest_corr = next(
                    (e for e in reversed(dict_entries) if e.get("kind") == "correction"), None
                )
                latest_ce = next(
                    (e for e in reversed(dict_entries) if e.get("kind") == "counterevidence"), None
                )
                latest_any = dict_entries[-1] if dict_entries else None
                shown_entries: list[tuple[str, dict[str, Any]]] = []
                if latest_corr is not None:
                    shown_entries.append(("Correction:", latest_corr))
                if latest_ce is not None:
                    shown_entries.append(("Counterev.:", latest_ce))
                if latest_any is not None and latest_any is not latest_corr and latest_any is not latest_ce:
                    shown_entries.append(("Latest log:", latest_any))
                for label, entry in shown_entries:
                    l_date = str(entry.get("date") or "")
                    l_kind = str(entry.get("kind") or "")
                    l_commit = str(entry.get("commit") or "")
                    l_note = str(entry.get("note") or "")
                    if label == "Latest log:" and len(l_note) > 220:
                        l_note = l_note[:217] + "..."
                    lines.append(
                        f"  {label:<12} [{l_date} {l_kind} @ {l_commit}] {l_note}"
                    )
                lines.append(f"  Log entries: {len(dict_entries)}")

            history_path = str(item.get("history_path") or "")
            if history_path.startswith("history/pieces/"):
                lines.append(f"  Local piece: {history_path}")
            for rp in item.get("related_paths") or []:
                lines.append(f"  Also at:     {rp}")

            head_rel_path = str(item.get("head_rel_path") or "")
            if head_rel_path and head_rel_path != history_path:
                label = "Frozen path:" if head_rel_path.startswith("history/explorations/") else "Live path:  "
                lines.append(f"  {label} {head_rel_path}")

            location = str(item.get("location") or "")
            git_cmd = str(item.get("git_command") or "")
            if location:
                lines.append(f"  Archive ref: {location}")
            elif git_cmd:
                lines.append(f"  Archive ref: {git_cmd}")
            revision_note = str(item.get("revision_note") or "")
            if revision_note:
                lines.append(f"  Revision note: {_strip_revision_prefix(revision_note)}")

            item_lenses = item.get("lenses") or []
            if item_lenses:
                lines.append(f"  Lenses:      {', '.join(str(x) for x in item_lenses)}")

            metrics = str(item.get("metrics") or "")
            if metrics:
                lines.append(f"  Metrics:     {metrics}")

            summary = str(item.get("what_it_did") or "")
            if summary:
                lines.append(f"  Summary:     {summary}")

            verdict = str(item.get("value_verdict") or "")
            if verdict:
                has_corr_or_ce = isinstance(item_log, list) and any(
                    isinstance(e, dict) and e.get("kind") in ("correction", "counterevidence")
                    for e in item_log
                )
                vlabel = "Original verdict (historical):" if has_corr_or_ce else "Verdict / Bounds:"
                lines.append(f"  {vlabel} {verdict}")
            lines.append("")

    if piece_total > 0:
        lines.append(
            f"Unpacked piece files (MANIFEST.json): {piece_total} matched (showing {len(piece_files)}, limit {limit})"
        )
        for pf in piece_files:
            lines.append(f"  - {pf['path']}  [{pf['domain']}]  <- {pf['source_ref']}")
        lines.append("")

    if include_explorations:
        lines.append(
            f"Frozen exploration files (INVENTORY.json): {exploration_total} matched (showing {len(exploration_files)}, limit {limit})"
        )
        for ep in exploration_files:
            lines.append(f"  - {ep}")
        lines.append("")

    if include_branches:
        lines.append(
            f"Branch snapshot files (history/branches/MANIFEST.json): {branch_total} matched (showing {len(branch_files)}, limit {limit}); {BRANCH_OVERLAY_NOTE}"
        )
        lines.extend(_branch_snapshot_summary(branch_all_matches))
        for bf in branch_files:
            lines.append(f"  - {bf['path']}  [{bf['branch_snapshot']} @ {str(bf['source_commit'])[:10]}]")
        lines.append("")

    if include_salvage:
        lines.append(
            f"Salvage refs (SALVAGE-INDEX.json): {salvage_total} matched (showing {len(salvage_refs)}, limit {limit})"
        )
        for sr in salvage_refs:
            sref = str(sr.get("short_ref") or "")
            stype = str(sr.get("type") or "")
            sreach = str(sr.get("reachability") or "")
            sdate = str(sr.get("date") or "-")
            ssubj = str(sr.get("subject") or "")
            scmd = str(sr.get("inspect_cmd") or "")
            lines.append(f"  [{sref} | {stype} | {sreach} | {sdate}] {ssubj}")
            if scmd:
                lines.append(f"    Inspect: {scmd}")
        lines.append("")

    if include_dynamics:
        lines.append(
            f"Dynamics atlas ({DYNAMICS_GIT_SPEC}): {dynamics_total} matched (showing {len(dynamics_cards)}, limit {limit})"
        )
        for dc in dynamics_cards:
            did = str(dc.get("id") or "")
            dfam = str(dc.get("family") or "-")
            dbase = str(dc.get("base") or "-")
            dname = _extract_localized_text(dc.get("name"))
            dmech = _extract_localized_text(dc.get("mechanism"))
            decls = [str(d) for d in (dc.get("declarations") or [])]
            lines.append(f"  [{did} | Family {dfam} | base={dbase}] {dname}")
            if dmech:
                lines.append(f"    Mechanism:    {dmech}")
            if decls:
                shown_decls = ", ".join(decls[:6])
                extra_decls = f" (+{len(decls) - 6} more)" if len(decls) > 6 else ""
                lines.append(f"    Declarations: {shown_decls}{extra_decls}")
        lines.append("")

    if other_views:
        parts = ", ".join(f"{flag} ({count})" for flag, count in other_views.items())
        lines.append(
            f"Other views with matches: {parts} — rerun with --all or rg --no-ignore -F {shlex.quote(query)} history/"
        )

    no_hits = (
        atlas_total == 0
        and piece_total == 0
        and (not include_explorations or exploration_total == 0)
        and (not include_branches or branch_total == 0)
        and (not include_salvage or salvage_total == 0)
        and (not include_dynamics or dynamics_total == 0)
        and not other_views
    )
    if text_hits is not None:
        lines += _format_text_hits(text_hits)
    else:
        if no_hits:
            lines.append("No matches found.")
        if query and not can_look_inside and _wants_text(query):
            lines.append("The files were not looked into, because of the filter. Drop it to look inside.")
        elif query and no_hits:
            lines.append(
                "One word is looked for in names and cards only. To look inside the files, add --text"
                + ("" if can_look_inside else " and drop the filter")
                + f", or: rg --no-ignore -F {shlex.quote(query)} history/"
            )

    return "\n".join(lines).rstrip() + "\n"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="history/query.py",
        description=(
            "Fast, zero-dependency read-only query CLI over five history views: atlas, pieces, "
            "branches, explorations and salvage refs, plus derived backlinks (--refs)."
        ),
    )
    parser.add_argument(
        "query",
        nargs="?",
        default="",
        help=(
            "Optional case-insensitive substring (bilingual aliases such as 大同 <-> datong apply) "
            "matched against atlas card fields, unpacked piece paths, and, with --all or the "
            "per-view flags, branch/exploration/salvage indexes. Two or more words, such as a "
            "statement, are also looked for inside the present and earlier Lean files. Put -- before "
            "a query that starts with a dash."
        ),
    )
    parser.add_argument(
        "--text",
        action="store_true",
        help="Look inside the files for a single word too (default for two or more words). At most 10 a list.",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        dest="search_all",
        help="Search atlas + pieces + branches + explorations + salvage in one shot.",
    )
    parser.add_argument(
        "--refs",
        "--backlinks",
        dest="refs_key",
        metavar="KEY",
        default="",
        help=(
            "Derive live and history backlinks for a stable key (L1, DE-06, EX9, a Lean declaration "
            "such as splitPassesBad, a paper slug) from docs/KEYS.toml, formal/Dao declarations and "
            "a literal scan of docs, formal, empirical, wen, mirror and history."
        ),
    )
    parser.add_argument(
        "--grade",
        action="append",
        help="Filter by grade (A, B, C, D); supports comma-separated or repeated flags (e.g. --grade A,B).",
    )
    parser.add_argument(
        "--domain",
        default="",
        help=(
            "Case-insensitive domain filter; atlas and pieces labels are unified "
            "(physics-quantum = physics-and-quantum, learning-ml = learning-and-ml, "
            "biology-ecology = life-and-ecology, foundation = foundations-and-logic, "
            "language-wen = language-and-codes, cognition-affect = cognition-and-aesthetics, "
            "alignment = alignment-and-governance)."
        ),
    )
    parser.add_argument(
        "--era",
        default="",
        help="Case-insensitive substring filter on era (e.g. E4, E6, cutover, astra-era).",
    )
    parser.add_argument(
        "--kind",
        default="",
        help="Case-insensitive substring filter on kind (e.g. paper, lean-pkg, experiment, dead-end).",
    )
    parser.add_argument(
        "--action",
        action="append",
        help="Filter by action (keep, harvest, archive_ref, freeze_retire); comma-separated or repeated.",
    )
    parser.add_argument(
        "--lens",
        action="append",
        help="Filter by historical lens (truth, farthest, connection, wisdom, dynamics); comma-separated or repeated.",
    )
    parser.add_argument(
        "--status",
        action="append",
        help="Filter by red-card/verdict status (standing, narrowed, resolved); comma-separated or repeated.",
    )
    parser.add_argument(
        "--red-cards",
        action="store_true",
        help="Shortcut for red-card dead ends and grade-D retractions (kind == 'dead-end' or grade == 'D').",
    )
    parser.add_argument(
        "--numbered",
        action="store_true",
        help="With --red-cards, keep only the numbered DE-01..DE-N registry (default lists every grade-D entry).",
    )
    parser.add_argument(
        "--pieces",
        action="store_true",
        help="Only include atlas items that have a local unpacked history_path under history/pieces/.",
    )
    parser.add_argument(
        "--include-explorations",
        action="store_true",
        help=(
            "Also search frozen exploration paths in history/explorations/INVENTORY.json "
            "(atlas filters such as --grade/--domain/--era/--kind/--action/--lens apply to atlas/pieces only)."
        ),
    )
    parser.add_argument(
        "--branches",
        action="store_true",
        help=(
            "Also search unpacked branch-overlay files in history/branches/MANIFEST.json "
            "(branch_snapshot, path, source_path, source_ref, source_commit and orig_blob_sha)."
        ),
    )
    parser.add_argument(
        "--salvage",
        action="store_true",
        help="Also search refs/salvage/* metadata in history/SALVAGE-INDEX.json (short_ref, family, subject, object, date).",
    )
    parser.add_argument(
        "--unique-only",
        action="store_true",
        help="With --salvage/--all, restrict salvage results to unique refs (not reachable from main or archive/v1-final).",
    )
    parser.add_argument(
        "--dynamics",
        action="store_true",
        help="Also query archive/v1-final dynamics.json card fields (id, name, family, mechanism, declarations, base) on demand via read-only git show.",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=20,
        help="Maximum items/paths displayed per section (default: 20).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="as_json",
        help="Emit structured JSON output for scripts and agents.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.limit < 0:
        parser.error("--limit must be a non-negative integer")
    if args.unique_only and not (args.salvage or args.search_all):
        parser.error("--unique-only requires --salvage or --all")
    if args.numbered and not args.red_cards:
        parser.error("--numbered requires --red-cards")

    try:
        grades = _parse_multi_choice(
            args.grade, allowed=VALID_GRADES, flag_name="--grade", uppercase=True
        )
        actions = _parse_multi_choice(
            args.action, allowed=VALID_ACTIONS, flag_name="--action", uppercase=False
        )
        lenses = _parse_multi_choice(
            args.lens, allowed=VALID_LENSES, flag_name="--lens", uppercase=False
        )
        statuses = _parse_multi_choice(
            args.status, allowed=VALID_STATUSES, flag_name="--status", uppercase=False
        )
    except ValueError as exc:
        parser.error(str(exc))

    include_explorations = bool(args.include_explorations or args.search_all)
    include_branches = bool(args.branches or args.search_all)
    include_salvage = bool(args.salvage or args.search_all)
    include_dynamics = bool(args.dynamics)

    try:
        atlas = _load_json(ATLAS_PATH)
        manifest = _load_json(MANIFEST_PATH)
    except (FileNotFoundError, OSError, ValueError) as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2

    atlas_items_all = list(atlas.get("items") or [])
    manifest_entries = list(manifest.get("files") or [])
    atlas_meta: dict[str, Any] = {
        "snapshot_commit": str(atlas.get("snapshot_commit") or ""),
        "generated_at": str(atlas.get("generated_at") or ""),
        "status_as_of": str(atlas.get("status_as_of") or ""),
        "total_items": len(atlas_items_all),
    }
    limit = int(args.limit)

    if args.refs_key.strip():
        try:
            report = _build_refs_report(args.refs_key.strip(), limit=limit, atlas_items=atlas_items_all)
        except (FileNotFoundError, OSError, RuntimeError, ValueError) as exc:
            sys.stderr.write(f"error: {exc}\n")
            return 2
        if args.as_json:
            payload_refs = {"atlas": atlas_meta, **report}
            sys.stdout.write(json.dumps(payload_refs, ensure_ascii=False, indent=2) + "\n")
        else:
            sys.stdout.write(_format_refs_report(report, atlas_meta, limit))
        return 0

    has_atlas_only_filters = bool(
        grades
        or args.era.strip()
        or args.kind.strip()
        or actions
        or lenses
        or statuses
        or args.red_cards
    )
    query_terms = _expand_terms(args.query)
    want_hint = bool(query_terms) and not has_atlas_only_filters and not args.pieces
    can_look_inside = want_hint and not args.domain.strip()
    want_text = can_look_inside and (args.text or _wants_text(args.query))
    if args.text and not want_text:
        parser.error("--text needs a query, and does not combine with card filters")

    try:
        inventory = (
            _load_json(INVENTORY_PATH) if (include_explorations or want_hint) else {}
        )
        branches_manifest = (
            _load_json(BRANCHES_MANIFEST_PATH) if (include_branches or want_hint) else {}
        )
        salvage_index = (
            _load_json(SALVAGE_INDEX_PATH) if (include_salvage or want_hint) else {}
        )
    except (FileNotFoundError, OSError, ValueError) as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2

    matched_items = _query_atlas_items(
        atlas_items_all,
        manifest_entries,
        query=args.query,
        grades=grades,
        domain=args.domain,
        era=args.era,
        kind=args.kind,
        actions=actions,
        lenses=lenses,
        statuses=statuses,
        red_cards=bool(args.red_cards),
        numbered=bool(args.numbered),
        pieces_only=bool(args.pieces),
    )
    matched_pieces = _query_manifest_files(
        manifest_entries,
        query=args.query,
        domain=args.domain,
        has_atlas_only_filters=has_atlas_only_filters,
        include_empty_query=bool(args.search_all or args.domain.strip()),
    )

    matched_explorations = (
        _query_exploration_files(inventory, query=args.query) if inventory else []
    )
    matched_branches = (
        _query_branch_files(branches_manifest, query=args.query) if branches_manifest else []
    )
    matched_salvage = (
        _query_salvage_refs(salvage_index, query=args.query, unique_only=bool(args.unique_only))
        if salvage_index
        else []
    )
    dynamics_entries = _load_dynamics_entries() if include_dynamics else []
    matched_dynamics = (
        _query_dynamics_cards(dynamics_entries, query=args.query)
        if include_dynamics
        else []
    )

    text_hits = _search_text(args.query, min(limit, 10)) if want_text else None

    other_views: dict[str, int] = {}
    if want_hint:
        if not include_branches and matched_branches:
            other_views["--branches"] = len(matched_branches)
        if not include_explorations and matched_explorations:
            other_views["--include-explorations"] = len(matched_explorations)
        if not include_salvage and matched_salvage:
            other_views["--salvage"] = len(matched_salvage)
    if not include_explorations:
        matched_explorations = []
    if not include_branches:
        matched_branches = []
    if not include_salvage:
        matched_salvage = []

    shown_items = matched_items[:limit]
    shown_pieces = matched_pieces[:limit]
    shown_explorations = matched_explorations[:limit]
    shown_branches = matched_branches[:limit]
    shown_salvage = matched_salvage[:limit]
    shown_dynamics = matched_dynamics[:limit]

    filters_summary: dict[str, Any] = {
        "grade": list(grades),
        "domain": args.domain.strip(),
        "era": args.era.strip(),
        "kind": args.kind.strip(),
        "action": list(actions),
        "lens": list(lenses),
        "status": list(statuses),
        "red_cards": bool(args.red_cards),
        "numbered": bool(args.numbered),
        "pieces": bool(args.pieces),
        "all": bool(args.search_all),
        "include_explorations": include_explorations,
        "branches": include_branches,
        "salvage": include_salvage,
        "unique_only": bool(args.unique_only),
        "dynamics": include_dynamics,
    }

    if args.as_json:
        payload: dict[str, Any] = {
            "atlas": atlas_meta,
            "query": args.query,
            "filters": filters_summary,
            "limit": limit,
            "atlas_total_matched": len(matched_items),
            "atlas_returned": len(shown_items),
            "items": shown_items,
            "piece_files_total_matched": len(matched_pieces),
            "piece_files_returned": len(shown_pieces),
            "piece_files": shown_pieces,
            "exploration_files_total_matched": len(matched_explorations),
            "exploration_files_returned": len(shown_explorations),
            "exploration_files": shown_explorations,
            "branch_files_total_matched": len(matched_branches),
            "branch_files_returned": len(shown_branches),
            "branch_overlay_note": BRANCH_OVERLAY_NOTE if include_branches else "",
            "branch_provenance_warnings": (
                _branch_provenance_warnings(matched_branches) if include_branches else {}
            ),
            "branch_files": shown_branches,
            "salvage_total_matched": len(matched_salvage),
            "salvage_returned": len(shown_salvage),
            "salvage_refs": shown_salvage,
            "dynamics_total_matched": len(matched_dynamics),
            "dynamics_returned": len(shown_dynamics),
            "dynamics_cards": shown_dynamics,
            "other_views_with_matches": other_views,
            "text_hits": text_hits,
        }
        sys.stdout.write(json.dumps(payload, ensure_ascii=False, indent=2) + "\n")
        return 0

    try:
        registry = _load_key_registry()
        key_hits = _registry_matches(args.query.strip(), registry) if args.query.strip() else []
    except (FileNotFoundError, OSError, RuntimeError, ValueError) as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2

    output = _format_human_output(
        atlas_meta=atlas_meta,
        query=args.query,
        filters=filters_summary,
        limit=limit,
        atlas_total=len(matched_items),
        atlas_items=shown_items,
        piece_total=len(matched_pieces),
        piece_files=shown_pieces,
        include_explorations=include_explorations,
        exploration_total=len(matched_explorations),
        exploration_files=shown_explorations,
        include_branches=include_branches,
        branch_total=len(matched_branches),
        branch_files=shown_branches,
        branch_all_matches=matched_branches,
        include_salvage=include_salvage,
        salvage_total=len(matched_salvage),
        salvage_refs=shown_salvage,
        include_dynamics=include_dynamics,
        dynamics_total=len(matched_dynamics),
        dynamics_cards=shown_dynamics,
        other_views=other_views,
        key_hits=key_hits,
        text_hits=text_hits,
        can_look_inside=can_look_inside,
    )
    sys.stdout.write(output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
