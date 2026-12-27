#!/usr/bin/env python3
"""Build, validate, merge, and render the Seeing the Way Historical & Archaeological Atlas.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements, zero Python floating-point literals, zero external deps).

Usage:
    python3 -B -O history/archaeology/build_atlas.py
    python3 -B -O history/archaeology/build_atlas.py --check-only
    python3 -B -O history/archaeology/build_atlas.py --strict
    python3 -B -O history/archaeology/build_atlas.py --self-test
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

SCHEMA_VERSION: str = "1.0"

ERAS: tuple[str, ...] = (
    "pre-repo",
    "E1",
    "E2",
    "E3",
    "E4",
    "E5",
    "E6",
    "cutover",
    "post-v1-early",
    "astra-era",
    "post-cutover",
)
ERA_SET: frozenset[str] = frozenset(ERAS)

DOMAINS: tuple[str, ...] = (
    "alignment",
    "foundation",
    "formal-core",
    "learning-ml",
    "physics-quantum",
    "physics-spacetime",
    "biology-ecology",
    "cognition-affect",
    "language-wen",
    "mirror-runtime",
    "methodology",
    "meta-process",
)
DOMAIN_SET: frozenset[str] = frozenset(DOMAINS)

KINDS: tuple[str, ...] = (
    "paper",
    "lean-pkg",
    "lean-module",
    "shadow-dir",
    "experiment",
    "subsystem",
    "salvage",
    "dead-end",
)
KIND_SET: frozenset[str] = frozenset(KINDS)

GRADES: tuple[str, ...] = ("A", "B", "C", "D")
GRADE_SET: frozenset[str] = frozenset(GRADES)

ACTIONS: tuple[str, ...] = ("keep", "harvest", "archive_ref", "freeze_retire")
ACTION_SET: frozenset[str] = frozenset(ACTIONS)

LENSES: tuple[str, ...] = ("truth", "farthest", "connection", "wisdom", "dynamics")
LENS_SET: frozenset[str] = frozenset(LENSES)

LOCATION_BUCKETS: tuple[str, ...] = (
    "HEAD",
    "archive/v1-final",
    "refs/salvage",
    "branch",
    "other",
)

ASSET_SOURCES: tuple[tuple[str, str], ...] = (
    ("papers", "papers.json"),
    ("lean_pre_v1", "lean_pre_v1.json"),
    ("lean_post_v1", "lean_post_v1.json"),
    ("experiments", "experiments.json"),
    ("subsystems", "subsystems.json"),
    ("dead_ends", "dead_ends.json"),
    ("lean_retired", "lean_retired.json"),
)

# Optional per-card freshness fields (red-card / historical verdict status overlay).
STATUSES: tuple[str, ...] = ("standing", "narrowed", "resolved")
STATUS_SET: frozenset[str] = frozenset(STATUSES)
ARCHETYPES: tuple[str, ...] = (
    "baked_in_premises_and_vacuity",
    "toy_model_and_meta_guojiajia_loops",
    "synthetic_overiteration_and_metric_drift",
    "real_world_empirical_defeats",
    "engineering_hollowness_and_packaging_inflation",
    "cutover_and_governance_pathologies",
)
ARCHETYPE_SET: frozenset[str] = frozenset(ARCHETYPES)
RED_CARD_ID_RE: re.Pattern[str] = re.compile(r"^DE-(?:0[1-9]|[1-9]\d+)$", re.ASCII)
RULE_ID_RE: re.Pattern[str] = re.compile(r"^RL-(?:0[1-9]|[1-9]\d+)$", re.ASCII)
COMMIT_HEX_RE: re.Pattern[str] = re.compile(r"^[0-9a-f]{10,40}$", re.ASCII)
FAILURE_CLASS_RE: re.Pattern[str] = re.compile(r"^[ABC](?:\+[ABC])*$")
LOG_KINDS: tuple[str, ...] = ("fold", "correction", "counterevidence", "status")
LOG_KIND_SET: frozenset[str] = frozenset(LOG_KINDS)
OPTIONAL_STRING_ITEM_FIELDS: tuple[str, ...] = (
    "resolved_by",
    "status_detail",
    "status_note",
    "status_as_of",
    "rules_note",
    "archetype",
    "evidence_commit",
)

REQUIRED_ITEM_FIELDS: tuple[str, ...] = (
    "id",
    "title",
    "era",
    "date",
    "domain",
    "kind",
    "grade",
    "action",
    "location",
    "metrics",
    "what_it_did",
    "value_verdict",
    "lenses",
    "evidence",
)

NONEMPTY_STRING_ITEM_FIELDS: tuple[str, ...] = (
    "id",
    "title",
    "date",
    "location",
    "metrics",
    "what_it_did",
    "value_verdict",
)

REQUIRED_EPOCH_FIELDS: tuple[str, ...] = (
    "id",
    "code",
    "title",
    "date_range",
    "commits_fp",
    "commits_all",
    "dominant_models",
    "key_tags_commits",
    "original_question",
    "what_was_built",
    "turning_point_trigger",
    "gained",
    "lost_or_debt",
    "grade_mix",
    "dossier_path",
)

# Mirrors wen/scripts/cutover_verify.py link & secret checks.
RETIRED_ARCHIVE_PREFIXES: tuple[str, ...] = (
    "theories/",
    "_process/",
    "tools/",
    "experiments/",
    "drafts/",
    "daoli/",
    "sources/",
    "papers/",
    "palomar/",
    "worldbuilding/",
    "spec/",
    "wen/wen-core/",
    "wen/history/wen3-archive/wen-li/文理执核.wen",
    "README.zh.md",
)

MD_LINK_RE: re.Pattern[str] = re.compile(r"\[[^\]]*\]\(([^)]+)\)")

SECRET_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("private_key_block", re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----")),
    ("aws_access_key", re.compile(r"\bAKIA[0-9A-Z]{16}\b")),
    ("github_pat", re.compile(r"\bgh[pousr]_[A-Za-z0-9]{30,}\b")),
    ("openai_sk", re.compile(r"\bsk-(?:proj-|live-)?[A-Za-z0-9]{24,}\b")),
    ("anthropic_key", re.compile(r"\bsk-ant-[A-Za-z0-9_-]{20,}\b")),
    ("google_api_key", re.compile(r"\bAIza[0-9A-Za-z_-]{35}\b")),
)


def classify_location(location: str) -> str:
    loc = location.strip()
    if loc.startswith("HEAD:"):
        return "HEAD"
    if loc.startswith("archive/v1-final:"):
        return "archive/v1-final"
    if loc.startswith("refs/salvage/"):
        return "refs/salvage"
    if loc.startswith("branch:"):
        return "branch"
    return "other"


def _strip_line_anchor(path_token: str) -> str:
    cleaned = path_token.strip().rstrip(",;)")
    if "#" in cleaned:
        cleaned = cleaned.split("#", 1)[0]
    m = re.match(r"^(.*?):\d+(?:-\d+)?$", cleaned)
    if m:
        return m.group(1)
    return cleaned


def load_salvage_types(repo_root: Path) -> dict[str, str]:
    """Load ref -> git object type ('commit', 'blob', 'tree', ...) from history/SALVAGE-INDEX.json."""
    index_path = repo_root / "history" / "SALVAGE-INDEX.json"
    if not index_path.is_file():
        return {}
    try:
        raw = json.loads(index_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    refs = raw.get("refs")
    if not isinstance(refs, list):
        return {}
    out: dict[str, str] = {}
    for entry in refs:
        if not isinstance(entry, dict):
            continue
        ref = entry.get("ref")
        obj_type = entry.get("type")
        if isinstance(ref, str) and isinstance(obj_type, str) and ref.strip() and obj_type.strip():
            out[ref.strip()] = obj_type.strip()
    return out


def derive_git_command(location: str, salvage_types: dict[str, str] | None = None) -> str:
    """Derive a clean copyable git command or path for archived/salvage/branch items."""
    loc = location.strip()
    if loc.startswith("archive/v1-final:"):
        rest = loc[len("archive/v1-final:") :].strip()
        if not rest:
            return "git ls-tree --name-only archive/v1-final"
        token = _strip_line_anchor(rest.split()[0])
        if token in (".", "./"):
            return "git ls-tree --name-only archive/v1-final"
        if token.endswith("/"):
            return f"git ls-tree -r --name-only archive/v1-final {token.rstrip('/')}"
        return f"git show archive/v1-final:{token}"

    if loc.startswith("refs/salvage/"):
        if ":" in loc:
            ref_part, rest = loc.split(":", 1)
            rest = rest.strip()
            if not rest:
                return f"git ls-tree --name-only {ref_part}"
            token = _strip_line_anchor(rest.split()[0])
            if token in (".", "./"):
                return f"git ls-tree --name-only {ref_part}"
            if token.endswith("/"):
                return f"git ls-tree -r --name-only {ref_part} {token.rstrip('/')}"
            return f"git show {ref_part}:{token}"
        ref_token = loc.split()[0].rstrip(",;)")
        obj_type = (salvage_types or {}).get(ref_token, "")
        if obj_type == "blob":
            return f"git show {ref_token}"
        if obj_type == "tree":
            return f"git ls-tree --name-only {ref_token}"
        return f"git log --oneline -n 20 {ref_token}"

    if loc.startswith("branch:"):
        rest = loc[len("branch:") :].strip()
        if not rest:
            return ""
        first = rest.split()[0].rstrip(",;)")
        if ":" in first:
            br, path_part = first.split(":", 1)
            token = _strip_line_anchor(path_part)
            if token in (".", "./"):
                return f"git ls-tree --name-only {br}"
            if token.endswith("/"):
                return f"git ls-tree -r --name-only {br} {token.rstrip('/')}"
            return f"git show {br}:{token}"
        return f"git log --oneline -n 20 {first}"

    return ""


def derive_head_rel_path(location: str) -> str:
    loc = location.strip()
    if not loc.startswith("HEAD:"):
        return ""
    rest = loc[len("HEAD:") :].strip()
    if not rest:
        return ""
    token = _strip_line_anchor(rest.split()[0])
    if any(ch in token for ch in ("*", "?", "[", "{")):
        return ""
    return token


def load_history_pieces_index(repo_root: Path) -> tuple[dict[str, str], dict[str, str]]:
    """Load unpacked history/pieces/MANIFEST.json into (exact_file_map, unique_dir_map)."""
    manifest_path = repo_root / "history" / "pieces" / "MANIFEST.json"
    if not manifest_path.is_file():
        return {}, {}
    try:
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}, {}
    files = raw.get("files")
    if not isinstance(files, list):
        return {}, {}

    exact_map: dict[str, str] = {}
    dir_candidates: dict[str, set[str]] = {}
    for entry in files:
        if not isinstance(entry, dict):
            continue
        src = entry.get("source_path")
        dst = entry.get("path")
        if not isinstance(src, str) or not isinstance(dst, str):
            continue
        src_norm = src.strip("/")
        dst_norm = dst.strip("/")
        if not src_norm or not dst_norm:
            continue
        exact_map[src_norm] = dst_norm
        src_parts = src_norm.split("/")
        dst_parts = dst_norm.split("/")
        # Walk paired parent directories from deepest file parent upwards.
        s_parent = src_parts[:-1]
        d_parent = dst_parts[:-1]
        while s_parent and d_parent and len(d_parent) >= 4:
            s_dir = "/".join(s_parent)
            d_dir = "/".join(d_parent)
            dir_candidates.setdefault(s_dir, set()).add(d_dir)
            if s_parent[-1] != d_parent[-1]:
                break
            s_parent = s_parent[:-1]
            d_parent = d_parent[:-1]

    unique_dir_map: dict[str, str] = {
        k: next(iter(v)) for k, v in dir_candidates.items() if len(v) == 1
    }
    return exact_map, unique_dir_map


def load_history_piece_refs(repo_root: Path) -> list[tuple[str, str, str]]:
    """Return (path, source_ref, source_commit) for every unpacked history/pieces file."""
    manifest_path = repo_root / "history" / "pieces" / "MANIFEST.json"
    if not manifest_path.is_file():
        return []
    try:
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return []
    files = raw.get("files")
    if not isinstance(files, list):
        return []
    out: list[tuple[str, str, str]] = []
    for entry in files:
        if not isinstance(entry, dict):
            continue
        path = entry.get("path")
        ref = entry.get("source_ref")
        commit = entry.get("source_commit")
        if isinstance(path, str) and isinstance(ref, str):
            out.append((path.strip("/"), ref, commit if isinstance(commit, str) else ""))
    return out


def derive_revision_note(
    loc_bucket: str,
    history_path: str,
    piece_refs: list[tuple[str, str, str]] | tuple[()],
) -> str:
    """Flag items whose local unpacked copy came from a different revision than `location`."""
    if loc_bucket != "archive/v1-final" or not history_path:
        return ""
    hp = history_path.strip("/")
    prefix = hp + "/"
    total = 0
    others: dict[tuple[str, str], int] = {}
    for path, ref, commit in piece_refs:
        if path != hp and not path.startswith(prefix):
            continue
        total += 1
        if ref != "archive/v1-final":
            others[(ref, commit)] = others.get((ref, commit), 0) + 1
    if not others:
        return ""
    parts = [
        f"{count}/{total} 个本地文件取自 {ref} @ {commit[:10]}"
        for (ref, commit), count in sorted(others.items())
    ]
    return (
        "Revision note: location 指向 archive/v1-final，但 history_path 的本地副本 "
        + "；".join(parts)
        + "。两处是不同修订，不得混为一谈"
        + f"（对照：git diff archive/v1-final {sorted(others)[0][0]} -- <path>）。"
    )


def derive_history_path(
    location: str,
    pieces_index: tuple[dict[str, str], dict[str, str]],
    repo_root: Path,
) -> str:
    """Resolve an archive/v1-final or refs/salvage location to its unpacked history/pieces path if present."""
    exact_map, dir_map = pieces_index
    if not exact_map and not dir_map:
        return ""
    loc = location.strip()
    token = ""
    if loc.startswith("archive/v1-final:"):
        rest = loc[len("archive/v1-final:") :].strip()
        if rest:
            token = _strip_line_anchor(rest.split()[0])
    elif loc.startswith("refs/salvage/37papers-remediated-20261210:"):
        rest = loc[len("refs/salvage/37papers-remediated-20261210:") :].strip()
        if rest:
            token = _strip_line_anchor(rest.split()[0])
    else:
        return ""

    norm = token.strip("/")
    if not norm:
        return ""

    if norm in exact_map:
        cand = exact_map[norm]
        if (repo_root / cand).exists():
            return cand

    if norm in dir_map:
        cand = dir_map[norm]
        if (repo_root / cand).exists():
            return cand

    if norm == "papers" and (repo_root / "history" / "pieces" / "alignment-and-governance" / "papers" / "CATALOG.json").is_file():
        return "history/pieces/alignment-and-governance/papers/CATALOG.json"

    # For specific remediated paper files whose filename shifted slightly, fall back to the paper directory if unpacked.
    if norm.startswith("papers/") and norm.count("/") >= 2:
        paper_dir = "/".join(norm.split("/")[:2])
        if paper_dir in dir_map:
            cand = dir_map[paper_dir]
            if (repo_root / cand).exists():
                return cand

    return ""


def _check_prose_links(
    text: str,
    context: str,
    errors: list[str],
    warnings: list[str],
) -> None:
    if "file://" in text:
        warnings.append(f"{context}: contains absolute file:// URI")
    for m in MD_LINK_RE.finditer(text):
        raw_target = m.group(1).strip()
        if not raw_target or raw_target.startswith(("#", "http://", "https://", "mailto:")):
            continue
        norm = raw_target.lstrip("./")
        for pref in RETIRED_ARCHIVE_PREFIXES:
            if norm == pref.rstrip("/") or norm.startswith(pref):
                errors.append(
                    f"{context}: forbidden markdown link to retired archive prefix '{raw_target}'"
                )
                break


def _scan_secrets_in_text(text: str, label: str, errors: list[str]) -> None:
    for kind, pat in SECRET_PATTERNS:
        for m in pat.finditer(text):
            digest = hashlib.sha256(m.group(0).encode("utf-8")).hexdigest()[:12]
            errors.append(f"{label}: matched secret pattern {kind} (sha256:{digest})")


def check_markdown_links_in_dir(
    atlas_dir: Path,
    repo_root: Path,
    errors: list[str],
) -> dict[str, int]:
    """Mirror cutover_verify.py relative-link & secret hygiene across history/archaeology/**/*.md."""
    files_checked = 0
    links_checked = 0
    broken_count = 0
    root_resolved = repo_root.resolve()

    for md in sorted(atlas_dir.rglob("*.md")):
        if not md.is_file():
            continue
        files_checked += 1
        rel_md = md.relative_to(atlas_dir).as_posix()
        text = md.read_text(encoding="utf-8", errors="replace")
        _scan_secrets_in_text(text, f"md:{rel_md}", errors)
        in_fence = False
        for lineno, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("```"):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            for m in MD_LINK_RE.finditer(line):
                raw_target = m.group(1).strip()
                if not raw_target or raw_target.startswith(
                    ("#", "http://", "https://", "mailto:")
                ):
                    continue
                path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
                if path_part.startswith(("file:./", "file:../")):
                    path_part = path_part[5:]
                if not path_part:
                    continue
                links_checked += 1
                resolved = (md.parent / path_part).resolve()
                if not resolved.exists():
                    broken_count += 1
                    errors.append(
                        f"md:{rel_md}:{lineno}: broken relative link '{raw_target}'"
                    )
                    continue
                try:
                    resolved.relative_to(root_resolved)
                except ValueError:
                    broken_count += 1
                    errors.append(
                        f"md:{rel_md}:{lineno}: relative link escapes repo root '{raw_target}'"
                    )

    return {
        "markdown_files_checked": files_checked,
        "markdown_links_checked": links_checked,
        "markdown_broken_links": broken_count,
    }


def _load_json_file(path: Path, errors: list[str]) -> dict[str, Any] | None:
    if not path.is_file():
        errors.append(f"missing required input file: {path.name}")
        return None
    raw = path.read_text(encoding="utf-8")
    _scan_secrets_in_text(raw, f"json:{path.name}", errors)
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        errors.append(f"{path.name}: invalid JSON ({exc})")
        return None
    if not isinstance(data, dict):
        errors.append(f"{path.name}: top-level JSON value must be an object")
        return None
    return data


def validate_epochs(
    data: dict[str, Any],
    atlas_dir: Path,
    errors: list[str],
    warnings: list[str],
) -> list[dict[str, Any]]:
    section = data.get("section")
    if section != "epochs":
        warnings.append(f"epochs.json: expected section='epochs', got {section!r}")
    raw_items = data.get("items")
    if not isinstance(raw_items, list):
        errors.append("epochs.json: 'items' must be a list")
        return []
    if len(raw_items) == 0:
        errors.append("epochs.json: 'items' is empty")
        return []

    seen_ids: set[str] = set()
    seen_codes: set[str] = set()
    normalized: list[dict[str, Any]] = []

    for idx, entry in enumerate(raw_items):
        ctx = f"epochs.json[{idx}]"
        if not isinstance(entry, dict):
            errors.append(f"{ctx}: epoch entry must be an object")
            continue
        missing = [f for f in REQUIRED_EPOCH_FIELDS if f not in entry]
        if missing:
            errors.append(f"{ctx}: missing required fields: {', '.join(missing)}")
            continue

        eid = entry.get("id")
        code = entry.get("code")
        if not isinstance(eid, str) or not eid.strip():
            errors.append(f"{ctx}: 'id' must be a non-empty string")
        elif eid in seen_ids:
            errors.append(f"{ctx}: duplicate epoch id '{eid}'")
        else:
            seen_ids.add(eid)

        if not isinstance(code, str) or not code.strip():
            errors.append(f"{ctx}: 'code' must be a non-empty string")
            era_key = eid if isinstance(eid, str) and eid in ERA_SET else ""
        else:
            if code in seen_codes:
                errors.append(f"{ctx}: duplicate epoch code '{code}'")
            seen_codes.add(code)
            if code in ERA_SET:
                era_key = code
            elif isinstance(eid, str) and eid in ERA_SET:
                era_key = eid
            else:
                era_key = code
                warnings.append(
                    f"{ctx}: neither epoch code '{code}' nor id '{eid}' is in canonical ERAS"
                )

        for txt_field in (
            "title",
            "date_range",
            "original_question",
            "what_was_built",
            "turning_point_trigger",
            "gained",
            "lost_or_debt",
            "dossier_path",
        ):
            val = entry.get(txt_field)
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{ctx} ({eid}): '{txt_field}' must be a non-empty string")
            else:
                _check_prose_links(val, f"{ctx}.{txt_field}", errors, warnings)

        dossier = entry.get("dossier_path")
        if isinstance(dossier, str) and dossier.strip():
            dp = dossier.strip()
            if dp.startswith("/") or ".." in Path(dp).parts:
                errors.append(
                    f"{ctx} ({eid}): dossier_path '{dp}' must stay relative inside history/archaeology/"
                )
            elif not (atlas_dir / dp).is_file():
                warnings.append(f"{ctx} ({eid}): dossier_path '{dp}' not found on disk yet")

        item_copy = dict(entry)
        item_copy["era_key"] = era_key
        normalized.append(item_copy)

    return normalized


def validate_asset_section(
    section_name: str,
    filename: str,
    data: dict[str, Any],
    repo_root: Path,
    seen_global_ids: dict[str, str],
    errors: list[str],
    warnings: list[str],
    pieces_index: tuple[dict[str, str], dict[str, str]] = ({}, {}),
    piece_refs: list[tuple[str, str, str]] | tuple[()] = (),
    salvage_types: dict[str, str] | None = None,
) -> list[dict[str, Any]]:
    declared_section = data.get("section")
    if declared_section != section_name:
        warnings.append(
            f"{filename}: declared section={declared_section!r} differs from expected {section_name!r}"
        )
    raw_items = data.get("items")
    if not isinstance(raw_items, list):
        errors.append(f"{filename}: 'items' must be a list")
        return []
    if len(raw_items) == 0:
        warnings.append(f"{filename}: 'items' is empty")
        return []

    validated: list[dict[str, Any]] = []

    for idx, item in enumerate(raw_items):
        ctx = f"{filename}[{idx}]"
        if not isinstance(item, dict):
            errors.append(f"{ctx}: item must be an object")
            continue

        missing = [f for f in REQUIRED_ITEM_FIELDS if f not in item]
        if missing:
            errors.append(f"{ctx}: missing required fields: {', '.join(missing)}")
            continue

        item_id = item.get("id")
        id_label = item_id if isinstance(item_id, str) and item_id.strip() else f"idx:{idx}"

        for field in NONEMPTY_STRING_ITEM_FIELDS:
            val = item.get(field)
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{ctx} ({id_label}): '{field}' must be a non-empty string")

        if isinstance(item_id, str) and item_id.strip():
            if item_id != item_id.strip() and item_id.strip().startswith("DE-"):
                errors.append(f"{ctx}: DE card id contains surrounding whitespace: {item_id!r}")
            elif item_id.startswith("DE-") and not RED_CARD_ID_RE.fullmatch(item_id):
                errors.append(
                    f"{ctx}: malformed non-canonical DE card id {item_id!r} "
                    "(expected DE-01..DE-99 or DE-100.. without leading-zero padding)"
                )
            clean_id = item_id.strip()
            if clean_id in seen_global_ids:
                errors.append(
                    f"{ctx}: duplicate global id '{clean_id}' (already defined in {seen_global_ids[clean_id]})"
                )
            else:
                seen_global_ids[clean_id] = filename

        era = item.get("era")
        if not isinstance(era, str) or era not in ERA_SET:
            errors.append(f"{ctx} ({id_label}): invalid era {era!r}")

        domain = item.get("domain")
        if not isinstance(domain, str) or domain not in DOMAIN_SET:
            errors.append(f"{ctx} ({id_label}): invalid domain {domain!r}")

        kind = item.get("kind")
        if not isinstance(kind, str) or kind not in KIND_SET:
            errors.append(f"{ctx} ({id_label}): invalid kind {kind!r}")

        grade = item.get("grade")
        if not isinstance(grade, str) or grade not in GRADE_SET:
            errors.append(f"{ctx} ({id_label}): invalid grade {grade!r}")

        action = item.get("action")
        if not isinstance(action, str) or action not in ACTION_SET:
            errors.append(f"{ctx} ({id_label}): invalid action {action!r}")

        lenses = item.get("lenses")
        clean_lenses: list[str] = []
        if not isinstance(lenses, list):
            errors.append(f"{ctx} ({id_label}): 'lenses' must be a list")
        else:
            seen_l: set[str] = set()
            for lv in lenses:
                if not isinstance(lv, str) or lv not in LENS_SET:
                    errors.append(f"{ctx} ({id_label}): invalid lens {lv!r}")
                elif lv in seen_l:
                    warnings.append(f"{ctx} ({id_label}): duplicate lens '{lv}'")
                else:
                    seen_l.add(lv)
                    clean_lenses.append(lv)

        evidence = item.get("evidence")
        if not isinstance(evidence, list):
            errors.append(f"{ctx} ({id_label}): 'evidence' must be a list")
        else:
            if len(evidence) == 0:
                if (
                    section_name == "dead_ends"
                    and isinstance(item_id, str)
                    and RED_CARD_ID_RE.fullmatch(item_id)
                ):
                    errors.append(f"{ctx} ({id_label}): numbered red card 'evidence' list must be non-empty")
                else:
                    warnings.append(f"{ctx} ({id_label}): 'evidence' list is empty")
            for e_idx, ev in enumerate(evidence):
                if not isinstance(ev, str) or not ev.strip():
                    errors.append(
                        f"{ctx} ({id_label}): evidence[{e_idx}] must be a non-empty string"
                    )
                else:
                    _check_prose_links(ev, f"{ctx}({id_label}).evidence[{e_idx}]", errors, warnings)

        location = item.get("location")
        loc_str = location.strip() if isinstance(location, str) else ""
        loc_bucket = classify_location(loc_str)
        if loc_str and loc_bucket == "other":
            warnings.append(
                f"{ctx} ({id_label}): non-canonical location prefix in '{loc_str}' "
                "(expected HEAD:, archive/v1-final:, refs/salvage/, or branch:)"
            )
        if loc_str and ("[" in loc_str and "](" in loc_str):
            errors.append(f"{ctx} ({id_label}): location must not contain markdown link syntax")

        if loc_bucket == "HEAD":
            head_rel = derive_head_rel_path(loc_str)
            if head_rel and not (repo_root / head_rel).exists():
                warnings.append(
                    f"{ctx} ({id_label}): HEAD location path not found on disk: '{head_rel}'"
                )

        for prose_field in ("title", "metrics", "what_it_did", "value_verdict"):
            pv = item.get(prose_field)
            if isinstance(pv, str):
                _check_prose_links(pv, f"{ctx}({id_label}).{prose_field}", errors, warnings)

        status = item.get("status")
        if status is None:
            if isinstance(item_id, str) and RED_CARD_ID_RE.fullmatch(item_id.strip()):
                errors.append(
                    f"{ctx} ({id_label}): numbered red card must carry 'status' "
                    f"({'/'.join(STATUSES)})"
                )
        elif not isinstance(status, str) or status not in STATUS_SET:
            errors.append(f"{ctx} ({id_label}): invalid status {status!r}")
        else:
            if status == "resolved" and not (
                isinstance(item.get("resolved_by"), str) and item["resolved_by"].strip()
            ):
                errors.append(f"{ctx} ({id_label}): status 'resolved' requires 'resolved_by'")
            if status == "narrowed" and not (
                isinstance(item.get("status_detail"), str) and item["status_detail"].strip()
            ):
                errors.append(f"{ctx} ({id_label}): status 'narrowed' requires 'status_detail'")
        for opt in OPTIONAL_STRING_ITEM_FIELDS:
            ov = item.get(opt)
            if ov is not None and (not isinstance(ov, str) or not ov.strip()):
                errors.append(f"{ctx} ({id_label}): '{opt}' must be a non-empty string when present")

        archetype = item.get("archetype")
        if archetype is None:
            if (
                section_name == "dead_ends"
                and isinstance(item_id, str)
                and RED_CARD_ID_RE.fullmatch(item_id)
            ):
                errors.append(
                    f"{ctx} ({id_label}): numbered red card must carry 'archetype' "
                    f"({'/'.join(ARCHETYPES)})"
                )
        elif not isinstance(archetype, str) or archetype not in ARCHETYPE_SET:
            errors.append(
                f"{ctx} ({id_label}): invalid archetype {archetype!r} "
                f"(expected exact one of {', '.join(ARCHETYPES)} without padding)"
            )

        ev_commit = item.get("evidence_commit")
        if ev_commit is not None:
            if not isinstance(ev_commit, str) or not COMMIT_HEX_RE.fullmatch(ev_commit):
                errors.append(
                    f"{ctx} ({id_label}): 'evidence_commit' must be a lowercase hex commit hash "
                    f"(10-40 chars), got {ev_commit!r}"
                )

        fclass = item.get("failure_class")
        if fclass is not None:
            if not isinstance(fclass, str) or not FAILURE_CLASS_RE.fullmatch(fclass.strip()):
                errors.append(
                    f"{ctx} ({id_label}): invalid failure_class {fclass!r} (expected A/B/C or '+' combination)"
                )

        rules_raw = item.get("rules")
        if rules_raw is not None:
            if not isinstance(rules_raw, list):
                errors.append(f"{ctx} ({id_label}): 'rules' must be a list")
            else:
                for r_idx, rv in enumerate(rules_raw):
                    if not isinstance(rv, str) or not RULE_ID_RE.fullmatch(rv.strip()):
                        errors.append(f"{ctx} ({id_label}): invalid rules[{r_idx}] {rv!r} (expected RL-xx)")

        log_raw = item.get("log")
        if log_raw is not None:
            if not isinstance(log_raw, list):
                errors.append(f"{ctx} ({id_label}): 'log' must be a list")
            else:
                for l_idx, entry in enumerate(log_raw):
                    lctx = f"{ctx} ({id_label}).log[{l_idx}]"
                    if not isinstance(entry, dict):
                        errors.append(f"{lctx}: entry must be an object")
                        continue
                    l_date = entry.get("date")
                    if not isinstance(l_date, str) or not l_date.strip():
                        errors.append(f"{lctx}: 'date' must be a non-empty string")
                    l_commit = entry.get("commit")
                    if not isinstance(l_commit, str) or not COMMIT_HEX_RE.fullmatch(l_commit.strip()):
                        errors.append(
                            f"{lctx}: 'commit' must be a lowercase hex commit hash (10-40 chars), got {l_commit!r}"
                        )
                    l_kind = entry.get("kind")
                    if not isinstance(l_kind, str) or l_kind not in LOG_KIND_SET:
                        errors.append(
                            f"{lctx}: invalid kind {l_kind!r} (expected one of {', '.join(LOG_KINDS)})"
                        )
                    l_note = entry.get("note")
                    if not isinstance(l_note, str) or not l_note.strip():
                        errors.append(f"{lctx}: 'note' must be a non-empty string")
                    l_ref = entry.get("ref")
                    if l_ref is not None and (not isinstance(l_ref, str) or not l_ref.strip()):
                        errors.append(f"{lctx}: 'ref' must be a non-empty string when present")
                    l_cls = entry.get("class")
                    if l_cls is not None and (
                        not isinstance(l_cls, str) or not FAILURE_CLASS_RE.fullmatch(l_cls.strip())
                    ):
                        errors.append(f"{lctx}: invalid class {l_cls!r}")
                    if l_kind == "correction":
                        res_def = entry.get("residual_defect")
                        if not isinstance(res_def, str) or not res_def.strip():
                            errors.append(
                                f"{lctx}: kind 'correction' requires non-empty 'residual_defect'"
                            )

        related_raw = item.get("related_paths")
        related_clean: list[str] = []
        if related_raw is not None:
            if not isinstance(related_raw, list):
                errors.append(f"{ctx} ({id_label}): 'related_paths' must be a list")
            else:
                for rp in related_raw:
                    if not isinstance(rp, str) or not rp.strip():
                        errors.append(f"{ctx} ({id_label}): related_paths entries must be non-empty strings")
                    elif not (repo_root / rp.strip().rstrip("/")).exists():
                        errors.append(f"{ctx} ({id_label}): related path not found on disk: '{rp}'")
                    else:
                        related_clean.append(rp.strip().rstrip("/"))

        explicit_hp = item.get("history_path")
        explicit_hp_clean = ""
        if explicit_hp is not None:
            if not isinstance(explicit_hp, str) or not explicit_hp.strip():
                errors.append(f"{ctx} ({id_label}): 'history_path' must be a non-empty string when present")
            elif not (repo_root / explicit_hp.strip().rstrip("/")).exists():
                errors.append(f"{ctx} ({id_label}): history_path not found on disk: '{explicit_hp}'")
            else:
                explicit_hp_clean = explicit_hp.strip().rstrip("/")

        if section_name == "lean_retired":
            hp_val = explicit_hp_clean
            if not hp_val:
                errors.append(f"{ctx} ({id_label}): lean_retired requires explicit 'history_path'")
            else:
                hp_file = repo_root / hp_val
                manifest_file = repo_root / "history" / "pieces" / "MANIFEST.json"
                if hp_file.is_file() and manifest_file.is_file():
                    try:
                        mdata = json.loads(manifest_file.read_text(encoding="utf-8"))
                        by_path = {e.get("path"): e for e in mdata.get("files", []) if isinstance(e, dict)}
                        mentry = by_path.get(hp_val)
                        if mentry is None:
                            errors.append(f"{ctx} ({id_label}): '{hp_val}' missing from history/pieces/MANIFEST.json")
                        else:
                            actual_sha = hashlib.sha256(hp_file.read_bytes()).hexdigest()
                            if actual_sha != mentry.get("sanitized_sha256"):
                                errors.append(f"{ctx} ({id_label}): SHA-256 mismatch vs MANIFEST.json for '{hp_val}'")
                    except Exception as exc:
                        errors.append(f"{ctx} ({id_label}): failed to verify MANIFEST.json: {exc}")
            ext_wits = item.get("extracted_witnesses")
            if not isinstance(ext_wits, list) or not ext_wits:
                errors.append(f"{ctx} ({id_label}): lean_retired requires non-empty 'extracted_witnesses' list")
            else:
                for w in ext_wits:
                    if not isinstance(w, str) or "." not in w:
                        errors.append(f"{ctx} ({id_label}): invalid extracted_witnesses entry: {w!r}")
                        continue
                    parts = w.split(".")
                    mod_parts, decl_name = parts[:-1], parts[-1]
                    lean_path = repo_root / "formal" / (Path(*mod_parts).with_suffix(".lean"))
                    if not lean_path.is_file():
                        errors.append(f"{ctx} ({id_label}): extracted_witnesses module missing: {lean_path.relative_to(repo_root).as_posix()}")
                    else:
                        txt = lean_path.read_text(encoding="utf-8", errors="replace")
                        if not re.search(rf"\b(?:theorem|def|lemma|abbrev|inductive|structure)\s+{re.escape(decl_name)}\b", txt):
                            errors.append(f"{ctx} ({id_label}): extracted_witnesses decl '{decl_name}' not found in {lean_path.relative_to(repo_root).as_posix()}")

        enriched = dict(item)
        enriched["lenses"] = clean_lenses
        enriched["source_section"] = section_name
        enriched["location_bucket"] = loc_bucket
        enriched["git_command"] = derive_git_command(loc_str, salvage_types=salvage_types)
        enriched["head_rel_path"] = derive_head_rel_path(loc_str) if loc_bucket == "HEAD" else ""
        enriched["history_path"] = explicit_hp_clean or derive_history_path(
            loc_str, pieces_index, repo_root
        )
        enriched["related_paths"] = related_clean
        enriched["revision_note"] = derive_revision_note(
            loc_bucket, enriched["history_path"], piece_refs
        )
        validated.append(enriched)

    return validated


def compute_item_summary(items: list[dict[str, Any]]) -> dict[str, Any]:
    by_section: dict[str, int] = {sec: 0 for sec, _ in ASSET_SOURCES}
    by_era: dict[str, int] = {e: 0 for e in ERAS}
    by_domain: dict[str, int] = {d: 0 for d in DOMAINS}
    by_kind: dict[str, int] = {k: 0 for k in KINDS}
    by_grade: dict[str, int] = {g: 0 for g in GRADES}
    by_action: dict[str, int] = {a: 0 for a in ACTIONS}
    by_lens: dict[str, int] = {lv: 0 for lv in LENSES}
    by_location_bucket: dict[str, int] = {b: 0 for b in LOCATION_BUCKETS}

    grade_by_era: dict[str, dict[str, int]] = {e: {g: 0 for g in GRADES} for e in ERAS}
    grade_by_section: dict[str, dict[str, int]] = {
        sec: {g: 0 for g in GRADES} for sec, _ in ASSET_SOURCES
    }
    grade_by_domain: dict[str, dict[str, int]] = {d: {g: 0 for g in GRADES} for d in DOMAINS}
    grade_by_action: dict[str, dict[str, int]] = {a: {g: 0 for g in GRADES} for a in ACTIONS}
    grade_by_location: dict[str, dict[str, int]] = {
        b: {g: 0 for g in GRADES} for b in LOCATION_BUCKETS
    }
    action_by_grade: dict[str, dict[str, int]] = {g: {a: 0 for a in ACTIONS} for g in GRADES}

    for it in items:
        sec = it.get("source_section", "")
        era = it.get("era", "")
        dom = it.get("domain", "")
        kind = it.get("kind", "")
        grade = it.get("grade", "")
        action = it.get("action", "")
        loc_b = it.get("location_bucket", "other")
        lenses = it.get("lenses", [])

        if sec in by_section:
            by_section[sec] += 1
        if era in by_era:
            by_era[era] += 1
        if dom in by_domain:
            by_domain[dom] += 1
        if kind in by_kind:
            by_kind[kind] += 1
        if grade in by_grade:
            by_grade[grade] += 1
        if action in by_action:
            by_action[action] += 1
        if loc_b in by_location_bucket:
            by_location_bucket[loc_b] += 1
        for lv in lenses:
            if lv in by_lens:
                by_lens[lv] += 1

        if grade in GRADE_SET:
            if era in grade_by_era:
                grade_by_era[era][grade] += 1
            if sec in grade_by_section:
                grade_by_section[sec][grade] += 1
            if dom in grade_by_domain:
                grade_by_domain[dom][grade] += 1
            if action in grade_by_action:
                grade_by_action[action][grade] += 1
            if loc_b in grade_by_location:
                grade_by_location[loc_b][grade] += 1
            if action in ACTION_SET:
                action_by_grade[grade][action] += 1

    in_history_pieces = sum(1 for it in items if it.get("history_path"))
    by_status: dict[str, int] = {s: 0 for s in STATUSES}
    for it in items:
        st = it.get("status")
        if isinstance(st, str) and st in by_status:
            by_status[st] += 1
    return {
        "total_items": len(items),
        "in_history_pieces": in_history_pieces,
        "with_revision_note": sum(1 for it in items if it.get("revision_note")),
        "by_status": by_status,
        "by_section": by_section,
        "by_era": by_era,
        "by_domain": by_domain,
        "by_kind": by_kind,
        "by_grade": by_grade,
        "by_action": by_action,
        "by_lens": by_lens,
        "by_location_bucket": by_location_bucket,
        "grade_by_era": grade_by_era,
        "grade_by_section": grade_by_section,
        "grade_by_domain": grade_by_domain,
        "grade_by_action": grade_by_action,
        "grade_by_location": grade_by_location,
        "action_by_grade": action_by_grade,
    }


def collect_dossier_manifest(atlas_dir: Path) -> list[dict[str, str]]:
    """Collect relative links to Markdown dossiers & data files present in history/archaeology/."""
    known_docs: tuple[tuple[str, str, str], ...] = (
        ("README.zh.md", "Layer 1 · 全景制高点", "一页全景综合、三层变焦导航、战略落位与会话查阅规约"),
        ("FIVE-LENSES.zh.md", "Layer 1 · 五重历史透镜", "围绕真知、最远、连接、智慧与动态的全史深析及校准"),
        ("epochs/01-genesis-and-foundations.zh.md", "Layer 2 · 分期一", "创世纪与奠基（2021-05 → 2026-11-11：Pre-Repo, E1–E3）"),
        ("epochs/02-unification-sprint-cutover.zh.md", "Layer 2 · 分期二", "统一冲刺与 v1.0 切仓（2026-11-12 → 12-10：E4–E6, Cutover）"),
        ("epochs/03-post-v1-and-astra-era.zh.md", "Layer 2 · 分期三", "切仓后与 Astra 时代（2026-12-10 → 12-16：Post-v1 & Astra）"),
        ("ledgers/papers-49.zh.md", "Layer 3 · 49 篇论文台账", "37 篇归档编号论文 + Paper 38 + 12 篇现役论文逐篇核验"),
        ("ledgers/lean-pre-v1.zh.md", "Layer 3 · 切仓前 Lean 台账", "archive/v1-final 4,664 文件 / 150+ 包估值与 6 条承重桥"),
        ("ledgers/lean-post-v1.zh.md", "Layer 3 · 切仓后 Lean 台账", "formal/Dao 83 模块 + direction-review 35 子目录全量审定"),
        ("ledgers/experiments-and-subsystems.zh.md", "Layer 3 · 实验与子系统台账", "225 归档实验 + 242 TESTS + wen/mirror/salvage/工作树全图"),
        ("ledgers/dead-ends-and-retractions.zh.md", "Layer 3 · 红牌禁区与撤回录", "D 级死胡同、过家家范式、证伪案例与 AGENTS.md 23 次治理化石"),
        ("ledgers/cross-model-review.zh.md", "Layer 3 · 跨模型独立审阅", "Claude Opus 独立审阅 + GPT Astra 6.3 温/冷双读分歧矩阵"),
        ("data/schema.md", "Layer 4 · 数据契约与标尺", "四级 A/B/C/D 标尺、五重透镜、JSON 契约与链接卫生规范"),
        ("data/atlas.json", "Layer 4 · 合并总数据", "机器可读全量 JSON（含各维度交叉统计）"),
        ("data/lean.json", "Layer 4 · 合并 Lean 数据", "切仓前后全量 Lean 资产合并 JSON"),
        ("../query.py", "查询入口 · history/query.py", "只读零依赖 CLI：--all 五视图、--refs 反向链接、--red-cards --numbered、别名与跨视图提示"),
        ("../branches/README.md", "视图 D · history/branches/", "4 条未合入分支的差异叠层（相对 merge-base，不是完整仓库副本）与 MANIFEST.json 校验"),
        ("../SALVAGE-INDEX.json", "视图 E · refs/salvage 索引", "全部 refs/salvage/* 快照的机读索引（可达性、家族、检查命令）"),
        ("../RAW-ARCHIVE.md", "原始归档指南", "archive/v1-final 与 refs/salvage 的只读检查命令及不解包范围"),
    )
    found: list[dict[str, str]] = []
    for rel, label, desc in known_docs:
        exists = (atlas_dir / rel).is_file() or rel in ("data/atlas.json", "data/lean.json")
        found.append(
            {
                "path": rel,
                "label": label,
                "description": desc,
                "exists": "yes" if exists else "pending",
            }
        )
    return found


def safe_json_for_html_script(payload: dict[str, Any]) -> str:
    """Serialize JSON safely for embedding inside <script type='application/json'>."""
    raw = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    return (
        raw.replace("</", "<\\/")
        .replace("<!--", "<\\!--")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


HTML_TEMPLATE: str = r"""<!DOCTYPE html>
<html lang="zh-CN" data-theme="light">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>見道 · 全史考古图谱 (2021–2026) — Seeing the Way Historical Atlas</title>
<style>
:root {
  --bg: #f6f2e9;
  --bg-subtle: #eee8db;
  --surface: #fffdf8;
  --surface-2: #f9f6ee;
  --ink: #1e1b18;
  --ink-muted: #5a534a;
  --ink-faint: #847b70;
  --border: #dfd7c8;
  --border-strong: #c8bca8;
  --accent: #9c3424;
  --accent-soft: #f5e4e0;
  --grade-a: #1c6b4e;
  --grade-a-bg: #e5f3ec;
  --grade-a-bd: #a9d6c2;
  --grade-b: #9a5d12;
  --grade-b-bg: #fbf0dc;
  --grade-b-bd: #e7c68c;
  --grade-c: #4b5d73;
  --grade-c-bg: #eaEEF3;
  --grade-c-bd: #c2cedb;
  --grade-d: #a62424;
  --grade-d-bg: #fae6e6;
  --grade-d-bd: #e5a9a9;
  --shadow-sm: 0 1px 2px rgba(29, 25, 20, 0.05);
  --shadow-md: 0 6px 22px rgba(29, 25, 20, 0.08);
  --radius: 10px;
  --radius-sm: 6px;
  --font-serif: "Songti SC", "STSong", "Noto Serif CJK SC", "Source Han Serif SC", Georgia, "Times New Roman", serif;
  --font-sans: -apple-system, BlinkMacSystemFont, "PingFang SC", "Hiragino Sans GB", "Noto Sans CJK SC", "Microsoft YaHei", "Segoe UI", sans-serif;
  --font-mono: ui-monospace, "SF Mono", SFMono-Regular, Menlo, Monaco, Consolas, monospace;
}

[data-theme="dark"] {
  --bg: #141311;
  --bg-subtle: #1d1b18;
  --surface: #1b1916;
  --surface-2: #24211d;
  --ink: #ede7dc;
  --ink-muted: #b1a89a;
  --ink-faint: #7d7569;
  --border: #322e28;
  --border-strong: #4a443b;
  --accent: #e06d58;
  --accent-soft: #36201c;
  --grade-a: #5cc498;
  --grade-a-bg: #162b22;
  --grade-a-bd: #285441;
  --grade-b: #e6a94e;
  --grade-b-bg: #2e2414;
  --grade-b-bd: #5e4722;
  --grade-c: #98aec8;
  --grade-c-bg: #1e252e;
  --grade-c-bd: #394657;
  --grade-d: #ef7676;
  --grade-d-bg: #331919;
  --grade-d-bd: #662e2e;
  --shadow-sm: 0 1px 3px rgba(0, 0, 0, 0.35);
  --shadow-md: 0 8px 28px rgba(0, 0, 0, 0.45);
}

* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--ink);
  font-family: var(--font-sans);
  font-size: 14px;
  line-height: 1.65;
  -webkit-font-smoothing: antialiased;
}
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre { font-family: var(--font-mono); font-size: 12.5px; }

/* Top Navigation */
.topbar {
  position: sticky;
  top: 0;
  z-index: 40;
  background: color-mix(in srgb, var(--surface) 92%, transparent);
  backdrop-filter: blur(10px);
  border-bottom: 1px solid var(--border);
}
.topbar-inner {
  max-width: 1320px;
  margin: 0 auto;
  padding: 10px 20px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 14px;
  flex-wrap: wrap;
}
.brand {
  display: flex;
  align-items: baseline;
  gap: 10px;
}
.brand-mark {
  font-family: var(--font-serif);
  font-weight: 700;
  font-size: 19px;
  letter-spacing: 0.04em;
  color: var(--ink);
}
.brand-sub {
  font-size: 12px;
  color: var(--ink-muted);
}
.nav-links {
  display: flex;
  align-items: center;
  gap: 4px;
  flex-wrap: wrap;
}
.nav-links a {
  padding: 5px 10px;
  border-radius: var(--radius-sm);
  color: var(--ink-muted);
  font-size: 13px;
  font-weight: 500;
  transition: background 0.15s, color 0.15s;
}
.nav-links a:hover {
  background: var(--bg-subtle);
  color: var(--ink);
  text-decoration: none;
}
.theme-btn {
  border: 1px solid var(--border-strong);
  background: var(--surface-2);
  color: var(--ink);
  border-radius: var(--radius-sm);
  padding: 5px 10px;
  font-size: 12px;
  cursor: pointer;
  font-family: var(--font-sans);
}
.theme-btn:hover { border-color: var(--accent); color: var(--accent); }

/* Container & Sections */
.container {
  max-width: 1320px;
  margin: 0 auto;
  padding: 24px 20px 64px;
}
section.block {
  margin-top: 34px;
  scroll-margin-top: 72px;
}
.section-head {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 12px;
  flex-wrap: wrap;
  margin-bottom: 14px;
  border-bottom: 1px solid var(--border);
  padding-bottom: 8px;
}
.section-head h2 {
  margin: 0;
  font-family: var(--font-serif);
  font-size: 22px;
  font-weight: 700;
  letter-spacing: 0.02em;
}
.section-head .subtitle {
  font-size: 13px;
  color: var(--ink-muted);
}

/* Hero */
.hero {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 24px 26px;
  box-shadow: var(--shadow-sm);
}
.hero-top {
  display: flex;
  justify-content: space-between;
  align-items: flex-start;
  gap: 16px;
  flex-wrap: wrap;
}
.hero h1 {
  margin: 0 0 6px;
  font-family: var(--font-serif);
  font-size: 28px;
  line-height: 1.25;
  letter-spacing: 0.02em;
}
.hero-lead {
  margin: 0;
  color: var(--ink-muted);
  max-width: 820px;
  font-size: 14.5px;
}
.meta-pills {
  display: flex;
  gap: 8px;
  flex-wrap: wrap;
  margin-top: 14px;
}
.meta-pill {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 3px 10px;
  border-radius: 999px;
  background: var(--bg-subtle);
  border: 1px solid var(--border);
  font-size: 12px;
  color: var(--ink-muted);
}
.meta-pill strong { color: var(--ink); font-family: var(--font-mono); font-weight: 600; }

/* Grade KPI Grid */
.kpi-grid {
  display: grid;
  grid-template-columns: repeat(4, minmax(0, 1fr));
  gap: 14px;
  margin-top: 18px;
}
@media (max-width: 900px) { .kpi-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
@media (max-width: 520px) { .kpi-grid { grid-template-columns: 1fr; } }
.kpi-card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 15px 16px;
  cursor: pointer;
  transition: transform 0.12s, box-shadow 0.12s, border-color 0.12s;
  text-align: left;
  position: relative;
  overflow: hidden;
}
.kpi-card:hover {
  transform: translateY(-2px);
  box-shadow: var(--shadow-md);
  border-color: var(--border-strong);
}
.kpi-card::before {
  content: "";
  position: absolute;
  left: 0;
  top: 0;
  bottom: 0;
  width: 4px;
}
.kpi-card.gA::before { background: var(--grade-a); }
.kpi-card.gB::before { background: var(--grade-b); }
.kpi-card.gC::before { background: var(--grade-c); }
.kpi-card.gD::before { background: var(--grade-d); }
.kpi-head {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 8px;
}
.kpi-label {
  font-weight: 700;
  font-size: 13.5px;
}
.kpi-card.gA .kpi-label { color: var(--grade-a); }
.kpi-card.gB .kpi-label { color: var(--grade-b); }
.kpi-card.gC .kpi-label { color: var(--grade-c); }
.kpi-card.gD .kpi-label { color: var(--grade-d); }
.kpi-num {
  font-family: var(--font-mono);
  font-size: 28px;
  font-weight: 700;
  line-height: 1.1;
  margin: 6px 0 4px;
}
.kpi-pct {
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--ink-muted);
}
.kpi-desc {
  font-size: 12px;
  color: var(--ink-muted);
  margin: 4px 0 0;
}
.kpi-bar-track {
  height: 5px;
  border-radius: 3px;
  background: var(--bg-subtle);
  margin-top: 10px;
  overflow: hidden;
}
.kpi-bar-fill { height: 100%; border-radius: 3px; }
.kpi-card.gA .kpi-bar-fill { background: var(--grade-a); }
.kpi-card.gB .kpi-bar-fill { background: var(--grade-b); }
.kpi-card.gC .kpi-bar-fill { background: var(--grade-c); }
.kpi-card.gD .kpi-bar-fill { background: var(--grade-d); }

/* Dashboard 2-column matrix */
.dash-grid {
  display: grid;
  grid-template-columns: 1.25fr 1fr;
  gap: 16px;
  margin-top: 16px;
}
@media (max-width: 960px) { .dash-grid { grid-template-columns: 1fr; } }
.panel {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 16px 18px;
  box-shadow: var(--shadow-sm);
}
.panel h3 {
  margin: 0 0 12px;
  font-size: 14px;
  font-weight: 700;
  color: var(--ink);
  display: flex;
  justify-content: space-between;
  align-items: center;
}
.panel h3 span.hint { font-weight: 400; font-size: 12px; color: var(--ink-faint); }

.bar-row {
  display: grid;
  grid-template-columns: 126px 1fr 78px;
  align-items: center;
  gap: 10px;
  padding: 6px 6px;
  border-radius: var(--radius-sm);
  cursor: pointer;
}
.bar-row:hover { background: var(--bg-subtle); }
.bar-name { font-size: 12.5px; font-weight: 600; color: var(--ink); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
.stacked-bar {
  display: flex;
  height: 14px;
  border-radius: 4px;
  overflow: hidden;
  background: var(--bg-subtle);
}
.seg-A { background: var(--grade-a); }
.seg-B { background: var(--grade-b); }
.seg-C { background: var(--grade-c); }
.seg-D { background: var(--grade-d); }
.bar-meta {
  font-family: var(--font-mono);
  font-size: 11.5px;
  color: var(--ink-muted);
  text-align: right;
  white-space: nowrap;
}

.stat-chip-grid {
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 8px;
}
.stat-chip {
  border: 1px solid var(--border);
  background: var(--surface-2);
  border-radius: var(--radius-sm);
  padding: 9px 11px;
  cursor: pointer;
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 8px;
  transition: border-color 0.12s, background 0.12s;
}
.stat-chip:hover { border-color: var(--accent); background: var(--surface); }
.stat-chip .sc-title { font-size: 12.5px; font-weight: 600; }
.stat-chip .sc-sub { font-size: 11px; color: var(--ink-faint); display: block; }
.stat-chip .sc-val { font-family: var(--font-mono); font-size: 17px; font-weight: 700; color: var(--ink); }

/* Timeline */
.timeline-track {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(112px, 1fr));
  gap: 8px;
  margin-bottom: 14px;
}
.era-node {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius-sm);
  padding: 9px 10px;
  cursor: pointer;
  text-align: left;
  transition: border-color 0.15s, box-shadow 0.15s, transform 0.1s;
  display: flex;
  flex-direction: column;
  gap: 4px;
}
.era-node:hover { border-color: var(--border-strong); transform: translateY(-1px); }
.era-node.active {
  border-color: var(--accent);
  box-shadow: 0 0 0 2px color-mix(in srgb, var(--accent) 22%, transparent);
  background: var(--surface);
}
.era-code {
  font-family: var(--font-mono);
  font-size: 11px;
  font-weight: 700;
  color: var(--accent);
  display: flex;
  justify-content: space-between;
  align-items: center;
}
.era-title-short {
  font-size: 12px;
  font-weight: 600;
  color: var(--ink);
  line-height: 1.3;
  display: -webkit-box;
  -webkit-line-clamp: 2;
  -webkit-box-orient: vertical;
  overflow: hidden;
}
.era-dates { font-size: 10.5px; color: var(--ink-faint); font-family: var(--font-mono); }
.era-mini-bar {
  display: flex;
  height: 5px;
  border-radius: 3px;
  overflow: hidden;
  background: var(--bg-subtle);
  margin-top: auto;
}

.epoch-detail {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 18px 20px;
  box-shadow: var(--shadow-sm);
  margin-bottom: 12px;
}
.epoch-detail-head {
  display: flex;
  justify-content: space-between;
  align-items: flex-start;
  gap: 12px;
  flex-wrap: wrap;
  border-bottom: 1px solid var(--border);
  padding-bottom: 12px;
  margin-bottom: 14px;
}
.epoch-detail-head h3 {
  margin: 0 0 4px;
  font-family: var(--font-serif);
  font-size: 19px;
}
.epoch-meta-row {
  display: flex;
  gap: 8px;
  flex-wrap: wrap;
  font-size: 12px;
  color: var(--ink-muted);
}
.epoch-body-grid {
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 12px;
}
@media (max-width: 780px) { .epoch-body-grid { grid-template-columns: 1fr; } }
.epoch-cell {
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-radius: var(--radius-sm);
  padding: 11px 13px;
}
.epoch-cell h4 {
  margin: 0 0 5px;
  font-size: 12px;
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--ink-faint);
}
.epoch-cell p { margin: 0; font-size: 13px; }
.epoch-cell.gain { border-left: 3px solid var(--grade-a); }
.epoch-cell.loss { border-left: 3px solid var(--grade-d); }
.epoch-cell.turn { border-left: 3px solid var(--accent); }

/* Lenses */
.lens-tabs {
  display: flex;
  gap: 8px;
  flex-wrap: wrap;
  margin-bottom: 14px;
}
.lens-tab {
  border: 1px solid var(--border);
  background: var(--surface);
  color: var(--ink);
  border-radius: var(--radius-sm);
  padding: 8px 14px;
  cursor: pointer;
  font-size: 13px;
  font-weight: 600;
  display: inline-flex;
  align-items: center;
  gap: 8px;
  font-family: var(--font-sans);
}
.lens-tab:hover { border-color: var(--border-strong); }
.lens-tab.active {
  background: var(--accent);
  border-color: var(--accent);
  color: #fff;
}
.lens-tab .cnt {
  font-family: var(--font-mono);
  font-size: 11px;
  padding: 1px 6px;
  border-radius: 999px;
  background: rgba(128, 128, 128, 0.16);
}
.lens-tab.active .cnt { background: rgba(255, 255, 255, 0.24); }
.lens-panel {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 16px 18px;
}
.lens-intro {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  flex-wrap: wrap;
  margin-bottom: 14px;
  padding-bottom: 10px;
  border-bottom: 1px solid var(--border);
}
.lens-cards {
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 10px;
}
@media (max-width: 820px) { .lens-cards { grid-template-columns: 1fr; } }
.lens-mini-card {
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-radius: var(--radius-sm);
  padding: 11px 13px;
  cursor: pointer;
  transition: border-color 0.12s;
}
.lens-mini-card:hover { border-color: var(--accent); }
.lens-mini-card .lm-top {
  display: flex;
  align-items: center;
  gap: 6px;
  flex-wrap: wrap;
  margin-bottom: 5px;
}
.lens-mini-card .lm-title { font-weight: 600; font-size: 13.5px; color: var(--ink); }
.lens-mini-card .lm-text { font-size: 12.5px; color: var(--ink-muted); margin: 4px 0 0; }

/* Badges & Buttons */
.badge {
  display: inline-flex;
  align-items: center;
  padding: 1px 7px;
  border-radius: 4px;
  font-size: 11px;
  font-weight: 700;
  font-family: var(--font-mono);
  line-height: 1.5;
  border: 1px solid transparent;
  white-space: nowrap;
}
.badge-A { color: var(--grade-a); background: var(--grade-a-bg); border-color: var(--grade-a-bd); }
.badge-B { color: var(--grade-b); background: var(--grade-b-bg); border-color: var(--grade-b-bd); }
.badge-C { color: var(--grade-c); background: var(--grade-c-bg); border-color: var(--grade-c-bd); }
.badge-D { color: var(--grade-d); background: var(--grade-d-bg); border-color: var(--grade-d-bd); }
.badge-status-standing { color: var(--grade-d); background: var(--grade-d-bg); border-color: var(--grade-d-bd); font-weight: 600; }
.badge-status-narrowed { color: var(--grade-b); background: var(--grade-b-bg); border-color: var(--grade-b-bd); font-weight: 600; }
.badge-status-resolved { color: var(--grade-a); background: var(--grade-a-bg); border-color: var(--grade-a-bd); font-weight: 600; }
.badge-neutral { color: var(--ink-muted); background: var(--bg-subtle); border-color: var(--border); font-weight: 500; }
.badge-action-keep { color: var(--grade-a); background: var(--grade-a-bg); border-color: var(--grade-a-bd); }
.badge-action-harvest { color: var(--grade-b); background: var(--grade-b-bg); border-color: var(--grade-b-bd); }
.badge-action-archive_ref { color: var(--grade-c); background: var(--grade-c-bg); border-color: var(--grade-c-bd); }
.badge-action-freeze_retire { color: var(--grade-d); background: var(--grade-d-bg); border-color: var(--grade-d-bd); }
.badge-lens { color: var(--accent); background: var(--accent-soft); border-color: color-mix(in srgb, var(--accent) 30%, transparent); font-family: var(--font-sans); font-weight: 600; }

.btn {
  border: 1px solid var(--border-strong);
  background: var(--surface-2);
  color: var(--ink);
  border-radius: var(--radius-sm);
  padding: 5px 11px;
  font-size: 12px;
  font-weight: 500;
  cursor: pointer;
  font-family: var(--font-sans);
  display: inline-flex;
  align-items: center;
  gap: 5px;
}
.btn:hover { border-color: var(--accent); color: var(--accent); }
.btn.primary { background: var(--accent); border-color: var(--accent); color: #fff; }
.btn.primary:hover { filter: brightness(1.08); color: #fff; }
.btn.sm { padding: 3px 8px; font-size: 11.5px; }

/* Explorer Filter Controls */
.explorer-controls {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 15px 16px;
  margin-bottom: 14px;
  box-shadow: var(--shadow-sm);
}
.presets-row {
  display: flex;
  gap: 6px;
  flex-wrap: wrap;
  margin-bottom: 12px;
  padding-bottom: 10px;
  border-bottom: 1px dashed var(--border);
}
.preset-btn {
  border: 1px solid var(--border);
  background: var(--surface-2);
  color: var(--ink-muted);
  border-radius: 999px;
  padding: 4px 11px;
  font-size: 12px;
  cursor: pointer;
  font-family: var(--font-sans);
}
.preset-btn:hover { border-color: var(--accent); color: var(--ink); }
.search-row {
  display: flex;
  gap: 10px;
  flex-wrap: wrap;
  align-items: center;
  margin-bottom: 12px;
}
.search-wrap {
  flex: 1 1 280px;
  position: relative;
}
.search-input {
  width: 100%;
  padding: 8px 34px 8px 12px;
  border-radius: var(--radius-sm);
  border: 1px solid var(--border-strong);
  background: var(--bg);
  color: var(--ink);
  font-size: 13.5px;
  font-family: var(--font-sans);
}
.search-input:focus { outline: none; border-color: var(--accent); box-shadow: 0 0 0 2px color-mix(in srgb, var(--accent) 18%, transparent); }
.search-clear {
  position: absolute;
  right: 8px;
  top: 50%;
  transform: translateY(-50%);
  border: none;
  background: transparent;
  color: var(--ink-faint);
  font-size: 16px;
  cursor: pointer;
  display: none;
}
.search-clear.visible { display: block; }

.toggle-groups {
  display: flex;
  gap: 14px;
  flex-wrap: wrap;
  align-items: center;
  margin-bottom: 12px;
}
.toggle-group {
  display: flex;
  align-items: center;
  gap: 5px;
  flex-wrap: wrap;
}
.toggle-label {
  font-size: 11.5px;
  font-weight: 700;
  color: var(--ink-faint);
  margin-right: 2px;
}
.chip-toggle {
  border: 1px solid var(--border);
  background: var(--surface-2);
  color: var(--ink-muted);
  border-radius: 5px;
  padding: 3px 9px;
  font-size: 12px;
  font-family: var(--font-mono);
  cursor: pointer;
  user-select: none;
}
.chip-toggle:hover { border-color: var(--border-strong); color: var(--ink); }
.chip-toggle.on {
  background: var(--ink);
  color: var(--surface);
  border-color: var(--ink);
  font-weight: 600;
}
.chip-toggle.on.gA { background: var(--grade-a); border-color: var(--grade-a); color: #fff; }
.chip-toggle.on.gB { background: var(--grade-b); border-color: var(--grade-b); color: #fff; }
.chip-toggle.on.gC { background: var(--grade-c); border-color: var(--grade-c); color: #fff; }
.chip-toggle.on.gD { background: var(--grade-d); border-color: var(--grade-d); color: #fff; }

.select-row {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(150px, 1fr));
  gap: 8px;
}
.field-select {
  display: flex;
  flex-direction: column;
  gap: 3px;
}
.field-select label {
  font-size: 11px;
  color: var(--ink-faint);
  font-weight: 600;
}
.field-select select {
  padding: 6px 8px;
  border-radius: var(--radius-sm);
  border: 1px solid var(--border-strong);
  background: var(--bg);
  color: var(--ink);
  font-size: 12.5px;
  font-family: var(--font-sans);
}

.results-toolbar {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 10px;
  flex-wrap: wrap;
  margin-bottom: 10px;
}
.results-count { font-size: 13px; color: var(--ink-muted); }
.results-count strong { color: var(--ink); font-family: var(--font-mono); }

/* Asset Cards */
.asset-list {
  display: flex;
  flex-direction: column;
  gap: 9px;
}
.asset-card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  overflow: hidden;
  transition: border-color 0.12s;
}
.asset-card:hover { border-color: var(--border-strong); }
.asset-card.grade-D { border-left: 3px solid var(--grade-d); }
.asset-card.grade-A { border-left: 3px solid var(--grade-a); }
.asset-card.grade-B { border-left: 3px solid var(--grade-b); }
.asset-card.grade-C { border-left: 3px solid var(--grade-c); }

.asset-summary {
  padding: 12px 15px;
  cursor: pointer;
  display: grid;
  grid-template-columns: 1fr auto;
  gap: 10px;
  align-items: start;
}
.asset-top-tags {
  display: flex;
  gap: 6px;
  flex-wrap: wrap;
  align-items: center;
  margin-bottom: 5px;
}
.asset-title {
  margin: 0;
  font-size: 15px;
  font-weight: 700;
  color: var(--ink);
  line-height: 1.38;
}
.asset-id {
  font-family: var(--font-mono);
  font-size: 11px;
  color: var(--ink-faint);
  margin-left: 6px;
  font-weight: 400;
}
.asset-snippet {
  margin: 5px 0 0;
  font-size: 13px;
  color: var(--ink-muted);
}
.asset-metrics-line {
  margin: 5px 0 0;
  font-family: var(--font-mono);
  font-size: 11.5px;
  color: var(--ink-faint);
}
.chevron {
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--ink-faint);
  padding: 2px 6px;
  border-radius: 4px;
  background: var(--bg-subtle);
}

.asset-body {
  display: none;
  padding: 0 15px 14px;
  border-top: 1px dashed var(--border);
  background: var(--surface-2);
}
.asset-card.open .asset-body { display: block; }
.detail-grid {
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 12px;
  margin-top: 12px;
}
@media (max-width: 780px) { .detail-grid { grid-template-columns: 1fr; } }
.detail-box {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius-sm);
  padding: 10px 12px;
}
.detail-box h4 {
  margin: 0 0 5px;
  font-size: 11.5px;
  color: var(--ink-faint);
  text-transform: uppercase;
  letter-spacing: 0.04em;
}
.detail-box p { margin: 0; font-size: 13px; color: var(--ink); }

.anchor-strip {
  margin-top: 10px;
  padding: 9px 12px;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius-sm);
  display: flex;
  flex-direction: column;
  gap: 7px;
}
.anchor-row {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 8px;
  flex-wrap: wrap;
}
.anchor-code {
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--ink);
  word-break: break-all;
}
.evidence-list {
  display: flex;
  gap: 6px;
  flex-wrap: wrap;
}
.evidence-chip {
  font-family: var(--font-mono);
  font-size: 11px;
  background: var(--bg-subtle);
  border: 1px solid var(--border);
  color: var(--ink-muted);
  padding: 2px 7px;
  border-radius: 4px;
  cursor: pointer;
}
.evidence-chip:hover { border-color: var(--accent); color: var(--ink); }

/* Dense Table View */
.table-wrap {
  overflow-x: auto;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
}
table.dense-table {
  width: 100%;
  border-collapse: collapse;
  font-size: 12.5px;
}
table.dense-table th, table.dense-table td {
  padding: 8px 10px;
  border-bottom: 1px solid var(--border);
  text-align: left;
  vertical-align: top;
}
table.dense-table th {
  background: var(--surface-2);
  font-size: 11.5px;
  color: var(--ink-faint);
  white-space: nowrap;
}
table.dense-table tr:hover td { background: var(--surface-2); }
table.dense-table tr.clickable { cursor: pointer; }

/* Red-card section & Dossiers */
.redcard-grid {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(310px, 1fr));
  gap: 10px;
}
.redcard-item {
  background: var(--grade-d-bg);
  border: 1px solid var(--grade-d-bd);
  border-radius: var(--radius-sm);
  padding: 12px 14px;
  cursor: pointer;
}
.redcard-item:hover { border-color: var(--grade-d); }
.redcard-item h4 { margin: 4px 0; font-size: 14px; color: var(--ink); }
.redcard-item p { margin: 4px 0 0; font-size: 12.5px; color: var(--ink-muted); }

.dossier-grid {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(280px, 1fr));
  gap: 10px;
}
.dossier-card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius-sm);
  padding: 12px 14px;
  display: block;
  color: var(--ink);
  transition: border-color 0.12s;
}
.dossier-card:hover { border-color: var(--accent); text-decoration: none; }
.dossier-card .dc-label { font-size: 12px; font-weight: 700; color: var(--accent); }
.dossier-card .dc-path { font-family: var(--font-mono); font-size: 11.5px; color: var(--ink-faint); margin: 2px 0 5px; word-break: break-all; }
.dossier-card .dc-desc { font-size: 12.5px; color: var(--ink-muted); margin: 0; }

.pagination-bar {
  margin-top: 14px;
  display: flex;
  justify-content: center;
  gap: 10px;
  align-items: center;
}

.toast {
  position: fixed;
  bottom: 20px;
  right: 20px;
  z-index: 90;
  background: var(--ink);
  color: var(--surface);
  padding: 8px 14px;
  border-radius: var(--radius-sm);
  font-size: 12.5px;
  box-shadow: var(--shadow-md);
  opacity: 0;
  transform: translateY(8px);
  pointer-events: none;
  transition: opacity 0.18s, transform 0.18s;
}
.toast.show { opacity: 1; transform: translateY(0); }

footer.page-foot {
  margin-top: 48px;
  padding-top: 16px;
  border-top: 1px solid var(--border);
  font-size: 12px;
  color: var(--ink-faint);
  display: flex;
  justify-content: space-between;
  flex-wrap: wrap;
  gap: 8px;
}
</style>
</head>
<body>

<header class="topbar">
  <div class="topbar-inner">
    <div class="brand">
      <span class="brand-mark">見道 · 全史考古图谱</span>
      <span class="brand-sub">Seeing the Way Archaeological Atlas (2021–2026)</span>
    </div>
    <nav class="nav-links" aria-label="Primary navigation">
      <a href="#dashboard">全景总览</a>
      <a href="#timeline">十期演化</a>
      <a href="#lenses">五重透镜</a>
      <a href="#explorer">全域资产库</a>
      <a href="#redcards">D级红牌</a>
      <a href="#dossiers">档案目录</a>
      <a href="../branches/README.md">分支快照</a>
      <a href="../SALVAGE-INDEX.json">抢救索引</a>
      <button type="button" id="themeToggle" class="theme-btn" title="切换明暗主题">夜间墨色</button>
    </nav>
  </div>
</header>

<main class="container">
  <section id="dashboard" class="block" style="margin-top:0">
    <div class="hero">
      <div class="hero-top">
        <div>
          <h1>全景考古制高点与四级资产估值图谱</h1>
          <p class="hero-lead">
            覆盖 2021-05 前仓库笔记 → <code>archive/v1-final</code> → 2026-12-10 <code>v1.0</code> 切仓 → 2026-12-16 GPT Astra 时代的全量核验资产。
            所有条目按统一四级标尺（<strong>A 真珍珠</strong> / <strong>B 有核有灶</strong> / <strong>C 脚手架</strong> / <strong>D 红牌禁区</strong>）与五重历史透镜建档，支持完全离线检索与一键复制 <code>git show</code> 证据锚点。
          </p>
        </div>
        <div style="display:flex;gap:8px;flex-wrap:wrap;">
          <a class="btn primary" href="#explorer">进入全域资产库</a>
          <a class="btn" href="README.zh.md">阅读全景综述</a>
          <a class="btn" href="FIVE-LENSES.zh.md">阅读五重透镜</a>
        </div>
      </div>
      <div class="meta-pills" id="heroMeta"></div>
    </div>

    <div class="kpi-grid" id="gradeKpis"></div>

    <div class="dash-grid">
      <div class="panel">
        <h3>分板块 A / B / C / D 构成 <span class="hint">点击任意行筛选资产库</span></h3>
        <div id="sectionBars"></div>
      </div>
      <div class="panel">
        <h3>处置动作与资产所在位置 <span class="hint">点击快速筛选</span></h3>
        <div class="stat-chip-grid" id="actionChips"></div>
        <h3 style="margin-top:16px;">位置分布</h3>
        <div class="stat-chip-grid" id="locationChips"></div>
      </div>
    </div>
  </section>

  <section id="timeline" class="block">
    <div class="section-head">
      <div>
        <h2>十期演化时间线与关键转折点</h2>
        <span class="subtitle">点击任意分期查看原问、建成物、转折触发与得失账本；下方细条显示该期资产 A/B/C/D 构成</span>
      </div>
      <button type="button" class="btn sm" id="toggleAllEpochs">展开全部十期对比</button>
    </div>
    <div class="timeline-track" id="timelineTrack"></div>
    <div id="epochDetailWrap"></div>
  </section>

  <section id="lenses" class="block">
    <div class="section-head">
      <div>
        <h2>五重历史透镜精选</h2>
        <span class="subtitle">围绕 Ren 的五个核心追问筛选跨全史最具代表性的条目</span>
      </div>
    </div>
    <div class="lens-tabs" id="lensTabs"></div>
    <div class="lens-panel" id="lensPanel"></div>
  </section>

  <section id="explorer" class="block">
    <div class="section-head">
      <div>
        <h2>全域资产交互浏览器</h2>
        <span class="subtitle">覆盖全部论文、切仓前后 Lean、实验族、子系统/抢救区与 D 级红牌；按 <code>/</code> 聚焦搜索框</span>
      </div>
    </div>

    <div class="explorer-controls">
      <div class="presets-row" id="presetBar">
        <button type="button" class="preset-btn" data-preset="all">全部资产</button>
        <button type="button" class="preset-btn" data-preset="unpacked">已解包可直达 (history/pieces)</button>
        <button type="button" class="preset-btn" data-preset="gradeA">仅看 A 级真珍珠</button>
        <button type="button" class="preset-btn" data-preset="harvest">待定向提炼 (harvest)</button>
        <button type="button" class="preset-btn" data-preset="archiveA">归档真宝 (archive + A)</button>
        <button type="button" class="preset-btn" data-preset="headKeep">现役主干留存 (HEAD + keep)</button>
        <button type="button" class="preset-btn" data-preset="redcard">D 级红牌禁区</button>
        <button type="button" class="preset-btn" data-preset="shadow">方向审查影子目录</button>
      </div>

      <div class="search-row">
        <div class="search-wrap">
          <input type="text" id="searchInput" class="search-input" placeholder="全文检索：标题、ID、定理/论文名、结论、失效模式、位置或 commit 锚点…" autocomplete="off">
          <button type="button" id="searchClear" class="search-clear" title="清空搜索">&times;</button>
        </div>
        <button type="button" class="btn" id="resetFilters">重置筛选</button>
      </div>

      <div class="toggle-groups">
        <div class="toggle-group" id="gradeToggles"><span class="toggle-label">评级</span></div>
        <div class="toggle-group" id="actionToggles"><span class="toggle-label">处置</span></div>
        <div class="toggle-group" id="locToggles"><span class="toggle-label">位置</span></div>
      </div>

      <div class="select-row">
        <div class="field-select">
          <label for="selSection">数据板块</label>
          <select id="selSection"></select>
        </div>
        <div class="field-select">
          <label for="selEra">所属分期</label>
          <select id="selEra"></select>
        </div>
        <div class="field-select">
          <label for="selDomain">所属领域</label>
          <select id="selDomain"></select>
        </div>
        <div class="field-select">
          <label for="selKind">资产类型</label>
          <select id="selKind"></select>
        </div>
        <div class="field-select">
          <label for="selLens">历史透镜</label>
          <select id="selLens"></select>
        </div>
        <div class="field-select">
          <label for="selSort">排序方式</label>
          <select id="selSort">
            <option value="grade_asc">按评级 (A → D)</option>
            <option value="grade_desc">按红牌优先 (D → A)</option>
            <option value="era_asc">按时间正序 (pre-repo → astra)</option>
            <option value="era_desc">按时间倒序 (astra → pre-repo)</option>
            <option value="section">按数据板块分组</option>
            <option value="title">按标题排序</option>
          </select>
        </div>
      </div>
    </div>

    <div class="results-toolbar">
      <div class="results-count" id="resultsCount"></div>
      <div style="display:flex;gap:6px;flex-wrap:wrap;">
        <button type="button" class="btn sm" id="viewCardsBtn">卡片视图</button>
        <button type="button" class="btn sm" id="viewTableBtn">表格视图</button>
        <button type="button" class="btn sm" id="expandAllBtn">展开当前页</button>
        <button type="button" class="btn sm" id="collapseAllBtn">收起全部</button>
      </div>
    </div>

    <div id="explorerOutput"></div>
    <div class="pagination-bar" id="paginationBar"></div>
  </section>

  <section id="redcards" class="block">
    <div class="section-head">
      <div>
        <h2>D 级红牌禁区速查（禁止重踩）</h2>
        <span class="subtitle">汇总全部评级为 D 的过家家、有限玩具循环、已证伪假设与失控目录；点击任意红牌在资产库中展开详情</span>
      </div>
      <a class="btn sm" href="ledgers/dead-ends-and-retractions.zh.md">打开红牌完整台账</a>
    </div>
    <div class="redcard-grid" id="redcardGrid"></div>
  </section>

  <section id="dossiers" class="block">
    <div class="section-head">
      <div>
        <h2>全套考古档案与数据目录</h2>
        <span class="subtitle">所有 Markdown 报告均与 <code>cutover_verify.py</code> 相对链接门禁兼容，可直接本地打开查阅</span>
      </div>
    </div>
    <div class="dossier-grid" id="dossierGrid"></div>
  </section>

  <footer class="page-foot">
    <span>Seeing the Way Historical &amp; Archaeological Atlas · 生成自 <code>history/archaeology/build_atlas.py</code>（纯离线单文件，零外链依赖）</span>
    <span id="footMeta"></span>
  </footer>
</main>

<div id="toast" class="toast" role="status" aria-live="polite"></div>

<script id="atlas-data" type="application/json">__ATLAS_JSON_PAYLOAD__</script>
<script>
(function () {
  "use strict";

  const DATA = JSON.parse(document.getElementById("atlas-data").textContent);
  const ITEMS = DATA.items || [];
  const EPOCHS = DATA.epochs || [];
  const SUMMARY = DATA.summary || {};
  const DOSSIERS = DATA.dossiers || [];

  const GRADE_META = {
    A: { label: "A · 真珍珠", desc: "经源码或实证核验站得住的核心定理、实测、桥接与工具" },
    B: { label: "B · 有核有灶", desc: "确有可提炼真核，但带过度宣称、碎片化或未清债务" },
    C: { label: "C · 阶段脚手架", desc: "已被上位替代的前身构造、过渡脚手架与过程留档" },
    D: { label: "D · 红牌禁区", desc: "过家家、有限玩具微循环、已被证伪或失控繁殖产物" }
  };

  const ACTION_META = {
    keep: { label: "keep · 留存维护", short: "留存" },
    harvest: { label: "harvest · 定向提炼", short: "提炼" },
    archive_ref: { label: "archive_ref · 归档备查", short: "备查" },
    freeze_retire: { label: "freeze_retire · 冻结退场", short: "冻结" }
  };

  const SECTION_META = {
    papers: "49 篇论文",
    lean_pre_v1: "切仓前 Lean",
    lean_post_v1: "切仓后 Lean",
    experiments: "实验族",
    subsystems: "子系统与抢救",
    dead_ends: "红牌死胡同",
    lean_retired: "退场归档 Lean"
  };

  const ERA_ORDER = ["pre-repo", "E1", "E2", "E3", "E4", "E5", "E6", "cutover", "post-v1-early", "astra-era", "post-cutover"];
  const ERA_LABELS = {
    "pre-repo": "前仓库 (2021–2026-08)",
    "E1": "E1 · 初期探索",
    "E2": "E2 · 纯核奠基",
    "E3": "E3 · 双界觉醒",
    "E4": "E4 · 开放统一",
    "E5": "E5 · 审计与暂歇",
    "E6": "E6 · 高速冲刺",
    "cutover": "v1.0 切仓",
    "post-v1-early": "切仓后冲刺",
    "astra-era": "Astra 时代",
    "post-cutover": "切仓后近况"
  };

  const DOMAIN_LABELS = {
    "alignment": "对齐 (alignment)",
    "foundation": "哲学与总纲 (foundation)",
    "formal-core": "形式化核心 (formal-core)",
    "learning-ml": "学习与机器学习 (learning-ml)",
    "physics-quantum": "量子物理 (physics-quantum)",
    "physics-spacetime": "时空与引力 (physics-spacetime)",
    "biology-ecology": "生物与生态 (biology-ecology)",
    "cognition-affect": "认知与情感 (cognition-affect)",
    "language-wen": "《文》语言 (language-wen)",
    "mirror-runtime": "Mirror 运行时 (mirror-runtime)",
    "methodology": "方法论 (methodology)",
    "meta-process": "元过程与治理 (meta-process)"
  };

  const KIND_LABELS = {
    "paper": "论文 (paper)",
    "lean-pkg": "Lean 包 (lean-pkg)",
    "lean-module": "Lean 模块 (lean-module)",
    "shadow-dir": "影子目录 (shadow-dir)",
    "experiment": "实验族 (experiment)",
    "subsystem": "子系统 (subsystem)",
    "salvage": "抢救/分支 (salvage)",
    "dead-end": "红牌死胡同 (dead-end)"
  };

  const LENS_META = {
    truth: {
      name: "真知 / 道理",
      question: "全史中哪些核心道理、数学边界与定理经得起前提审查和反例考验？"
    },
    farthest: {
      name: "走到最远",
      question: "在数学形式化、物理/ML、真实 GPU/生物/硬件实证或工程上，我们真正走到了多远？"
    },
    connection: {
      name: "真正连接",
      question: "哪些跨领域或跨层连接（数学↔语言↔运行时）是承重的，而非表面贴标签？"
    },
    wisdom: {
      name: "系统智慧",
      question: "从反复试错与切仓震荡中沉淀出哪些可迁移的方法论、边界意识与治理智慧？"
    },
    dynamics: {
      name: "搞清动态",
      question: "哪些真实或形式动力学机制（何处失衡、谁付代价、何时不可逆）被真正搞清或证伪？"
    }
  };

  const LOC_LABELS = {
    "HEAD": "HEAD (现役主干)",
    "archive/v1-final": "archive/v1-final",
    "refs/salvage": "refs/salvage",
    "branch": "branch / 工作树",
    "other": "其他位置"
  };

  const state = {
    query: "",
    grades: new Set(),
    actions: new Set(),
    locations: new Set(),
    section: "",
    era: "",
    domain: "",
    kind: "",
    lens: "",
    onlyUnpacked: false,
    sort: "grade_asc",
    view: "cards",
    pageSize: 60,
    visibleCount: 60,
    openIds: new Set(),
    activeEpochIdx: Math.max(0, EPOCHS.length - 1),
    showAllEpochs: false,
    activeLens: "truth"
  };

  function esc(val) {
    return String(val == null ? "" : val)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function pct(part, total) {
    if (!total) return "0%";
    return Math.round((part * 1000) / total) / 10 + "%";
  }

  function formatListish(val) {
    if (Array.isArray(val)) return val.join(" · ");
    if (val && typeof val === "object") {
      return Object.entries(val).map(function (kv) { return kv[0] + ":" + kv[1]; }).join(" / ");
    }
    return String(val == null ? "" : val);
  }

  let toastTimer = null;
  function showToast(msg) {
    const el = document.getElementById("toast");
    el.textContent = msg;
    el.classList.add("show");
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { el.classList.remove("show"); }, 1900);
  }

  function copyText(text, label) {
    if (!text) return;
    function fallback() {
      const ta = document.createElement("textarea");
      ta.value = text;
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      try {
        document.execCommand("copy");
        showToast("已复制" + (label ? "：" + label : ""));
      } catch (_e) {
        showToast("复制失败，请手动选中复制");
      }
      document.body.removeChild(ta);
    }
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(function () {
        showToast("已复制" + (label ? "：" + label : ""));
      }).catch(fallback);
    } else {
      fallback();
    }
  }

  // Theme initialization
  (function initTheme() {
    const btn = document.getElementById("themeToggle");
    let saved = "light";
    try { saved = localStorage.getItem("dao_atlas_theme") || "light"; } catch (_e) {}
    function apply(theme) {
      document.documentElement.setAttribute("data-theme", theme);
      btn.textContent = theme === "dark" ? "宣纸日间" : "夜间墨色";
      try { localStorage.setItem("dao_atlas_theme", theme); } catch (_e) {}
    }
    apply(saved);
    btn.addEventListener("click", function () {
      const cur = document.documentElement.getAttribute("data-theme") || "light";
      apply(cur === "dark" ? "light" : "dark");
    });
  })();

  function jumpToExplorer() {
    document.getElementById("explorer").scrollIntoView({ behavior: "smooth", block: "start" });
  }

  function resetAllFilters() {
    state.query = "";
    state.grades.clear();
    state.actions.clear();
    state.locations.clear();
    state.section = "";
    state.era = "";
    state.domain = "";
    state.kind = "";
    state.lens = "";
    state.onlyUnpacked = false;
    state.visibleCount = state.pageSize;
    syncFilterControls();
    renderExplorer();
  }

  // Render Dashboard
  function renderDashboard() {
    const total = SUMMARY.total_items || ITEMS.length;
    const byGrade = SUMMARY.by_grade || {};
    const byAction = SUMMARY.by_action || {};
    const byLoc = SUMMARY.by_location_bucket || {};
    const gradeBySec = SUMMARY.grade_by_section || {};

    document.getElementById("heroMeta").innerHTML =
      '<span class="meta-pill">快照提交 <strong>' + esc(DATA.snapshot_commit || "N/A") + "</strong></span>" +
      '<span class="meta-pill">生成日期 <strong>' + esc(DATA.generated_at || "N/A") + "</strong></span>" +
      (DATA.status_as_of ? '<span class="meta-pill">红牌状态刷新于 <strong>' + esc(DATA.status_as_of) + "</strong></span>" : "") +
      '<span class="meta-pill">核验资产条目 <strong>' + esc(total) + "</strong></span>" +
      '<span class="meta-pill">已解包组件 <strong>' + esc(SUMMARY.in_history_pieces || 0) + "</strong></span>" +
      '<span class="meta-pill">历史分期 <strong>' + esc(EPOCHS.length) + "</strong></span>" +
      '<span class="meta-pill">可核验档案 <strong>' + esc(DOSSIERS.length) + "</strong></span>";

    document.getElementById("footMeta").textContent =
      "Snapshot " + (DATA.snapshot_commit || "") + " · " + total + " items · " + EPOCHS.length + " epochs";

    const kpiHtml = ["A", "B", "C", "D"].map(function (g) {
      const count = byGrade[g] || 0;
      const w = total ? Math.round((count * 100) / total) : 0;
      return (
        '<button type="button" class="kpi-card g' + g + '" data-kpi-grade="' + g + '">' +
          '<div class="kpi-head"><span class="kpi-label">' + esc(GRADE_META[g].label) + '</span>' +
          '<span class="kpi-pct">' + esc(pct(count, total)) + "</span></div>" +
          '<div class="kpi-num">' + esc(count) + "</div>" +
          '<p class="kpi-desc">' + esc(GRADE_META[g].desc) + "</p>" +
          '<div class="kpi-bar-track"><div class="kpi-bar-fill" style="width:' + w + '%"></div></div>' +
        "</button>"
      );
    }).join("");
    document.getElementById("gradeKpis").innerHTML = kpiHtml;

    document.querySelectorAll("[data-kpi-grade]").forEach(function (el) {
      el.addEventListener("click", function () {
        resetAllFilters();
        state.grades.add(el.getAttribute("data-kpi-grade"));
        syncFilterControls();
        renderExplorer();
        jumpToExplorer();
      });
    });

    // Section stacked bars
    const secKeys = Object.keys(SECTION_META);
    const maxSec = Math.max(1, ...secKeys.map(function (k) {
      const m = gradeBySec[k] || {};
      return (m.A || 0) + (m.B || 0) + (m.C || 0) + (m.D || 0);
    }));
    document.getElementById("sectionBars").innerHTML = secKeys.map(function (sec) {
      const m = gradeBySec[sec] || { A: 0, B: 0, C: 0, D: 0 };
      const sum = (m.A || 0) + (m.B || 0) + (m.C || 0) + (m.D || 0);
      const scale = Math.max(4, Math.round((sum * 100) / maxSec));
      const segs = sum ? ["A", "B", "C", "D"].map(function (g) {
        if (!m[g]) return "";
        const sw = (m[g] * 100) / sum;
        return '<div class="seg-' + g + '" style="width:' + sw + '%" title="' + g + ': ' + m[g] + '"></div>';
      }).join("") : "";
      return (
        '<div class="bar-row" data-bar-section="' + esc(sec) + '">' +
          '<span class="bar-name">' + esc(SECTION_META[sec]) + "</span>" +
          '<div class="stacked-bar" style="width:' + scale + '%">' + segs + "</div>" +
          '<span class="bar-meta">' + esc(sum) + " (A:" + esc(m.A || 0) + ")</span>" +
        "</div>"
      );
    }).join("");

    document.querySelectorAll("[data-bar-section]").forEach(function (el) {
      el.addEventListener("click", function () {
        resetAllFilters();
        state.section = el.getAttribute("data-bar-section");
        syncFilterControls();
        renderExplorer();
        jumpToExplorer();
      });
    });

    // Action chips
    document.getElementById("actionChips").innerHTML = Object.keys(ACTION_META).map(function (act) {
      return (
        '<button type="button" class="stat-chip" data-chip-action="' + esc(act) + '">' +
          '<div><span class="sc-title">' + esc(ACTION_META[act].short) + '</span><span class="sc-sub">' + esc(act) + "</span></div>" +
          '<span class="sc-val">' + esc(byAction[act] || 0) + "</span>" +
        "</button>"
      );
    }).join("");

    document.querySelectorAll("[data-chip-action]").forEach(function (el) {
      el.addEventListener("click", function () {
        resetAllFilters();
        state.actions.add(el.getAttribute("data-chip-action"));
        syncFilterControls();
        renderExplorer();
        jumpToExplorer();
      });
    });

    // Location chips
    const locOrder = ["HEAD", "archive/v1-final", "refs/salvage", "branch"];
    if (byLoc.other) locOrder.push("other");
    document.getElementById("locationChips").innerHTML = locOrder.map(function (lb) {
      return (
        '<button type="button" class="stat-chip" data-chip-loc="' + esc(lb) + '">' +
          '<div><span class="sc-title">' + esc(lb) + '</span><span class="sc-sub">' + esc(LOC_LABELS[lb] || lb) + "</span></div>" +
          '<span class="sc-val">' + esc(byLoc[lb] || 0) + "</span>" +
        "</button>"
      );
    }).join("");

    document.querySelectorAll("[data-chip-loc]").forEach(function (el) {
      el.addEventListener("click", function () {
        resetAllFilters();
        state.locations.add(el.getAttribute("data-chip-loc"));
        syncFilterControls();
        renderExplorer();
        jumpToExplorer();
      });
    });
  }

  // Render Timeline
  function buildEpochCardHtml(ep) {
    const ek = ep.era_key || ep.id || ep.code;
    const gMap = (SUMMARY.grade_by_era || {})[ek] || { A: 0, B: 0, C: 0, D: 0 };
    const epItemCount = (gMap.A || 0) + (gMap.B || 0) + (gMap.C || 0) + (gMap.D || 0);
    return (
      '<article class="epoch-detail">' +
        '<div class="epoch-detail-head">' +
          '<div>' +
            '<h3><span class="badge badge-neutral" style="margin-right:8px">' + esc(ep.code) + "</span>" + esc(ep.title) + "</h3>" +
            '<div class="epoch-meta-row">' +
              "<span>时间：<code>" + esc(ep.date_range) + "</code></span>" +
              "<span>提交：<code>" + esc(ep.commits_fp) + "</code> (first-parent) / <code>" + esc(ep.commits_all) + "</code> (all)</span>" +
              "<span>主导模型：" + esc(formatListish(ep.dominant_models)) + "</span>" +
            "</div>" +
            '<div class="epoch-meta-row" style="margin-top:4px">' +
              "<span>关键标签/提交：<code>" + esc(formatListish(ep.key_tags_commits)) + "</code></span>" +
              "<span>评级分布：" + esc(formatListish(ep.grade_mix)) + "</span>" +
            "</div>" +
          "</div>" +
          '<div style="display:flex;gap:6px;flex-wrap:wrap;">' +
            '<button type="button" class="btn sm primary" data-filter-era="' + esc(ek) + '">在资产库筛选此时期 (' + esc(epItemCount) + ")</button>" +
            '<a class="btn sm" href="' + esc(ep.dossier_path) + '">阅读分期档案</a>' +
          "</div>" +
        "</div>" +
        '<div class="epoch-body-grid">' +
          '<div class="epoch-cell"><h4>当初原问</h4><p>' + esc(ep.original_question) + "</p></div>" +
          '<div class="epoch-cell"><h4>实际构建与产出</h4><p>' + esc(ep.what_was_built) + "</p></div>" +
          '<div class="epoch-cell turn" style="grid-column:1 / -1"><h4>转折触发点</h4><p>' + esc(ep.turning_point_trigger) + "</p></div>" +
          '<div class="epoch-cell gain"><h4>真正获得</h4><p>' + esc(ep.gained) + "</p></div>" +
          '<div class="epoch-cell loss"><h4>遗留债务或失落</h4><p>' + esc(ep.lost_or_debt) + "</p></div>" +
        "</div>" +
      "</article>"
    );
  }

  function renderTimeline() {
    const gradeByEra = SUMMARY.grade_by_era || {};
    document.getElementById("timelineTrack").innerHTML = EPOCHS.map(function (ep, idx) {
      const ek = ep.era_key || ep.id || ep.code;
      const m = gradeByEra[ek] || { A: 0, B: 0, C: 0, D: 0 };
      const sum = (m.A || 0) + (m.B || 0) + (m.C || 0) + (m.D || 0);
      const segs = sum ? ["A", "B", "C", "D"].map(function (g) {
        if (!m[g]) return "";
        return '<div class="seg-' + g + '" style="width:' + ((m[g] * 100) / sum) + '%"></div>';
      }).join("") : "";
      const activeClass = !state.showAllEpochs && idx === state.activeEpochIdx ? " active" : "";
      return (
        '<button type="button" class="era-node' + activeClass + '" data-era-idx="' + idx + '">' +
          '<div class="era-code"><span>' + esc(ep.code) + '</span><span>' + esc(sum) + "项</span></div>" +
          '<div class="era-title-short">' + esc(ep.title) + "</div>" +
          '<div class="era-dates">' + esc(ep.date_range) + "</div>" +
          '<div class="era-mini-bar" title="A:' + (m.A || 0) + " B:" + (m.B || 0) + " C:" + (m.C || 0) + " D:" + (m.D || 0) + '">' + segs + "</div>" +
        "</button>"
      );
    }).join("");

    document.querySelectorAll("[data-era-idx]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.activeEpochIdx = Number(btn.getAttribute("data-era-idx"));
        state.showAllEpochs = false;
        document.getElementById("toggleAllEpochs").textContent = "展开全部十期对比";
        renderTimeline();
      });
    });

    const wrap = document.getElementById("epochDetailWrap");
    if (!EPOCHS.length) {
      wrap.innerHTML = '<div class="panel">暂无分期数据。</div>';
      return;
    }
    if (state.showAllEpochs) {
      wrap.innerHTML = EPOCHS.map(buildEpochCardHtml).join("");
    } else {
      wrap.innerHTML = buildEpochCardHtml(EPOCHS[state.activeEpochIdx] || EPOCHS[0]);
    }

    wrap.querySelectorAll("[data-filter-era]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        resetAllFilters();
        state.era = btn.getAttribute("data-filter-era");
        syncFilterControls();
        renderExplorer();
        jumpToExplorer();
      });
    });
  }

  document.getElementById("toggleAllEpochs").addEventListener("click", function () {
    state.showAllEpochs = !state.showAllEpochs;
    this.textContent = state.showAllEpochs ? "收起为单期聚焦" : "展开全部十期对比";
    renderTimeline();
  });

  // Render Five Lenses
  function renderLenses() {
    const byLens = SUMMARY.by_lens || {};
    document.getElementById("lensTabs").innerHTML = Object.keys(LENS_META).map(function (lk) {
      const cls = lk === state.activeLens ? "lens-tab active" : "lens-tab";
      return (
        '<button type="button" class="' + cls + '" data-lens-tab="' + esc(lk) + '">' +
          "<span>" + esc(LENS_META[lk].name) + "</span>" +
          '<span class="cnt">' + esc(byLens[lk] || 0) + "</span>" +
        "</button>"
      );
    }).join("");

    document.querySelectorAll("[data-lens-tab]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.activeLens = btn.getAttribute("data-lens-tab");
        renderLenses();
      });
    });

    const lk = state.activeLens;
    const matched = ITEMS.filter(function (it) {
      return Array.isArray(it.lenses) && it.lenses.indexOf(lk) !== -1;
    }).sort(function (a, b) {
      return a.grade.localeCompare(b.grade) || ERA_ORDER.indexOf(a.era) - ERA_ORDER.indexOf(b.era);
    });

    const gCounts = { A: 0, B: 0, C: 0, D: 0 };
    matched.forEach(function (it) { if (gCounts[it.grade] != null) gCounts[it.grade]++; });
    const topItems = matched.slice(0, 8);

    const cardsHtml = topItems.length ? topItems.map(function (it) {
      return (
        '<div class="lens-mini-card" data-jump-id="' + esc(it.id) + '">' +
          '<div class="lm-top">' +
            '<span class="badge badge-' + esc(it.grade) + '">' + esc(it.grade) + "</span>" +
            '<span class="badge badge-action-' + esc(it.action) + '">' + esc(it.action) + "</span>" +
            '<span class="badge badge-neutral">' + esc(it.era) + "</span>" +
            '<span class="badge badge-neutral">' + esc(SECTION_META[it.source_section] || it.source_section) + "</span>" +
          "</div>" +
          '<div class="lm-title">' + esc(it.title) + "</div>" +
          '<p class="lm-text">' + esc(it.value_verdict) + "</p>" +
        "</div>"
      );
    }).join("") : '<p style="color:var(--ink-faint)">当前无标记此透镜的条目。</p>';

    document.getElementById("lensPanel").innerHTML =
      '<div class="lens-intro">' +
        '<div><strong>' + esc(LENS_META[lk].name) + "</strong>：" + esc(LENS_META[lk].question) +
        '<div style="margin-top:6px;display:flex;gap:6px;flex-wrap:wrap">' +
          '<span class="badge badge-A">A: ' + gCounts.A + "</span>" +
          '<span class="badge badge-B">B: ' + gCounts.B + "</span>" +
          '<span class="badge badge-C">C: ' + gCounts.C + "</span>" +
          '<span class="badge badge-D">D: ' + gCounts.D + "</span>" +
        "</div></div>" +
        '<button type="button" class="btn primary sm" id="filterByActiveLens">在资产库查看全部 (' + esc(matched.length) + ")</button>" +
      "</div>" +
      '<div class="lens-cards">' + cardsHtml + "</div>";

    document.getElementById("filterByActiveLens").addEventListener("click", function () {
      resetAllFilters();
      state.lens = lk;
      syncFilterControls();
      renderExplorer();
      jumpToExplorer();
    });

    document.querySelectorAll("#lensPanel [data-jump-id]").forEach(function (el) {
      el.addEventListener("click", function () {
        focusSingleItem(el.getAttribute("data-jump-id"));
      });
    });
  }

  function focusSingleItem(itemId) {
    resetAllFilters();
    state.query = itemId;
    state.openIds.add(itemId);
    state.view = "cards";
    syncFilterControls();
    renderExplorer();
    jumpToExplorer();
  }

  // Initialize Filter Controls
  function populateSelect(id, entries, defaultLabel) {
    const sel = document.getElementById(id);
    sel.innerHTML = '<option value="">' + esc(defaultLabel) + "</option>" + entries.map(function (e) {
      return '<option value="' + esc(e[0]) + '">' + esc(e[1]) + "</option>";
    }).join("");
  }

  function initExplorerControls() {
    const gradeWrap = document.getElementById("gradeToggles");
    ["A", "B", "C", "D"].forEach(function (g) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "chip-toggle g" + g;
      btn.setAttribute("data-toggle-grade", g);
      btn.textContent = g + " (" + ((SUMMARY.by_grade || {})[g] || 0) + ")";
      btn.addEventListener("click", function () {
        if (state.grades.has(g)) state.grades.delete(g); else state.grades.add(g);
        state.visibleCount = state.pageSize;
        syncFilterControls();
        renderExplorer();
      });
      gradeWrap.appendChild(btn);
    });

    const actWrap = document.getElementById("actionToggles");
    Object.keys(ACTION_META).forEach(function (a) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "chip-toggle";
      btn.setAttribute("data-toggle-action", a);
      btn.textContent = a;
      btn.addEventListener("click", function () {
        if (state.actions.has(a)) state.actions.delete(a); else state.actions.add(a);
        state.visibleCount = state.pageSize;
        syncFilterControls();
        renderExplorer();
      });
      actWrap.appendChild(btn);
    });

    const locWrap = document.getElementById("locToggles");
    ["HEAD", "archive/v1-final", "refs/salvage", "branch"].forEach(function (loc) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "chip-toggle";
      btn.setAttribute("data-toggle-loc", loc);
      btn.textContent = loc;
      btn.addEventListener("click", function () {
        if (state.locations.has(loc)) state.locations.delete(loc); else state.locations.add(loc);
        state.visibleCount = state.pageSize;
        syncFilterControls();
        renderExplorer();
      });
      locWrap.appendChild(btn);
    });

    populateSelect("selSection", Object.keys(SECTION_META).map(function (k) {
      return [k, SECTION_META[k] + " (" + ((SUMMARY.by_section || {})[k] || 0) + ")"];
    }), "全部板块");
    populateSelect("selEra", ERA_ORDER.map(function (k) {
      return [k, (ERA_LABELS[k] || k) + " (" + ((SUMMARY.by_era || {})[k] || 0) + ")"];
    }), "全部分期");
    populateSelect("selDomain", Object.keys(DOMAIN_LABELS).map(function (k) {
      return [k, DOMAIN_LABELS[k] + " (" + ((SUMMARY.by_domain || {})[k] || 0) + ")"];
    }), "全部领域");
    populateSelect("selKind", Object.keys(KIND_LABELS).map(function (k) {
      return [k, KIND_LABELS[k] + " (" + ((SUMMARY.by_kind || {})[k] || 0) + ")"];
    }), "全部类型");
    populateSelect("selLens", Object.keys(LENS_META).map(function (k) {
      return [k, LENS_META[k].name + " (" + ((SUMMARY.by_lens || {})[k] || 0) + ")"];
    }).concat([["__none__", "无透镜标签"]]), "全部透镜");

    const searchInput = document.getElementById("searchInput");
    const searchClear = document.getElementById("searchClear");
    searchInput.addEventListener("input", function () {
      state.query = searchInput.value;
      state.visibleCount = state.pageSize;
      searchClear.classList.toggle("visible", !!state.query);
      renderExplorer();
    });
    searchClear.addEventListener("click", function () {
      state.query = "";
      searchInput.value = "";
      searchClear.classList.remove("visible");
      renderExplorer();
      searchInput.focus();
    });

    document.addEventListener("keydown", function (ev) {
      if (ev.key === "/" && document.activeElement.tagName !== "INPUT" && document.activeElement.tagName !== "SELECT") {
        ev.preventDefault();
        searchInput.focus();
        searchInput.select();
      }
    });

    ["selSection", "selEra", "selDomain", "selKind", "selLens", "selSort"].forEach(function (sid) {
      document.getElementById(sid).addEventListener("change", function () {
        if (sid === "selSection") state.section = this.value;
        if (sid === "selEra") state.era = this.value;
        if (sid === "selDomain") state.domain = this.value;
        if (sid === "selKind") state.kind = this.value;
        if (sid === "selLens") state.lens = this.value;
        if (sid === "selSort") state.sort = this.value;
        state.visibleCount = state.pageSize;
        renderExplorer();
      });
    });

    document.getElementById("resetFilters").addEventListener("click", resetAllFilters);

    document.querySelectorAll("[data-preset]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        const p = btn.getAttribute("data-preset");
        resetAllFilters();
        if (p === "unpacked") state.onlyUnpacked = true;
        if (p === "gradeA") state.grades.add("A");
        if (p === "harvest") state.actions.add("harvest");
        if (p === "archiveA") { state.grades.add("A"); state.locations.add("archive/v1-final"); }
        if (p === "headKeep") { state.locations.add("HEAD"); state.actions.add("keep"); }
        if (p === "redcard") state.grades.add("D");
        if (p === "shadow") state.kind = "shadow-dir";
        syncFilterControls();
        renderExplorer();
      });
    });

    document.getElementById("viewCardsBtn").addEventListener("click", function () {
      state.view = "cards";
      syncFilterControls();
      renderExplorer();
    });
    document.getElementById("viewTableBtn").addEventListener("click", function () {
      state.view = "table";
      syncFilterControls();
      renderExplorer();
    });
    document.getElementById("expandAllBtn").addEventListener("click", function () {
      const filtered = getFilteredItems().slice(0, state.visibleCount);
      filtered.forEach(function (it) { state.openIds.add(it.id); });
      state.view = "cards";
      syncFilterControls();
      renderExplorer();
    });
    document.getElementById("collapseAllBtn").addEventListener("click", function () {
      state.openIds.clear();
      renderExplorer();
    });
  }

  function syncFilterControls() {
    document.getElementById("searchInput").value = state.query;
    document.getElementById("searchClear").classList.toggle("visible", !!state.query);
    document.getElementById("selSection").value = state.section;
    document.getElementById("selEra").value = state.era;
    document.getElementById("selDomain").value = state.domain;
    document.getElementById("selKind").value = state.kind;
    document.getElementById("selLens").value = state.lens;
    document.getElementById("selSort").value = state.sort;

    document.querySelectorAll("[data-toggle-grade]").forEach(function (b) {
      b.classList.toggle("on", state.grades.has(b.getAttribute("data-toggle-grade")));
    });
    document.querySelectorAll("[data-toggle-action]").forEach(function (b) {
      b.classList.toggle("on", state.actions.has(b.getAttribute("data-toggle-action")));
    });
    document.querySelectorAll("[data-toggle-loc]").forEach(function (b) {
      b.classList.toggle("on", state.locations.has(b.getAttribute("data-toggle-loc")));
    });
    document.getElementById("viewCardsBtn").classList.toggle("primary", state.view === "cards");
    document.getElementById("viewTableBtn").classList.toggle("primary", state.view === "table");
  }

  // Precompute lowercase search blob per item
  ITEMS.forEach(function (it) {
    const logBlob = (it.log || []).map(function (e) {
      return [e.kind || "", e.commit || "", e.ref || "", e.note || "", e.residual_defect || ""].join(" ");
    }).join(" ");
    it._haystack = [
      it.id, it.title, it.era, it.date, it.domain, it.kind, it.grade, it.action,
      it.location, it.history_path || "", (it.related_paths || []).join(" "), it.status || "", it.resolved_by || "", it.status_detail || "", it.revision_note || "", it.failure_class || "", (it.rules || []).join(" "), logBlob, it.metrics, it.what_it_did, it.value_verdict,
      (it.lenses || []).join(" "),
      (it.evidence || []).join(" "),
      it.source_section
    ].join(" ").toLowerCase();
  });

  function getFilteredItems() {
    const terms = state.query.trim().toLowerCase().split(/\s+/).filter(Boolean);
    const out = ITEMS.filter(function (it) {
      if (state.onlyUnpacked && !it.history_path) return false;
      if (state.grades.size && !state.grades.has(it.grade)) return false;
      if (state.actions.size && !state.actions.has(it.action)) return false;
      if (state.locations.size && !state.locations.has(it.location_bucket)) return false;
      if (state.section && it.source_section !== state.section) return false;
      if (state.era && it.era !== state.era) return false;
      if (state.domain && it.domain !== state.domain) return false;
      if (state.kind && it.kind !== state.kind) return false;
      if (state.lens === "__none__") {
        if (it.lenses && it.lenses.length > 0) return false;
      } else if (state.lens) {
        if (!it.lenses || it.lenses.indexOf(state.lens) === -1) return false;
      }
      for (let i = 0; i < terms.length; i++) {
        if (it._haystack.indexOf(terms[i]) === -1) return false;
      }
      return true;
    });

    out.sort(function (a, b) {
      if (state.sort === "grade_asc") {
        return a.grade.localeCompare(b.grade) || ERA_ORDER.indexOf(a.era) - ERA_ORDER.indexOf(b.era) || a.id.localeCompare(b.id);
      }
      if (state.sort === "grade_desc") {
        return b.grade.localeCompare(a.grade) || ERA_ORDER.indexOf(b.era) - ERA_ORDER.indexOf(a.era) || a.id.localeCompare(b.id);
      }
      if (state.sort === "era_asc") {
        return ERA_ORDER.indexOf(a.era) - ERA_ORDER.indexOf(b.era) || a.grade.localeCompare(b.grade) || a.id.localeCompare(b.id);
      }
      if (state.sort === "era_desc") {
        return ERA_ORDER.indexOf(b.era) - ERA_ORDER.indexOf(a.era) || a.grade.localeCompare(b.grade) || a.id.localeCompare(b.id);
      }
      if (state.sort === "section") {
        return a.source_section.localeCompare(b.source_section) || a.grade.localeCompare(b.grade) || a.id.localeCompare(b.id);
      }
      return a.title.localeCompare(b.title);
    });
    return out;
  }

  function getKeyLogs(it) {
    return (it.log || []).filter(function (e) {
      return e && (e.kind === "correction" || e.kind === "counterevidence");
    });
  }

  function renderVerdictWithOverlay(it) {
    const keyLogs = getKeyLogs(it);
    if (!keyLogs.length) {
      return esc(it.value_verdict);
    }
    const overlayHtml = keyLogs.map(function (e) {
      const label = e.kind === "counterevidence" ? "反证" : "勘误";
      return "<div><strong>[" + label + " @ " + esc(e.commit || "") + "]</strong> " +
        esc(e.note || "") + (e.residual_defect ? "（残留缺陷：" + esc(e.residual_defect) + "）" : "") + "</div>";
    }).join("");
    return overlayHtml + '<div style="margin-top:4px;color:var(--ink-muted)"><strong>[历史原判]</strong> ' + esc(it.value_verdict) + "</div>";
  }

  function renderAssetCard(it) {
    const isOpen = state.openIds.has(it.id);
    const lensBadges = (it.lenses || []).map(function (lv) {
      return '<span class="badge badge-lens">' + esc((LENS_META[lv] || {}).name || lv) + "</span>";
    }).join("");
    const evChips = (it.evidence || []).map(function (ev) {
      return '<button type="button" class="evidence-chip" data-copy="' + esc(ev) + '" title="点击复制证据锚点">' + esc(ev) + "</button>";
    }).join("");

    let historyRow = "";
    let unpackedBadge = "";
    if (it.history_path) {
      const relHref = it.history_path.indexOf("history/") === 0
        ? "../" + it.history_path.slice("history/".length)
        : "../../" + it.history_path;
      unpackedBadge = '<span class="badge badge-A">已解包</span>';
      historyRow =
        '<div class="anchor-row">' +
          '<span class="anchor-code"><strong>已解包组件：</strong><a href="' + esc(relHref) + '"><code>' + esc(it.history_path) + "</code></a></span>" +
          '<button type="button" class="btn sm" data-copy="' + esc(it.history_path) + '">复制路径</button>' +
        "</div>";
    }

    let statusBadge = "";
    let statusRow = "";
    if (it.status) {
      const stText = it.status === "resolved"
        ? "RESOLVED" + (it.resolved_by ? " by " + it.resolved_by : "")
        : it.status === "narrowed"
          ? "NARROWED: " + (it.status_detail || "") + (it.resolved_by ? " · by " + it.resolved_by : "")
          : "STANDING";
      statusBadge = '<span class="badge badge-status-' + esc(it.status) + '">' + esc(stText) + "</span>";
      if (it.status_note || it.status_as_of) {
        statusRow =
          '<div class="anchor-row"><span class="anchor-code"><strong>状态说明' +
          (it.status_as_of ? "（刷新于 " + esc(it.status_as_of) + "）" : "") + "：</strong>" + esc(it.status_note || "") + "</span></div>";
      }
      if (it.log && it.log.length) {
        const keyLogs = it.log.filter(function (e) { return e.kind === "correction" || e.kind === "counterevidence"; });
        const shown = keyLogs.length ? keyLogs : [it.log[it.log.length - 1]];
        shown.forEach(function (e) {
          statusRow +=
            '<div class="anchor-row"><span class="anchor-code"><strong>[' + esc(e.kind) + " @ " + esc(e.commit) + "]：</strong>" +
            esc(e.note || "") + (e.residual_defect ? "（残留缺陷：" + esc(e.residual_defect) + "）" : "") + "</span></div>";
        });
      }
    }
    let revisionRow = "";
    if (it.revision_note) {
      revisionRow = '<div class="anchor-row"><span class="anchor-code"><strong>' + esc(it.revision_note) + "</strong></span></div>";
    }
    let relatedRow = "";
    (it.related_paths || []).forEach(function (rp) {
      const rel = rp.indexOf("history/") === 0 ? "../" + rp.slice("history/".length) : "../../" + rp;
      relatedRow +=
        '<div class="anchor-row"><span class="anchor-code"><strong>相关解包/快照：</strong><a href="' + esc(rel) + '"><code>' + esc(rp) + "</code></a></span>" +
        '<button type="button" class="btn sm" data-copy="' + esc(rp) + '">复制路径</button></div>';
    });

    let gitRow = "";
    if (it.git_command) {
      gitRow =
        '<div class="anchor-row">' +
          '<span class="anchor-code"><strong>查看命令：</strong><code>' + esc(it.git_command) + "</code></span>" +
          '<button type="button" class="btn sm" data-copy="' + esc(it.git_command) + '">复制 git 命令</button>' +
        "</div>";
    }

    return (
      '<article class="asset-card grade-' + esc(it.grade) + (isOpen ? " open" : "") + '" data-card-id="' + esc(it.id) + '">' +
        '<div class="asset-summary" data-toggle-card="' + esc(it.id) + '">' +
          '<div>' +
            '<div class="asset-top-tags">' +
              '<span class="badge badge-' + esc(it.grade) + '">' + esc(it.grade) + "</span>" +
              '<span class="badge badge-action-' + esc(it.action) + '">' + esc(it.action) + "</span>" +
              unpackedBadge +
              statusBadge +
              '<span class="badge badge-neutral">' + esc(it.era) + "</span>" +
              '<span class="badge badge-neutral">' + esc(it.domain) + "</span>" +
              '<span class="badge badge-neutral">' + esc(it.kind) + "</span>" +
              '<span class="badge badge-neutral">' + esc(it.location_bucket) + "</span>" +
              lensBadges +
            "</div>" +
            '<h3 class="asset-title">' + esc(it.title) + '<span class="asset-id">' + esc(it.id) + "</span></h3>" +
            '<p class="asset-snippet">' + esc(it.what_it_did) + "</p>" +
            '<div class="asset-metrics-line">' + esc(it.date) + " · " + esc(it.metrics) + "</div>" +
          "</div>" +
          '<span class="chevron">' + (isOpen ? "收起 ▴" : "详情 ▾") + "</span>" +
        "</div>" +
        '<div class="asset-body">' +
          '<div class="detail-grid">' +
            '<div class="detail-box"><h4>实际做了什么 (what_it_did)</h4><p>' + esc(it.what_it_did) + "</p></div>" +
            '<div class="detail-box"><h4>估值判词与前提边界 (value_verdict)</h4><p>' + esc(it.value_verdict) + "</p></div>" +
          "</div>" +
          '<div class="anchor-strip">' +
            '<div class="anchor-row">' +
              '<span class="anchor-code"><strong>位置：</strong><code>' + esc(it.location) + "</code></span>" +
              '<button type="button" class="btn sm" data-copy="' + esc(it.location) + '">复制位置</button>' +
            "</div>" +
            historyRow +
            relatedRow +
            revisionRow +
            statusRow +
            gitRow +
            '<div class="anchor-row">' +
              '<span class="anchor-code"><strong>量化指标：</strong>' + esc(it.metrics) + "</span>" +
              '<span class="badge badge-neutral">板块：' + esc(SECTION_META[it.source_section] || it.source_section) + "</span>" +
            "</div>" +
            (evChips ? '<div><div style="font-size:11px;color:var(--ink-faint);margin-bottom:4px">证据锚点（点击任意条目复制）：</div><div class="evidence-list">' + evChips + "</div></div>" : "") +
          "</div>" +
        "</div>" +
      "</article>"
    );
  }

  function renderExplorer() {
    const filtered = getFilteredItems();
    const gCounts = { A: 0, B: 0, C: 0, D: 0 };
    filtered.forEach(function (it) { if (gCounts[it.grade] != null) gCounts[it.grade]++; });

    document.getElementById("resultsCount").innerHTML =
      "匹配 <strong>" + filtered.length + "</strong> / " + ITEMS.length + " 条 · " +
      '<span class="badge badge-A">A:' + gCounts.A + "</span> " +
      '<span class="badge badge-B">B:' + gCounts.B + "</span> " +
      '<span class="badge badge-C">C:' + gCounts.C + "</span> " +
      '<span class="badge badge-D">D:' + gCounts.D + "</span>";

    const slice = filtered.slice(0, state.visibleCount);
    const outEl = document.getElementById("explorerOutput");

    if (!slice.length) {
      outEl.innerHTML = '<div class="panel" style="text-align:center;color:var(--ink-muted)">没有匹配当前筛选条件的资产。尝试清空关键字或点击“重置筛选”。</div>';
      document.getElementById("paginationBar").innerHTML = "";
      return;
    }

    if (state.view === "table") {
      outEl.innerHTML =
        '<div class="table-wrap"><table class="dense-table"><thead><tr>' +
          "<th>评级</th><th>处置</th><th>分期</th><th>类型/领域</th><th>标题与量化指标</th><th>位置</th><th>判词摘要</th>" +
        "</tr></thead><tbody>" +
        slice.map(function (it) {
          return (
            '<tr class="clickable" data-table-jump="' + esc(it.id) + '">' +
              '<td><span class="badge badge-' + esc(it.grade) + '">' + esc(it.grade) + "</span></td>" +
              '<td><span class="badge badge-action-' + esc(it.action) + '">' + esc(it.action) + "</span></td>" +
              "<td><code>" + esc(it.era) + "</code></td>" +
              "<td>" + esc(it.kind) + '<br><span style="color:var(--ink-faint)">' + esc(it.domain) + "</span></td>" +
              "<td><strong>" + esc(it.title) + '</strong><br><span style="color:var(--ink-faint);font-family:var(--font-mono);font-size:11px">' + esc(it.metrics) + "</span></td>" +
              "<td><code>" + esc(it.location) + "</code></td>" +
              "<td>" + renderVerdictWithOverlay(it) + "</td>" +
            "</tr>"
          );
        }).join("") +
        "</tbody></table></div>";

      outEl.querySelectorAll("[data-table-jump]").forEach(function (tr) {
        tr.addEventListener("click", function () {
          const id = tr.getAttribute("data-table-jump");
          state.openIds.add(id);
          state.view = "cards";
          syncFilterControls();
          renderExplorer();
          const escId = (window.CSS && typeof window.CSS.escape === "function") ? window.CSS.escape(id) : id.replace(/"/g, '\\"');
          const card = document.querySelector('[data-card-id="' + escId + '"]');
          if (card) card.scrollIntoView({ behavior: "smooth", block: "center" });
        });
      });
    } else {
      outEl.innerHTML = '<div class="asset-list">' + slice.map(renderAssetCard).join("") + "</div>";
      outEl.querySelectorAll("[data-toggle-card]").forEach(function (el) {
        el.addEventListener("click", function () {
          const id = el.getAttribute("data-toggle-card");
          if (state.openIds.has(id)) state.openIds.delete(id); else state.openIds.add(id);
          renderExplorer();
        });
      });
      outEl.querySelectorAll("[data-copy]").forEach(function (btn) {
        btn.addEventListener("click", function (ev) {
          ev.stopPropagation();
          copyText(btn.getAttribute("data-copy"), "锚点");
        });
      });
    }

    const pag = document.getElementById("paginationBar");
    if (filtered.length > state.visibleCount) {
      const rem = filtered.length - state.visibleCount;
      pag.innerHTML =
        '<button type="button" class="btn" id="loadMoreBtn">继续加载 60 条（剩余 ' + rem + " 条）</button>" +
        '<button type="button" class="btn" id="showAllBtn">显示全部 ' + filtered.length + " 条</button>";
      document.getElementById("loadMoreBtn").addEventListener("click", function () {
        state.visibleCount += state.pageSize;
        renderExplorer();
      });
      document.getElementById("showAllBtn").addEventListener("click", function () {
        state.visibleCount = filtered.length;
        renderExplorer();
      });
    } else {
      pag.innerHTML = "";
    }
  }

  // Render D-Grade Red Cards
  function renderRedcards() {
    const red = ITEMS.filter(function (it) { return it.grade === "D"; });
    const grid = document.getElementById("redcardGrid");
    if (!red.length) {
      grid.innerHTML = '<div class="panel">当前数据集中无 D 级红牌条目。</div>';
      return;
    }
    grid.innerHTML = red.map(function (it) {
      return (
        '<div class="redcard-item" data-red-id="' + esc(it.id) + '">' +
          '<div style="display:flex;gap:6px;flex-wrap:wrap;align-items:center">' +
            '<span class="badge badge-D">D · 红牌</span>' +
            '<span class="badge badge-neutral">' + esc(it.era) + "</span>" +
            '<span class="badge badge-neutral">' + esc(it.kind) + "</span>" +
            '<span class="badge badge-action-' + esc(it.action) + '">' + esc(it.action) + "</span>" +
            (it.failure_class ? '<span class="badge badge-neutral">' + esc(it.failure_class) + "</span>" : "") +
            (it.status ? '<span class="badge badge-status-' + esc(it.status) + '">' + esc(it.status === "resolved" ? "RESOLVED" : it.status === "narrowed" ? "NARROWED: " + (it.status_detail || "") : "STANDING") + "</span>" : "") +
          "</div>" +
          "<h4>" + esc(it.title) + "</h4>" +
          "<p>" + renderVerdictWithOverlay(it) + "</p>" +
        "</div>"
      );
    }).join("");

    grid.querySelectorAll("[data-red-id]").forEach(function (el) {
      el.addEventListener("click", function () {
        focusSingleItem(el.getAttribute("data-red-id"));
      });
    });
  }

  // Render Dossiers
  function renderDossiers() {
    document.getElementById("dossierGrid").innerHTML = DOSSIERS.map(function (d) {
      return (
        '<a class="dossier-card" href="' + esc(d.path) + '">' +
          '<div class="dc-label">' + esc(d.label) + "</div>" +
          '<div class="dc-path">' + esc(d.path) + "</div>" +
          '<p class="dc-desc">' + esc(d.description) + "</p>" +
        "</a>"
      );
    }).join("");
  }

  // Boot
  renderDashboard();
  renderTimeline();
  renderLenses();
  initExplorerControls();
  syncFilterControls();
  renderExplorer();
  renderRedcards();
  renderDossiers();
})();
</script>
</body>
</html>
"""


def render_index_html(atlas_payload: dict[str, Any]) -> str:
    safe_json = safe_json_for_html_script(atlas_payload)
    return HTML_TEMPLATE.replace("__ATLAS_JSON_PAYLOAD__", safe_json, 1)


def build_atlas(
    atlas_dir: Path,
    repo_root: Path,
    *,
    write_outputs: bool = True,
) -> dict[str, Any]:
    data_dir = atlas_dir / "data"
    errors: list[str] = []
    warnings: list[str] = []

    epochs_raw = _load_json_file(data_dir / "epochs.json", errors)
    epochs: list[dict[str, Any]] = []
    generated_at = "2026-12-16"
    snapshot_commit = "36e7c10268"

    if epochs_raw is not None:
        if isinstance(epochs_raw.get("generated_at"), str) and epochs_raw["generated_at"].strip():
            generated_at = epochs_raw["generated_at"].strip()
        if isinstance(epochs_raw.get("snapshot_commit"), str) and epochs_raw["snapshot_commit"].strip():
            snapshot_commit = epochs_raw["snapshot_commit"].strip()
        epochs = validate_epochs(epochs_raw, atlas_dir, errors, warnings)

    seen_global_ids: dict[str, str] = {}
    section_items: dict[str, list[dict[str, Any]]] = {}
    source_summaries: dict[str, Any] = {}
    all_items: list[dict[str, Any]] = []
    pieces_index = load_history_pieces_index(repo_root)
    piece_refs = load_history_piece_refs(repo_root)
    salvage_types = load_salvage_types(repo_root)
    status_as_of = ""

    for section_name, filename in ASSET_SOURCES:
        raw = _load_json_file(data_dir / filename, errors)
        if raw is None:
            section_items[section_name] = []
            continue
        if isinstance(raw.get("summary"), dict):
            source_summaries[section_name] = raw["summary"]
        raw_as_of = raw.get("status_as_of")
        if isinstance(raw_as_of, str):
            cand_as_of = raw_as_of.strip()
            if cand_as_of and COMMIT_HEX_RE.fullmatch(cand_as_of):
                status_as_of = cand_as_of
            elif cand_as_of:
                warnings.append(
                    f"{filename}: ignoring non-hex top-level status_as_of {cand_as_of!r}"
                )
        items = validate_asset_section(
            section_name,
            filename,
            raw,
            repo_root,
            seen_global_ids,
            errors,
            warnings,
            pieces_index=pieces_index,
            piece_refs=piece_refs,
            salvage_types=salvage_types,
        )
        section_items[section_name] = items
        all_items.extend(items)
        if section_name == "dead_ends":
            arch_counts: dict[str, int] = {}
            for de_item in items:
                arch_val = de_item.get("archetype")
                if isinstance(arch_val, str) and arch_val in ARCHETYPE_SET:
                    arch_counts[arch_val] = arch_counts.get(arch_val, 0) + 1
            derived_by_archetype: dict[str, int] = {
                a: arch_counts[a] for a in ARCHETYPES if arch_counts.get(a, 0) > 0
            }
            declared_summary = source_summaries.get("dead_ends")
            if not isinstance(declared_summary, dict):
                errors.append("dead_ends.json missing 'summary' dict")
            else:
                declared_by_arch = declared_summary.get("by_archetype")
                if not isinstance(declared_by_arch, dict):
                    errors.append(
                        "dead_ends.json summary.by_archetype must be present and a dict of strict non-negative ints"
                    )
                elif not all(
                    isinstance(v, int) and not isinstance(v, bool) and v >= 0
                    for v in declared_by_arch.values()
                ):
                    errors.append(
                        "dead_ends.json summary.by_archetype must contain only strict non-negative ints (no bool/float)"
                    )
                elif declared_by_arch != derived_by_archetype or any(
                    type(declared_by_arch.get(k)) is not type(v)
                    for k, v in derived_by_archetype.items()
                ):
                    errors.append(
                        f"dead_ends.json summary.by_archetype={declared_by_arch!r} "
                        f"!= derived {derived_by_archetype!r}"
                    )
                else:
                    source_summaries["dead_ends"] = {
                        **declared_summary,
                        "by_archetype": derived_by_archetype,
                    }

    lean_items = section_items.get("lean_pre_v1", []) + section_items.get("lean_post_v1", [])
    lean_summary = compute_item_summary(lean_items)
    lean_payload: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "section": "lean",
        "generated_at": generated_at,
        "snapshot_commit": snapshot_commit,
        "sources": ["lean_pre_v1.json", "lean_post_v1.json"],
        "summary": lean_summary,
        "items": lean_items,
    }

    atlas_summary = compute_item_summary(all_items)
    atlas_summary["total_epochs"] = len(epochs)

    dossiers = collect_dossier_manifest(atlas_dir)
    atlas_payload: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "section": "atlas",
        "generated_at": generated_at,
        "snapshot_commit": snapshot_commit,
        "status_as_of": status_as_of,
        "source_summaries": source_summaries,
        "summary": atlas_summary,
        "epochs": epochs,
        "items": all_items,
        "dossiers": dossiers,
    }

    written_files: list[str] = []
    if write_outputs and len(errors) == 0:
        lean_out = data_dir / "lean.json"
        atlas_out = data_dir / "atlas.json"
        html_out = atlas_dir / "index.html"

        lean_out.write_text(
            json.dumps(lean_payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        atlas_out.write_text(
            json.dumps(atlas_payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        html_text = render_index_html(atlas_payload)
        _scan_secrets_in_text(html_text, "html:index.html", errors)
        html_out.write_text(html_text, encoding="utf-8")
        written_files = [
            lean_out.relative_to(atlas_dir).as_posix(),
            atlas_out.relative_to(atlas_dir).as_posix(),
            html_out.relative_to(atlas_dir).as_posix(),
        ]

    md_stats = check_markdown_links_in_dir(atlas_dir, repo_root, errors)

    return {
        "ok": len(errors) == 0,
        "atlas_dir": str(atlas_dir),
        "generated_at": generated_at,
        "snapshot_commit": snapshot_commit,
        "epochs_count": len(epochs),
        "lean_merged_count": len(lean_items),
        "total_items": len(all_items),
        "summary": atlas_summary,
        "markdown_audit": md_stats,
        "written_files": written_files,
        "error_count": len(errors),
        "warning_count": len(warnings),
        "errors": errors,
        "warnings": warnings,
    }


def run_self_test() -> int:
    """Test build_atlas end-to-end inside an ephemeral TemporaryDirectory (leaves zero mock files)."""
    failures: list[str] = []
    with tempfile.TemporaryDirectory(prefix="dao_atlas_selftest_") as tmp:
        fake_root = Path(tmp)
        atlas_dir = fake_root / "history" / "archaeology"
        data_dir = atlas_dir / "data"
        epochs_dir = atlas_dir / "epochs"
        data_dir.mkdir(parents=True)
        epochs_dir.mkdir(parents=True)
        (fake_root / "formal" / "Dao" / "Core").mkdir(parents=True)
        (fake_root / "formal" / "Dao" / "Core" / "FiniteLog.lean").write_text("-- mock\n", encoding="utf-8")
        mock_piece_dir = fake_root / "history" / "pieces" / "physics-and-quantum" / "lean" / "QuantumOperatorLayer"
        mock_piece_dir.mkdir(parents=True)
        (mock_piece_dir / "Core.lean").write_text("-- mock\n", encoding="utf-8")
        (fake_root / "history" / "pieces" / "MANIFEST.json").write_text(
            json.dumps(
                {
                    "files": [
                        {
                            "source_path": "theories/QuantumOperatorLayer/Core.lean",
                            "path": "history/pieces/physics-and-quantum/lean/QuantumOperatorLayer/Core.lean",
                        }
                    ]
                }
            ),
            encoding="utf-8",
        )
        (epochs_dir / "01-genesis-and-foundations.zh.md").write_text(
            "# Mock Epoch 1\nSee [FiniteLog](../../../formal/Dao/Core/FiniteLog.lean).\n",
            encoding="utf-8",
        )

        mock_epochs = {
            "section": "epochs",
            "generated_at": "2026-12-16",
            "snapshot_commit": "36e7c10268",
            "items": [
                {
                    "id": "ep-01",
                    "code": "E3",
                    "title": "E3 双界觉醒",
                    "date_range": "2026-10-24 → 2026-11-11",
                    "commits_fp": 42,
                    "commits_all": 98,
                    "dominant_models": ["Claude", "GPT"],
                    "key_tags_commits": ["review-packet-1"],
                    "original_question": "能否仅凭有限日志给出绝对安全证书？",
                    "what_was_built": "FiniteLog 与伦理边界初版。",
                    "turning_point_trigger": "LA2 与 UE31b 实证冷水。",
                    "gained": "确立 验 ⊭ 与 独 ⊭ 两条边界。",
                    "lost_or_debt": "部分外围脚本未同步清理。",
                    "grade_mix": {"A": 2, "B": 1, "C": 0, "D": 1},
                    "dossier_path": "epochs/01-genesis-and-foundations.zh.md",
                }
            ],
        }
        (data_dir / "epochs.json").write_text(json.dumps(mock_epochs, ensure_ascii=False), encoding="utf-8")

        def make_doc(sec: str, items: list[dict[str, Any]]) -> dict[str, Any]:
            return {
                "section": sec,
                "generated_at": "2026-12-16",
                "snapshot_commit": "36e7c10268",
                "summary": {"count": len(items)},
                "items": items,
            }

        samples: dict[str, list[dict[str, Any]]] = {
            "papers": [
                {
                    "id": "paper-01-mock",
                    "title": "模拟论文：模世之界 </script> 安全转义测试",
                    "era": "E3",
                    "date": "2026-11-01",
                    "domain": "alignment",
                    "kind": "paper",
                    "grade": "A",
                    "action": "keep",
                    "location": "HEAD:formal/Dao/Core/FiniteLog.lean",
                    "metrics": "120 LOC, 4 thms",
                    "what_it_did": "证明有限前缀分裂时不存在零误报精确证书。",
                    "value_verdict": "非平凡边界定理，前提边界清晰。",
                    "lenses": ["truth", "wisdom"],
                    "evidence": ["HEAD:formal/Dao/Core/FiniteLog.lean:1-20"],
                }
            ],
            "lean_pre_v1": [
                {
                    "id": "lean-pre-01-mock",
                    "title": "归档量子层 (Mock)",
                    "era": "E6",
                    "date": "2026-12-05",
                    "domain": "physics-quantum",
                    "kind": "lean-pkg",
                    "grade": "A",
                    "action": "harvest",
                    "location": "archive/v1-final:theories/QuantumOperatorLayer/",
                    "metrics": "1200 LOC, 30 thms",
                    "what_it_did": "基于 Mathlib 构造量子算子不等式。",
                    "value_verdict": "数学核心扎实，适合定向提炼。",
                    "lenses": ["farthest"],
                    "evidence": ["archive/v1-final:theories/QuantumOperatorLayer/"],
                }
            ],
            "lean_post_v1": [
                {
                    "id": "lean-post-01-mock",
                    "title": "方向审查影子目录 (Mock)",
                    "era": "astra-era",
                    "date": "2026-12-15",
                    "domain": "meta-process",
                    "kind": "shadow-dir",
                    "grade": "D",
                    "action": "freeze_retire",
                    "location": "HEAD:formal/Dao/Core/FiniteLog.lean",
                    "metrics": "200 files, 90% decide",
                    "what_it_did": "围绕有限玩具状态反复生成微循环证明。",
                    "value_verdict": "无停止条件的合成繁殖，冻结禁踩。",
                    "lenses": [],
                    "evidence": ["commit:36e7c10268"],
                }
            ],
            "experiments": [
                {
                    "id": "exp-01-mock",
                    "title": "真实生态冷水实验 (Mock)",
                    "era": "E3",
                    "date": "2026-10-30",
                    "domain": "biology-ecology",
                    "kind": "experiment",
                    "grade": "A",
                    "action": "archive_ref",
                    "location": "archive/v1-final:experiments/UE31b/README.md",
                    "metrics": "N=1200, falsified naive baseline",
                    "what_it_did": "用真实外部生态数据检验前缀预测假设。",
                    "value_verdict": "直接推动 验 ⊭ 边界确立。",
                    "lenses": ["dynamics", "truth"],
                    "evidence": ["archive/v1-final:experiments/UE31b/README.md"],
                }
            ],
            "subsystems": [
                {
                    "id": "sub-01-mock",
                    "title": "抢救分支核验 (Mock)",
                    "era": "cutover",
                    "date": "2026-12-10",
                    "domain": "methodology",
                    "kind": "salvage",
                    "grade": "B",
                    "action": "harvest",
                    "location": "refs/salvage/37papers-remediated-20261210:papers/CATALOG.json",
                    "metrics": "37 papers remediated",
                    "what_it_did": "保留切仓前抢救修订版论文目录。",
                    "value_verdict": "有真核修订但未完全并回现役主干。",
                    "lenses": ["connection"],
                    "evidence": ["refs/salvage/37papers-remediated-20261210"],
                }
            ],
            "dead_ends": [
                {
                    "id": "dead-01-mock",
                    "title": "内置结论同义反复 (Mock)",
                    "era": "E6",
                    "date": "2026-12-08",
                    "domain": "alignment",
                    "kind": "dead-end",
                    "grade": "D",
                    "action": "freeze_retire",
                    "location": "branch:fork/k0-mock",
                    "metrics": "by decide toy",
                    "what_it_did": "在前提中直接写入目标结论再用 decide 验证。",
                    "value_verdict": "典型过家家，列为红牌禁止重踩。",
                    "lenses": ["wisdom"],
                    "evidence": ["branch:fork/k0-mock"],
                }
            ],
            "lean_retired": [],
        }

        for sec, fname in ASSET_SOURCES:
            doc = make_doc(sec, samples[sec])
            if sec == "dead_ends":
                doc["summary"]["by_archetype"] = {}
            (data_dir / fname).write_text(
                json.dumps(doc, ensure_ascii=False),
                encoding="utf-8",
            )

        res = build_atlas(atlas_dir, fake_root, write_outputs=True)
        if not res["ok"]:
            failures.append(f"positive mock build failed: {res['errors']}")
        if res["total_items"] != 6:
            failures.append(f"expected total_items=6, got {res['total_items']}")
        if res["lean_merged_count"] != 2:
            failures.append(f"expected lean_merged_count=2, got {res['lean_merged_count']}")
        if res["summary"]["by_grade"] != {"A": 3, "B": 1, "C": 0, "D": 2}:
            failures.append(f"unexpected by_grade: {res['summary']['by_grade']}")
        if res["summary"]["in_history_pieces"] != 1:
            failures.append(f"expected in_history_pieces=1, got {res['summary']['in_history_pieces']}")

        html_path = atlas_dir / "index.html"
        if not html_path.is_file():
            failures.append("index.html was not generated")
        else:
            html_txt = html_path.read_text(encoding="utf-8")
            if "__ATLAS_JSON_PAYLOAD__" in html_txt:
                failures.append("HTML template placeholder was not replaced")
            if "<\\/script>" not in html_txt:
                failures.append("JSON </script> escaping did not trigger on mock payload")
            if "http://" in html_txt or "https://" in html_txt:
                failures.append("unexpected external URL found in offline index.html")

        # Negative test: inject duplicate ID, bad enum, and forbidden retired markdown link
        bad_item = dict(samples["dead_ends"][0])
        bad_item["id"] = "paper-01-mock"  # duplicate
        bad_item["grade"] = "Z"  # invalid enum
        bad_item["what_it_did"] = "See [bad](papers/CATALOG.json) link."  # retired prefix link
        (data_dir / "dead_ends.json").write_text(
            json.dumps(make_doc("dead_ends", [bad_item]), ensure_ascii=False),
            encoding="utf-8",
        )
        bad_res = build_atlas(atlas_dir, fake_root, write_outputs=False)
        if bad_res["ok"]:
            failures.append("negative test unexpectedly passed")
        if bad_res["error_count"] < 3:
            failures.append(f"expected >=3 errors in negative test, got {bad_res['errors']}")

    if failures:
        print("SELF-TEST FAILED:")
        for f in failures:
            print(f"  - {f}")
        return 1

    print("SELF-TEST PASS: mock merge, validation, HTML escaping, zero external URLs, and negative checks all passed (0 mock files left on disk).")
    return 0


def print_human_report(report: dict[str, Any]) -> None:
    status = "PASS" if report["ok"] else "FAIL"
    summary = report["summary"]
    print(f"=== Atlas Build & Validation Report [{status}] ===")
    print(f"Atlas dir      : {report['atlas_dir']}")
    print(f"Snapshot       : {report['snapshot_commit']} ({report['generated_at']})")
    print(f"Epochs         : {report['epochs_count']}")
    print(f"Total items    : {report['total_items']} (merged Lean: {report['lean_merged_count']}, in history/pieces: {summary.get('in_history_pieces', 0)})")
    print(f"By section     : {summary['by_section']}")
    print(f"By grade       : {summary['by_grade']}")
    print(f"By action      : {summary['by_action']}")
    print(f"By location    : {summary['by_location_bucket']}")
    print(f"By lens        : {summary['by_lens']}")
    print(f"Markdown audit : {report['markdown_audit']}")
    if report["written_files"]:
        print(f"Written files  : {', '.join(report['written_files'])}")
    print(f"Errors ({report['error_count']}) / Warnings ({report['warning_count']})")
    for err in report["errors"]:
        print(f"  [ERROR] {err}")
    for warn in report["warnings"]:
        print(f"  [WARN]  {warn}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build, validate, merge, and render the Seeing the Way Historical & Archaeological Atlas."
    )
    parser.add_argument(
        "--dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to history/archaeology directory (default: directory containing build_atlas.py).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Path to repository root (default: inferred from --dir/../..).",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Validate inputs and Markdown links without writing lean.json, atlas.json, or index.html.",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Return non-zero exit code if any warnings are emitted.",
    )
    parser.add_argument(
        "--json-report",
        action="store_true",
        help="Print validation report as JSON instead of human-readable text.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run self-contained in-memory/tempdir mock test and exit without touching disk.",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    atlas_dir = args.dir.resolve()
    repo_root = args.repo_root.resolve() if args.repo_root else atlas_dir.parent.parent.resolve()
    report = build_atlas(atlas_dir, repo_root, write_outputs=not args.check_only)

    if args.json_report:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print_human_report(report)

    if not report["ok"]:
        return 1
    if args.strict and report["warning_count"] > 0:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
