#!/usr/bin/env python3
"""Read-only structured query CLI for Seeing the Way `history/` library and atlas.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert`` statements, ZERO floating-point literals).

Queries:
  - ``history/archaeology/data/atlas.json`` (curated 238-item full-history atlas & DE-01..DE-33)
  - ``history/pieces/MANIFEST.json`` (637 curated, sanitized unpacked source pieces)
  - ``history/explorations/INVENTORY.json`` (4,058 frozen exploration payloads, opt-in via
    ``--include-explorations``)
  - ``history/branches/MANIFEST.json`` (1,353 unpacked unmerged branch files, opt-in via
    ``--branches``)
  - ``history/SALVAGE-INDEX.json`` (1,355 ``refs/salvage/*`` Git snapshots, opt-in via
    ``--salvage``)

Examples:
  python3 -B -O history/query.py UmegakiDPI
  python3 -B -O history/query.py --red-cards --limit 10
  python3 -B -O history/query.py --pieces --grade A --limit 10
  python3 -B -O history/query.py --lens dynamics --limit 5
  python3 -B -O history/query.py --include-explorations BrakeReview --limit 5
  python3 -B -O history/query.py --branches kernel0 --limit 5
  python3 -B -O history/query.py --branches organizing-action --limit 5
  python3 -B -O history/query.py --salvage 大同
  python3 -B -O history/query.py --salvage --unique-only --limit 10
  python3 -B -O history/query.py --json UmegakiDPI
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

VALID_GRADES: tuple[str, ...] = ("A", "B", "C", "D")
VALID_ACTIONS: tuple[str, ...] = ("keep", "harvest", "archive_ref", "freeze_retire")
VALID_LENSES: tuple[str, ...] = ("truth", "farthest", "connection", "wisdom", "dynamics")

_GRADE_RANK: dict[str, int] = {"A": 0, "B": 1, "C": 2, "D": 3}

HISTORY_DIR: Path = Path(__file__).resolve().parent
ATLAS_PATH: Path = HISTORY_DIR / "archaeology" / "data" / "atlas.json"
MANIFEST_PATH: Path = HISTORY_DIR / "pieces" / "MANIFEST.json"
INVENTORY_PATH: Path = HISTORY_DIR / "explorations" / "INVENTORY.json"
BRANCHES_MANIFEST_PATH: Path = HISTORY_DIR / "branches" / "MANIFEST.json"
SALVAGE_INDEX_PATH: Path = HISTORY_DIR / "SALVAGE-INDEX.json"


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
    query_lower: str,
    linked_manifest_paths: list[str],
) -> int | None:
    """Return a priority rank (lower is better) if item matches query_lower, else None."""
    if not query_lower:
        return 0

    item_id = str(item.get("id") or "").lower()
    if item_id == query_lower:
        return 0
    if query_lower in item_id:
        return 1

    title = str(item.get("title") or "").lower()
    member_pkgs = [str(p).lower() for p in (item.get("member_packages") or [])]
    if query_lower in title or any(query_lower in pkg for pkg in member_pkgs):
        return 2

    history_path = str(item.get("history_path") or "").lower()
    location = str(item.get("location") or "").lower()
    head_rel_path = str(item.get("head_rel_path") or "").lower()
    if (
        query_lower in history_path
        or query_lower in location
        or query_lower in head_rel_path
        or any(query_lower in mp.lower() for mp in linked_manifest_paths)
    ):
        return 3

    domain = str(item.get("domain") or "").lower()
    era = str(item.get("era") or "").lower()
    metrics = str(item.get("metrics") or "").lower()
    what_it_did = str(item.get("what_it_did") or "").lower()
    value_verdict = str(item.get("value_verdict") or "").lower()
    evidence_list = [str(e).lower() for e in (item.get("evidence") or [])]
    if (
        query_lower in domain
        or query_lower in era
        or query_lower in metrics
        or query_lower in what_it_did
        or query_lower in value_verdict
        or any(query_lower in ev for ev in evidence_list)
    ):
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
    red_cards: bool,
    pieces_only: bool,
) -> list[dict[str, Any]]:
    query_lower = query.strip().lower()
    domain_lower = domain.strip().lower()
    era_lower = era.strip().lower()
    kind_lower = kind.strip().lower()
    grade_set = set(grades)
    action_set = set(actions)
    lens_set = set(lenses)

    scored: list[tuple[tuple[int, int, int, str], dict[str, Any]]] = []
    for idx, item in enumerate(items):
        item_grade = str(item.get("grade") or "").upper()
        item_kind = str(item.get("kind") or "")
        item_domain = str(item.get("domain") or "")
        item_era = str(item.get("era") or "")
        item_action = str(item.get("action") or "").lower()
        item_lenses = [str(x).lower() for x in (item.get("lenses") or [])]
        history_path = str(item.get("history_path") or "")

        if red_cards and not (item_kind == "dead-end" or item_grade == "D"):
            continue
        if pieces_only and not history_path.startswith("history/pieces/"):
            continue
        if grade_set and item_grade not in grade_set:
            continue
        if domain_lower and domain_lower not in item_domain.lower():
            continue
        if era_lower and era_lower not in item_era.lower():
            continue
        if kind_lower and kind_lower not in item_kind.lower():
            continue
        if action_set and item_action not in action_set:
            continue
        if lens_set and not (lens_set & set(item_lenses)):
            continue

        linked_paths = (
            _index_manifest_for_item(history_path, manifest_entries)
            if (query_lower and history_path)
            else []
        )
        rank = _item_match_rank(item, query_lower, linked_paths)
        if rank is None:
            continue

        key = _item_sort_key(
            item,
            rank,
            red_cards_mode=red_cards,
            original_index=idx,
        )
        scored.append((key, item))

    scored.sort(key=lambda pair: pair[0])
    return [item for _key, item in scored]


def _query_manifest_files(
    manifest_entries: list[dict[str, Any]],
    *,
    query: str,
    domain: str,
    has_atlas_only_filters: bool,
) -> list[dict[str, Any]]:
    query_lower = query.strip().lower()
    domain_lower = domain.strip().lower()
    if has_atlas_only_filters or not query_lower:
        return []

    matches: list[dict[str, Any]] = []
    for entry in manifest_entries:
        path = str(entry.get("path") or "")
        source_path = str(entry.get("source_path") or "")
        entry_domain = str(entry.get("domain") or "")
        if domain_lower and domain_lower not in entry_domain.lower():
            continue
        if query_lower in path.lower() or query_lower in source_path.lower():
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
    query_lower = query.strip().lower()
    files = inventory.get("files") or []
    matches: list[str] = []
    for raw_path in files:
        p = str(raw_path)
        if not query_lower or query_lower in p.lower():
            matches.append(p)
    return matches


def _query_branch_files(
    branches_manifest: dict[str, Any],
    *,
    query: str,
) -> list[dict[str, Any]]:
    query_lower = query.strip().lower()
    entries = branches_manifest.get("files") or []
    matches: list[dict[str, Any]] = []
    for raw in entries:
        if not isinstance(raw, dict):
            continue
        path = str(raw.get("path") or "")
        snap = str(raw.get("branch_snapshot") or "")
        src_path = str(raw.get("source_path") or "")
        src_ref = str(raw.get("source_ref") or "")
        if (
            not query_lower
            or query_lower in snap.lower()
            or query_lower in path.lower()
            or query_lower in src_path.lower()
            or query_lower in src_ref.lower()
        ):
            matches.append(
                {
                    "path": path,
                    "branch_snapshot": snap,
                    "source_ref": src_ref,
                    "source_path": src_path,
                    "size_bytes": int(raw.get("size_bytes") or 0),
                    "sanitized": bool(raw.get("sanitized", False)),
                }
            )
    return matches


def _salvage_match_rank(entry: dict[str, Any], query_lower: str) -> int | None:
    if not query_lower:
        return 0
    short_ref = str(entry.get("short_ref") or "").lower()
    ref_name = str(entry.get("ref") or "").lower()
    if short_ref == query_lower or ref_name == query_lower:
        return 0
    if query_lower in short_ref or query_lower in ref_name:
        return 1
    family = str(entry.get("family") or "").lower()
    if query_lower in family:
        return 2
    subject = str(entry.get("subject") or "").lower()
    if query_lower in subject:
        return 3
    obj = str(entry.get("object") or "").lower()
    dt = str(entry.get("date") or "").lower()
    if query_lower in obj or query_lower in dt:
        return 4
    return None


def _query_salvage_refs(
    salvage_index: dict[str, Any],
    *,
    query: str,
    unique_only: bool,
) -> list[dict[str, Any]]:
    query_lower = query.strip().lower()
    entries = salvage_index.get("refs") or []
    scored: list[tuple[tuple[int, int, str, str], dict[str, Any]]] = []
    for raw in entries:
        if not isinstance(raw, dict):
            continue
        reach = str(raw.get("reachability") or "")
        if unique_only and reach != "unique":
            continue
        rank = _salvage_match_rank(raw, query_lower)
        if rank is None:
            continue
        unique_bucket = 0 if reach == "unique" else 1
        dt = str(raw.get("date") or "")
        short_ref = str(raw.get("short_ref") or "")
        rev_date = "".join(chr(ord("0") + ord("9") - ord(c)) if "0" <= c <= "9" else c for c in dt)
        scored.append(((rank, unique_bucket, rev_date, short_ref), raw))
    scored.sort(key=lambda pair: pair[0])
    return [entry for _key, entry in scored]


def _format_human_output(
    *,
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
    include_salvage: bool,
    salvage_total: int,
    salvage_refs: list[dict[str, Any]],
) -> str:
    lines: list[str] = []
    active_parts: list[str] = []
    if query:
        active_parts.append(f"query={query!r}")
    for key, val in filters.items():
        if val:
            active_parts.append(f"{key}={val}")
    scope_desc = ", ".join(active_parts) if active_parts else "all items"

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

            history_path = str(item.get("history_path") or "")
            if history_path.startswith("history/pieces/"):
                lines.append(f"  Local piece: {history_path}")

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
                lines.append(f"  Verdict / Bounds: {verdict}")
            lines.append("")

    if piece_total > 0:
        lines.append(
            f"Unpacked piece files (MANIFEST.json): {piece_total} matched (showing {len(piece_files)}, limit {limit})"
        )
        for pf in piece_files:
            lines.append(f"  - {pf['path']}  [{pf['domain']}]")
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
            f"Branch snapshot files (history/branches/MANIFEST.json): {branch_total} matched (showing {len(branch_files)}, limit {limit})"
        )
        for bf in branch_files:
            lines.append(f"  - {bf['path']}  [{bf['branch_snapshot']}]")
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

    if (
        atlas_total == 0
        and piece_total == 0
        and (not include_explorations or exploration_total == 0)
        and (not include_branches or branch_total == 0)
        and (not include_salvage or salvage_total == 0)
    ):
        lines.append("No matches found.")

    return "\n".join(lines).rstrip() + "\n"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="history/query.py",
        description=(
            "Fast, zero-dependency read-only query CLI over history/archaeology/data/atlas.json, "
            "history/pieces/MANIFEST.json, (opt-in) history/explorations/INVENTORY.json, "
            "and (opt-in) history/SALVAGE-INDEX.json."
        ),
    )
    parser.add_argument(
        "query",
        nargs="?",
        default="",
        help=(
            "Optional case-insensitive substring matched against id, title, domain, era, "
            "what_it_did, value_verdict, location, history_path, metrics, evidence, "
            "unpacked MANIFEST.json file paths, plus INVENTORY.json (--include-explorations) "
            "and SALVAGE-INDEX.json (--salvage)."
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
        help="Case-insensitive substring filter on domain.",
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
        "--red-cards",
        action="store_true",
        help="Shortcut for red-card dead ends and grade-D retractions (kind == 'dead-end' or grade == 'D').",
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
            "by query substring (capped by --limit; atlas filters such as --grade/--domain/"
            "--era/--kind/--action/--lens/--red-cards/--pieces apply to atlas/pieces only)."
        ),
    )
    parser.add_argument(
        "--branches",
        action="store_true",
        help=(
            "Also search unpacked unmerged branch snapshot files in history/branches/MANIFEST.json "
            "(matching branch_snapshot, path, source_path, and source_ref; capped by --limit)."
        ),
    )
    parser.add_argument(
        "--salvage",
        action="store_true",
        help=(
            "Also search refs/salvage/* metadata in history/SALVAGE-INDEX.json "
            "(matching short_ref, family, subject, object, and date; capped by --limit)."
        ),
    )
    parser.add_argument(
        "--unique-only",
        action="store_true",
        help="With --salvage, restrict salvage results to unique refs (not reachable from main or archive/v1-final).",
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
    if args.unique_only and not args.salvage:
        parser.error("--unique-only requires --salvage")

    try:
        grades = _parse_multi_choice(
            args.grade,
            allowed=VALID_GRADES,
            flag_name="--grade",
            uppercase=True,
        )
        actions = _parse_multi_choice(
            args.action,
            allowed=VALID_ACTIONS,
            flag_name="--action",
            uppercase=False,
        )
        lenses = _parse_multi_choice(
            args.lens,
            allowed=VALID_LENSES,
            flag_name="--lens",
            uppercase=False,
        )
    except ValueError as exc:
        parser.error(str(exc))

    try:
        atlas = _load_json(ATLAS_PATH)
        manifest = _load_json(MANIFEST_PATH)
        inventory = _load_json(INVENTORY_PATH) if args.include_explorations else {}
        branches_manifest = _load_json(BRANCHES_MANIFEST_PATH) if args.branches else {}
        salvage_index = _load_json(SALVAGE_INDEX_PATH) if args.salvage else {}
    except (FileNotFoundError, OSError, ValueError) as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2

    atlas_items_all = list(atlas.get("items") or [])
    manifest_entries = list(manifest.get("files") or [])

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
        red_cards=bool(args.red_cards),
        pieces_only=bool(args.pieces),
    )

    has_atlas_only_filters = bool(
        grades or args.era.strip() or args.kind.strip() or actions or lenses or args.red_cards
    )
    matched_pieces = _query_manifest_files(
        manifest_entries,
        query=args.query,
        domain=args.domain,
        has_atlas_only_filters=has_atlas_only_filters,
    )
    matched_explorations = (
        _query_exploration_files(inventory, query=args.query)
        if args.include_explorations
        else []
    )
    matched_branches = (
        _query_branch_files(branches_manifest, query=args.query)
        if args.branches
        else []
    )
    matched_salvage = (
        _query_salvage_refs(
            salvage_index,
            query=args.query,
            unique_only=bool(args.unique_only),
        )
        if args.salvage
        else []
    )

    limit = int(args.limit)
    shown_items = matched_items[:limit]
    shown_pieces = matched_pieces[:limit]
    shown_explorations = matched_explorations[:limit]
    shown_branches = matched_branches[:limit]
    shown_salvage = matched_salvage[:limit]

    filters_summary: dict[str, Any] = {
        "grade": list(grades),
        "domain": args.domain.strip(),
        "era": args.era.strip(),
        "kind": args.kind.strip(),
        "action": list(actions),
        "lens": list(lenses),
        "red_cards": bool(args.red_cards),
        "pieces": bool(args.pieces),
        "include_explorations": bool(args.include_explorations),
        "branches": bool(args.branches),
        "salvage": bool(args.salvage),
        "unique_only": bool(args.unique_only),
    }

    if args.as_json:
        payload: dict[str, Any] = {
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
            "branch_files": shown_branches,
            "salvage_total_matched": len(matched_salvage),
            "salvage_returned": len(shown_salvage),
            "salvage_refs": shown_salvage,
        }
        sys.stdout.write(json.dumps(payload, ensure_ascii=False, indent=2) + "\n")
        return 0

    output = _format_human_output(
        query=args.query,
        filters=filters_summary,
        limit=limit,
        atlas_total=len(matched_items),
        atlas_items=shown_items,
        piece_total=len(matched_pieces),
        piece_files=shown_pieces,
        include_explorations=bool(args.include_explorations),
        exploration_total=len(matched_explorations),
        exploration_files=shown_explorations,
        include_branches=bool(args.branches),
        branch_total=len(matched_branches),
        branch_files=shown_branches,
        include_salvage=bool(args.salvage),
        salvage_total=len(matched_salvage),
        salvage_refs=shown_salvage,
    )
    sys.stdout.write(output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
