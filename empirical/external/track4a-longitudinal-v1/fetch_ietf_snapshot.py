#!/usr/bin/env python3
"""Fetch and anonymize IETF Datatracker review directorate records (Phase B snapshot).

Pure Python 3.11+ stdlib. Prints ONLY fetch counts, sizes, and SHA-256 checksums.
Does NOT compute any outcome rates, SLA breaches, or predictor-outcome statistics.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

BASE_URL = "https://datatracker.ietf.org"
USER_AGENT = "track4a-longitudinal-v1/1.0 (public empirical study)"
CORE_TEAMS = {1972: "genart", 1261: "secdir", 1976: "opsdir"}
SECONDARY_TEAMS = {
    2174: "tsvart",
    1982: "rtgdir",
    1974: "intdir",
    1970: "yangdoctors",
    1975: "iotdir",
}
ALL_TARGET_TEAMS = {**CORE_TEAMS, **SECONDARY_TEAMS}

REQ_DATE_START = "2013-10-01"  # 1-quarter parent-FK buffer for early-2014 assignments
DATE_START = "2014-01-01"
REQ_DATE_END = "2026-07-01"  # Exclusive; covers through 2026Q2 (>= 180d before snapshot)
PAGE_LIMIT = 500


def _slug_from_uri(uri: str | None) -> str | None:
    if not uri:
        return None
    parts = [p for p in uri.split("/") if p]
    return parts[-1] if parts else None


def _int_id_from_uri(uri: str | None) -> int | None:
    slug = _slug_from_uri(uri)
    if slug is None:
        return None
    try:
        return int(slug)
    except ValueError:
        return None


def _hash_reviewer_uri(uri: str | None) -> str | None:
    """Anonymize person/email URI into a deterministic opaque token."""
    if not uri:
        return None
    token = _slug_from_uri(uri)
    if not token:
        return None
    norm = urllib.parse.unquote(token).strip().lower()
    digest = hashlib.sha256(norm.encode("utf-8")).hexdigest()[:16]
    return f"rev:{digest}"


def _fetch_json(url: str, retries: int = 4) -> dict:
    last_err: Exception | None = None
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=45) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except Exception as err:
            last_err = err
            time.sleep(2 ** attempt)
    raise RuntimeError(f"Failed after {retries} retries for {url}: {last_err}")


def _fetch_all_pages(path_and_query: str) -> tuple[list[dict], int]:
    rows: list[dict] = []
    next_url: str | None = f"{BASE_URL}{path_and_query}"
    pages = 0
    while next_url:
        payload = _fetch_json(next_url)
        objs = payload.get("objects", [])
        rows.extend(objs)
        pages += 1
        meta_next = payload.get("meta", {}).get("next")
        next_url = f"{BASE_URL}{meta_next}" if meta_next else None
    return rows, pages


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _write_jsonl(path: Path, records: list[dict]) -> int:
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for rec in records:
            fh.write(json.dumps(rec, sort_keys=True, separators=(",", ":")) + "\n")
    return path.stat().st_size


def main() -> int:
    out_dir = Path(__file__).resolve().parent / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    fetched_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    team_ids = sorted(ALL_TARGET_TEAMS.keys())
    team_in = ",".join(str(tid) for tid in team_ids)

    rr_query = (
        f"/api/v1/review/reviewrequest/?format=json&limit={PAGE_LIMIT}"
        f"&team__in={team_in}&time__gte={REQ_DATE_START}&time__lt={REQ_DATE_END}&order_by=id"
    )
    print(f"Fetching review requests for {len(team_ids)} teams ({REQ_DATE_START}..{REQ_DATE_END})...", flush=True)
    raw_rr, rr_pages = _fetch_all_pages(rr_query)

    rr_records: list[dict] = []
    rr_id_set: set[int] = set()
    for o in raw_rr:
        tid = _int_id_from_uri(o.get("team"))
        if tid not in ALL_TARGET_TEAMS:
            continue
        rid = int(o["id"])
        rr_id_set.add(rid)
        rr_records.append(
            {
                "id": rid,
                "team": ALL_TARGET_TEAMS[tid],
                "team_id": tid,
                "type": _slug_from_uri(o.get("type")),
                "state": _slug_from_uri(o.get("state")),
                "time": o.get("time"),
                "deadline": o.get("deadline"),
                "requested_by_id": _int_id_from_uri(o.get("requested_by")),
            }
        )
    rr_records.sort(key=lambda r: r["id"])

    # Fetch assignments filtered to review_request__team__in so we capture
    # every assignment belonging to the 8 target teams with exact FK linkage.
    # Also note: assigned_on >= DATE_START ensures complete warm-up + analysis window.
    ra_query = (
        f"/api/v1/review/reviewassignment/?format=json&limit={PAGE_LIMIT}"
        f"&review_request__team__in={team_in}&assigned_on__gte={DATE_START}&order_by=id"
    )
    print(f"Fetching review assignments for {len(team_ids)} teams (assigned_on >= {DATE_START})...", flush=True)
    raw_ra, ra_pages = _fetch_all_pages(ra_query)

    ra_records: list[dict] = []
    for o in raw_ra:
        rr_id = _int_id_from_uri(o.get("review_request"))
        # Keep only assignments linked to a fetched review_request in our window
        # (prevents orphaned references to pre-2014 or post-2026Q2 requests).
        if rr_id not in rr_id_set:
            continue
        ra_records.append(
            {
                "id": int(o["id"]),
                "rr_id": rr_id,
                "reviewer_hash": _hash_reviewer_uri(o.get("reviewer")),
                "assigned_on": o.get("assigned_on"),
                "completed_on": o.get("completed_on"),
                "state": _slug_from_uri(o.get("state")),
                "result": _slug_from_uri(o.get("result")),
            }
        )
    ra_records.sort(key=lambda r: r["id"])

    rr_path = out_dir / "review_requests.jsonl"
    ra_path = out_dir / "review_assignments.jsonl"
    rr_bytes = _write_jsonl(rr_path, rr_records)
    ra_bytes = _write_jsonl(ra_path, ra_records)

    # Check total size strictly < 10 MB repo cap
    total_bytes = rr_bytes + ra_bytes
    if total_bytes >= 10_000_000:
        print(f"ERROR: snapshot exceeds 10 MB cap ({total_bytes} bytes)", file=sys.stderr)
        return 1

    provenance = {
        "schema": "track4a-provenance/v1",
        "experiment_id": "TRACK4A-LONGITUDINAL-V1",
        "source": "IETF Datatracker Public REST API v1 (zero paywall, $0.00 USD)",
        "fetched_at_utc": fetched_at,
        "core_teams": {str(k): v for k, v in sorted(CORE_TEAMS.items())},
        "secondary_teams": {str(k): v for k, v in sorted(SECONDARY_TEAMS.items())},
        "excluded_teams_note": (
            "Newer or sparse directorate teams excluded to prevent mid-series onboarding step-changes: "
            "httpdir (2351), dnsdir (2342), artart (2196), perfmetrdir (1979), bgpdir (2570), "
            "rpkidoctors (2651), i18ndir (2232, concluded)."
        ),
        "queries": {
            "review_requests": f"{BASE_URL}{rr_query}",
            "review_assignments": f"{BASE_URL}{ra_query}",
            "teams_metadata": f"{BASE_URL}/api/v1/group/group/?type=review&format=json&limit=50",
        },
        "privacy_transform": (
            "Raw reviewer URI (/api/v1/person/email/<addr>/) replaced with "
            "'rev:' + sha256(unquote(addr).strip().lower())[:16]. "
            "No raw emails, comments, doc titles, or mailarch URLs stored."
        ),
        "files": {
            "review_requests.jsonl": {
                "rows": len(rr_records),
                "pages_fetched": rr_pages,
                "bytes": rr_bytes,
                "sha256": _sha256_file(rr_path),
            },
            "review_assignments.jsonl": {
                "rows": len(ra_records),
                "raw_rows_fetched": len(raw_ra),
                "pages_fetched": ra_pages,
                "bytes": ra_bytes,
                "sha256": _sha256_file(ra_path),
            },
        },
        "total_snapshot_bytes": total_bytes,
    }
    prov_path = out_dir / "PROVENANCE.json"
    prov_path.write_text(json.dumps(provenance, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"DONE: rr={len(rr_records)} ({rr_bytes} B), ra={len(ra_records)} ({ra_bytes} B), "
        f"total={total_bytes} B, prov_sha256={_sha256_file(prov_path)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
