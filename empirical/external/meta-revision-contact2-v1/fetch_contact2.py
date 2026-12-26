"""META-REV-CONTACT2-V1 public external-world supply collector ($0, zero floats, -O safe).

Pure Python 3.11+ standard library + authenticated `gh api` + read-only `git ls-remote`
+ public `https://api.osv.dev/v1/query`.
- ZERO floating-point math or literals (`int` / `Fraction` / `str` only).
- ZERO bare `assert` statements (`python3 -B -O` safe).
- ZERO `history/` imports.
- Emits strict no-float JSON (`results/raw_supply_snapshot.json`) verifiable by
  `mirror.contracts.loads_strict_json`.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Mapping, Sequence
import urllib.error
import urllib.request

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.contracts import canonical_sha256, loads_strict_json  # noqa: E402

STUDY_DIR = Path(__file__).resolve().parent
POOL_PATH = STUDY_DIR / "repo_pool_contact2_v1.json"
DEFAULT_OUTPUT_PATH = STUDY_DIR / "results" / "raw_supply_snapshot.json"
SNAPSHOT_SCHEMA = "meta-rev-contact2-raw-supply/v1"
OSV_QUERY_URL = "https://api.osv.dev/v1/query"

_SEMVER_RE = re.compile(
    r"^(?P<major>0|[1-9][0-9]*)\.(?P<minor>0|[1-9][0-9]*)\.(?P<patch>0|[1-9][0-9]*)"
    r"(?:-(?P<pre>[0-9A-Za-z.-]+))?(?:\+(?P<build>[0-9A-Za-z.-]+))?$"
)
_FAILURE_CONCLUSIONS: frozenset[str] = frozenset({"failure", "timed_out", "action_required"})
_FAILURE_STATUS_STATES: frozenset[str] = frozenset({"failure", "error"})


def parse_semver(raw: str) -> tuple[int, int, int, tuple[tuple[int, int, str], ...]] | None:
    """Parse SemVer 2.0.0 string into a comparable key (zero floats).

    Returns `(major, minor, patch, pre_key)` where stable releases sort AFTER
    prereleases (handled by `compare_semver`). Accepts `"0"` as `(0, 0, 0, ())`.
    """
    text = raw.strip()
    if text == "0":
        return (0, 0, 0, ())
    m = _SEMVER_RE.fullmatch(text)
    if m is None:
        return None
    major = int(m.group("major"))
    minor = int(m.group("minor"))
    patch = int(m.group("patch"))
    pre_raw = m.group("pre")
    if pre_raw is None:
        return (major, minor, patch, ())
    parts: list[tuple[int, int, str]] = []
    for ident in pre_raw.split("."):
        if ident.isdigit():
            parts.append((0, int(ident), ""))
        else:
            parts.append((1, 0, ident))
    return (major, minor, patch, tuple(parts))


def is_prerelease(raw: str) -> bool:
    parsed = parse_semver(raw)
    return parsed is not None and len(parsed[3]) > 0


def compare_semver(left: str, right: str) -> int:
    """Compare two SemVer 2.0.0 strings returning -1, 0, or 1."""
    pl = parse_semver(left)
    pr = parse_semver(right)
    if pl is None or pr is None:
        raise ValueError(f"Invalid SemVer comparison: {left!r} vs {right!r}")
    if pl[:3] != pr[:3]:
        return -1 if pl[:3] < pr[:3] else 1
    l_pre, r_pre = pl[3], pr[3]
    if not l_pre and not r_pre:
        return 0
    if not l_pre:
        return 1
    if not r_pre:
        return -1
    if l_pre == r_pre:
        return 0
    return -1 if l_pre < r_pre else 1


def semver_sort_key(raw: str) -> tuple[int, int, int, int, tuple[tuple[int, int, str], ...]]:
    """Total sort key matching SemVer 2.0.0 precedence."""
    parsed = parse_semver(raw)
    if parsed is None:
        raise ValueError(f"Invalid SemVer: {raw!r}")
    major, minor, patch, pre = parsed
    is_stable = 1 if not pre else 0
    return (major, minor, patch, is_stable, pre)


def parse_iso_utc(raw: str | None) -> datetime | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    text = raw.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(text)
    except ValueError:
        return None
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def version_in_osv_affected(version: str, affected_entries: Sequence[Mapping[str, Any]], crate_names: set[str]) -> bool:
    """Return True iff SemVer `version` is affected by any matching crates.io OSV entry."""
    if parse_semver(version) is None:
        return False
    for entry in affected_entries:
        pkg = entry.get("package")
        if not isinstance(pkg, Mapping):
            continue
        if pkg.get("ecosystem") != "crates.io":
            continue
        if str(pkg.get("name", "")) not in crate_names:
            continue
        explicit_versions = entry.get("versions")
        if isinstance(explicit_versions, list) and version in explicit_versions:
            return True
        for rng in entry.get("ranges", ()):
            if not isinstance(rng, Mapping) or rng.get("type") != "SEMVER":
                continue
            events = rng.get("events", ())
            if not isinstance(events, list):
                continue
            introduced_list: list[str] = []
            fixed_list: list[str] = []
            last_affected_list: list[str] = []
            for ev in events:
                if not isinstance(ev, Mapping):
                    continue
                if "introduced" in ev:
                    intro = str(ev["introduced"])
                    if parse_semver(intro) is not None:
                        introduced_list.append(intro)
                elif "fixed" in ev:
                    fixed = str(ev["fixed"])
                    if parse_semver(fixed) is not None:
                        fixed_list.append(fixed)
                elif "last_affected" in ev:
                    la = str(ev["last_affected"])
                    if parse_semver(la) is not None:
                        last_affected_list.append(la)
            # Per OSV SemVer spec (order-independent): v is affected iff there exists
            # introduced i <= v with no fixed f in (i, v] and no last_affected l in [i, v).
            for intro in introduced_list:
                if compare_semver(version, intro) < 0:
                    continue
                blocked_by_fix = any(
                    compare_semver(f, intro) > 0 and compare_semver(f, version) <= 0
                    for f in fixed_list
                )
                blocked_by_la = any(
                    compare_semver(la, intro) >= 0 and compare_semver(la, version) < 0
                    for la in last_affected_list
                )
                if not blocked_by_fix and not blocked_by_la:
                    return True
    return False


def extract_fixed_versions(affected_entries: Sequence[Mapping[str, Any]], crate_names: set[str]) -> list[str]:
    fixed: set[str] = set()
    for entry in affected_entries:
        pkg = entry.get("package")
        if not isinstance(pkg, Mapping):
            continue
        if pkg.get("ecosystem") != "crates.io" or str(pkg.get("name", "")) not in crate_names:
            continue
        for rng in entry.get("ranges", ()):
            if not isinstance(rng, Mapping) or rng.get("type") != "SEMVER":
                continue
            for ev in rng.get("events", ()):
                if isinstance(ev, Mapping) and "fixed" in ev:
                    val = str(ev["fixed"]).strip()
                    if val:
                        fixed.add(val)
    return sorted(fixed, key=lambda v: semver_sort_key(v) if parse_semver(v) is not None else (0, 0, 0, 0, ()))


def extract_matching_crates(affected_entries: Sequence[Mapping[str, Any]], crate_names: set[str]) -> list[str]:
    matched: set[str] = set()
    for entry in affected_entries:
        pkg = entry.get("package")
        if not isinstance(pkg, Mapping):
            continue
        if pkg.get("ecosystem") == "crates.io" and str(pkg.get("name", "")) in crate_names:
            matched.add(str(pkg["name"]))
    return sorted(matched)


def extract_informational_kind(vuln: Mapping[str, Any], crate_names: set[str]) -> str | None:
    db_top = vuln.get("database_specific")
    if isinstance(db_top, Mapping):
        info = db_top.get("informational")
        if isinstance(info, str) and info.strip():
            return info.strip().lower()
    for entry in vuln.get("affected", ()):
        if not isinstance(entry, Mapping):
            continue
        pkg = entry.get("package")
        if isinstance(pkg, Mapping) and pkg.get("ecosystem") == "crates.io" and str(pkg.get("name", "")) in crate_names:
            db_aff = entry.get("database_specific")
            if isinstance(db_aff, Mapping):
                info = db_aff.get("informational")
                if isinstance(info, str) and info.strip():
                    return info.strip().lower()
    return None


def deduplicate_osv_vulns(
    raw_vulns: Sequence[Mapping[str, Any]],
    crate_names: Sequence[str],
    *,
    window_start_iso: str,
    window_end_iso: str,
    excluded_informational: frozenset[str],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Merge aliased OSV records via Union-Find into canonical unique incidents.

    Returns `(kept_advisories, excluded_records)`.
    """
    crate_set = set(crate_names)
    win_start = parse_iso_utc(window_start_iso)
    win_end = parse_iso_utc(window_end_iso)
    if win_start is None or win_end is None:
        raise ValueError("Invalid window ISO timestamps")

    # Deduplicate exact duplicate vuln IDs first (multi-crate queries can return same ID).
    by_id: dict[str, Mapping[str, Any]] = {}
    for v in raw_vulns:
        vid = str(v.get("id", "")).strip()
        if vid and vid not in by_id:
            by_id[vid] = v

    parent: dict[str, str] = {}

    def find(x: str) -> str:
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: str, b: str) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    for vid, v in sorted(by_id.items()):
        find(vid)
        for alias in v.get("aliases", ()):
            if isinstance(alias, str) and alias.strip():
                union(vid, alias.strip())

    groups: dict[str, list[str]] = {}
    for vid in sorted(by_id.keys()):
        groups.setdefault(find(vid), []).append(vid)

    kept: list[dict[str, Any]] = []
    excluded: list[dict[str, Any]] = []

    for root_key in sorted(groups.keys()):
        member_ids = sorted(groups[root_key])
        members = [by_id[mid] for mid in member_ids]
        all_ids: set[str] = set(member_ids)
        for m in members:
            for alias in m.get("aliases", ()):
                if isinstance(alias, str) and alias.strip():
                    all_ids.add(alias.strip())

        rustsec_ids = sorted(x for x in all_ids if x.startswith("RUSTSEC-"))
        ghsa_ids = sorted(x for x in all_ids if x.startswith("GHSA-"))
        cve_ids = sorted(x for x in all_ids if x.startswith("CVE-"))
        canonical_id = (
            rustsec_ids[0]
            if rustsec_ids
            else (ghsa_ids[0] if ghsa_ids else sorted(all_ids)[0])
        )

        pub_dts: list[tuple[datetime, str]] = []
        for m in members:
            raw_pub = m.get("published")
            dt = parse_iso_utc(raw_pub)
            if dt is not None:
                pub_dts.append((dt, dt.strftime("%Y-%m-%dT%H:%M:%SZ")))
        if not pub_dts:
            excluded.append(
                {
                    "canonical_id": canonical_id,
                    "member_osv_ids": member_ids,
                    "reason": "MISSING_PUBLISHED_TIMESTAMP",
                }
            )
            continue
        pub_dts.sort(key=lambda pair: pair[0])
        earliest_dt, earliest_iso = pub_dts[0]

        if not (win_start <= earliest_dt <= win_end):
            excluded.append(
                {
                    "canonical_id": canonical_id,
                    "member_osv_ids": member_ids,
                    "published_at": earliest_iso,
                    "reason": "OUTSIDE_TIME_WINDOW",
                }
            )
            continue

        info_kinds = sorted(
            {
                k
                for m in members
                for k in (extract_informational_kind(m, crate_set),)
                if k is not None
            }
        )
        if any(k in excluded_informational for k in info_kinds):
            excluded.append(
                {
                    "canonical_id": canonical_id,
                    "member_osv_ids": member_ids,
                    "published_at": earliest_iso,
                    "informational_kinds": info_kinds,
                    "reason": "EXCLUDED_INFORMATIONAL_NOTICE",
                }
            )
            continue

        combined_affected: list[dict[str, Any]] = []
        for m in members:
            for aff in m.get("affected", ()):
                if not isinstance(aff, Mapping):
                    continue
                pkg = aff.get("package")
                if isinstance(pkg, Mapping) and pkg.get("ecosystem") == "crates.io" and str(pkg.get("name", "")) in crate_set:
                    clean_ranges: list[dict[str, Any]] = []
                    for rng in aff.get("ranges", ()):
                        if isinstance(rng, Mapping) and rng.get("type") == "SEMVER":
                            clean_events = [
                                {str(ek): str(ev) for ek, ev in e.items()}
                                for e in rng.get("events", ())
                                if isinstance(e, Mapping)
                            ]
                            clean_ranges.append({"type": "SEMVER", "events": clean_events})
                    clean_versions = [
                        str(x) for x in aff.get("versions", ()) if isinstance(x, str)
                    ]
                    combined_affected.append(
                        {
                            "package": {
                                "ecosystem": "crates.io",
                                "name": str(pkg["name"]),
                            },
                            "ranges": clean_ranges,
                            "versions": clean_versions,
                        }
                    )

        matched_crates = extract_matching_crates(combined_affected, crate_set)
        if not matched_crates:
            excluded.append(
                {
                    "canonical_id": canonical_id,
                    "member_osv_ids": member_ids,
                    "published_at": earliest_iso,
                    "reason": "NO_MATCHING_CRATE_IN_AFFECTED",
                }
            )
            continue

        fixed_versions = extract_fixed_versions(combined_affected, crate_set)
        summary = ""
        for m in members:
            s = m.get("summary")
            if isinstance(s, str) and s.strip():
                summary = s.strip()
                break

        ref_urls: list[str] = []
        seen_urls: set[str] = set()
        for m in members:
            for ref in m.get("references", ()):
                if isinstance(ref, Mapping) and isinstance(ref.get("url"), str):
                    u = ref["url"].strip()
                    if u and u not in seen_urls:
                        seen_urls.add(u)
                        ref_urls.append(u)

        primary_url = (
            f"https://rustsec.org/advisories/{rustsec_ids[0]}"
            if rustsec_ids
            else f"https://osv.dev/vulnerability/{canonical_id}"
        )
        kept.append(
            {
                "canonical_id": canonical_id,
                "osv_url": f"https://osv.dev/vulnerability/{canonical_id}",
                "primary_url": primary_url,
                "member_osv_ids": member_ids,
                "rustsec_ids": rustsec_ids,
                "ghsa_ids": ghsa_ids,
                "cve_ids": cve_ids,
                "published_at": earliest_iso,
                "informational_kinds": info_kinds,
                "matched_crates": matched_crates,
                "fixed_versions": fixed_versions,
                "summary": summary,
                "reference_urls": ref_urls[:10],
                "affected": combined_affected,
            }
        )

    kept.sort(key=lambda item: (item["published_at"], item["canonical_id"]))
    return kept, excluded


def parse_tag_version(tag_name: str, crate_names: Sequence[str], single_crate_repo: bool) -> tuple[str, str] | None:
    """Match a git tag name to `(crate_name_or_wildcard, semver_str)` using exact patterns."""
    t = tag_name.strip()
    if not t:
        return None
    # Exact crate-prefixed patterns first (e.g. tokio-1.32.0, actix-http-v3.2.0, cargo/0.70.0)
    t_lower = t.lower()
    for crate in crate_names:
        cl = crate.lower()
        for sep in ("-v", "-", "/v", "/"):
            prefix = f"{cl}{sep}"
            if t_lower.startswith(prefix):
                cand = t[len(prefix):]
                if parse_semver(cand) is not None:
                    return (crate, cand)
    # Generic repo-level tag patterns (v1.2.3, 1.2.3, v/1.2.3)
    for prefix in ("v/", "v", ""):
        if prefix and not t.startswith(prefix):
            continue
        cand = t[len(prefix):]
        if parse_semver(cand) is not None:
            default_crate = crate_names[0] if single_crate_repo else "*"
            return (default_crate, cand)
    return None


def parse_ls_remote_tags(stdout_text: str) -> dict[str, str]:
    """Parse `git ls-remote --tags` output, peeling annotated `^{}` tags to commit SHAs."""
    direct: dict[str, str] = {}
    peeled: dict[str, str] = {}
    for line in stdout_text.splitlines():
        parts = line.strip().split()
        if len(parts) != 2:
            continue
        sha, ref = parts[0], parts[1]
        if not ref.startswith("refs/tags/"):
            continue
        tag = ref[len("refs/tags/"):]
        if tag.endswith("^{}"):
            peeled[tag[:-3]] = sha
        else:
            direct[tag] = sha
    merged: dict[str, str] = {}
    for tag, sha in direct.items():
        merged[tag] = peeled.get(tag, sha)
    return merged


def select_candidate_affected_tags(
    tags_to_sha: Mapping[str, str],
    advisory: Mapping[str, Any],
    repo_crate_names: Sequence[str],
    max_tags: int,
) -> list[dict[str, str]]:
    """Deterministically select up to `max_tags` most recent affected tags for an advisory."""
    adv_crates = set(advisory["matched_crates"])
    single_crate = len(repo_crate_names) == 1
    matches: list[tuple[tuple[int, int, int, int, tuple[tuple[int, int, str], ...]], str, str, str]] = []
    for tag_name, commit_sha in tags_to_sha.items():
        parsed = parse_tag_version(tag_name, repo_crate_names, single_crate)
        if parsed is None:
            continue
        tag_crate, ver = parsed
        if tag_crate != "*" and tag_crate not in adv_crates:
            continue
        if version_in_osv_affected(ver, advisory["affected"], adv_crates):
            # Prefer stable releases over prereleases, then highest SemVer, then tag name
            skey = semver_sort_key(ver)
            matches.append((skey, tag_name, ver, commit_sha))

    # Sort: stable first, then highest SemVer descending, then tag_name ascending for determinism.
    matches.sort(key=lambda item: (0 if not is_prerelease(item[2]) else 1, item[1]))
    stable_matches = [m for m in matches if not is_prerelease(m[2])]
    pre_matches = [m for m in matches if is_prerelease(m[2])]
    stable_matches.sort(key=lambda item: item[0], reverse=True)
    pre_matches.sort(key=lambda item: item[0], reverse=True)
    ordered = [*stable_matches, *pre_matches][:max_tags]
    return [
        {"tag_name": tag_name, "version": ver, "commit_sha": sha}
        for _, tag_name, ver, sha in ordered
    ]


def classify_pre_disclosure_ci(
    *,
    commit_date_iso: str | None,
    advisory_published_iso: str,
    check_runs: Sequence[Mapping[str, Any]],
    commit_statuses: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Classify pre-disclosure CI status strictly prior to `advisory_published_iso`."""
    adv_dt = parse_iso_utc(advisory_published_iso)
    commit_dt = parse_iso_utc(commit_date_iso)
    if adv_dt is None:
        raise ValueError(f"Invalid advisory published_at: {advisory_published_iso!r}")

    if commit_dt is None:
        return {
            "ci_verdict": "MISSING_COMMIT_DATE",
            "commit_before_disclosure": False,
            "pre_disclosure_success_count": 0,
            "pre_disclosure_failure_count": 0,
            "conclusion_counts": {},
            "sample_passing_urls": [],
        }
    if commit_dt >= adv_dt:
        return {
            "ci_verdict": "COMMIT_NOT_BEFORE_DISCLOSURE",
            "commit_before_disclosure": False,
            "pre_disclosure_success_count": 0,
            "pre_disclosure_failure_count": 0,
            "conclusion_counts": {},
            "sample_passing_urls": [],
        }

    conclusion_counts: dict[str, int] = {}
    pre_success = 0
    pre_failure = 0
    sample_passing_urls: list[str] = []
    post_disclosure_ignored = 0

    for cr in check_runs:
        completed_at = parse_iso_utc(cr.get("completed_at") or cr.get("started_at"))
        if completed_at is None or completed_at >= adv_dt:
            post_disclosure_ignored += 1
            continue
        status = str(cr.get("status") or "").lower()
        concl = str(cr.get("conclusion") or "none").lower()
        key = f"check_run:{concl}"
        conclusion_counts[key] = conclusion_counts.get(key, 0) + 1
        if status == "completed" and concl == "success":
            pre_success += 1
            url = cr.get("html_url")
            if isinstance(url, str) and url.strip() and len(sample_passing_urls) < 5:
                sample_passing_urls.append(url.strip())
        elif concl in _FAILURE_CONCLUSIONS:
            pre_failure += 1

    for st in commit_statuses:
        created_at = parse_iso_utc(st.get("created_at") or st.get("updated_at"))
        if created_at is None or created_at >= adv_dt:
            post_disclosure_ignored += 1
            continue
        state = str(st.get("state") or "none").lower()
        key = f"commit_status:{state}"
        conclusion_counts[key] = conclusion_counts.get(key, 0) + 1
        if state == "success":
            pre_success += 1
            url = st.get("target_url")
            if isinstance(url, str) and url.strip() and len(sample_passing_urls) < 5:
                sample_passing_urls.append(url.strip())
        elif state in _FAILURE_STATUS_STATES:
            pre_failure += 1

    if pre_success >= 1 and pre_failure == 0:
        verdict = "VERIFIED_OLD_CI_PASS"
    elif pre_failure > 0:
        verdict = "PRE_DISCLOSURE_CI_HAD_FAILURES"
    else:
        verdict = "NO_RETAINED_CI_RECORD"

    return {
        "ci_verdict": verdict,
        "commit_before_disclosure": True,
        "pre_disclosure_success_count": pre_success,
        "pre_disclosure_failure_count": pre_failure,
        "post_disclosure_checks_ignored": post_disclosure_ignored,
        "conclusion_counts": dict(sorted(conclusion_counts.items())),
        "sample_passing_urls": sample_passing_urls,
    }


def match_noise_labels(repo_label_names: Sequence[str], allowed_lower: frozenset[str]) -> list[str]:
    """Return sorted exact repo label names matching the pre-registered noise label set."""
    matched: list[str] = []
    for name in repo_label_names:
        if name.strip().lower() in allowed_lower:
            matched.append(name)
    return sorted(set(matched))


def compute_local_window(published_iso: str, half_window_days: int, min_date: str, max_date: str) -> tuple[str, str]:
    """Return clipped `(start_yyyy_mm_dd, end_yyyy_mm_dd)` around advisory disclosure."""
    dt = parse_iso_utc(published_iso)
    if dt is None:
        raise ValueError(f"Invalid published_iso: {published_iso!r}")
    min_dt = datetime.fromisoformat(min_date + "T00:00:00+00:00")
    max_dt = datetime.fromisoformat(max_date + "T23:59:59+00:00")
    lo = max(min_dt, dt - timedelta(days=half_window_days))
    hi = min(max_dt, dt + timedelta(days=half_window_days))
    return (lo.strftime("%Y-%m-%d"), hi.strftime("%Y-%m-%d"))


def _http_post_json(url: str, payload: Mapping[str, Any], timeout_s: int = 30) -> dict[str, Any]:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json", "User-Agent": "meta-revision-contact2-v1"},
        method="POST",
    )
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=timeout_s) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except (urllib.error.URLError, TimeoutError, json.JSONDecodeError):
            if attempt == 3:
                raise
            time.sleep(5 * (attempt + 1))
    raise RuntimeError("unreachable retry exhaustion")


def _gh_api_json(endpoint: str, *, params: Mapping[str, str] | None = None, is_search: bool = False) -> Any:
    cmd = ["gh", "api", "-X", "GET", endpoint]
    if params:
        for k, v in sorted(params.items()):
            cmd.extend(["-f", f"{k}={v}"])
    for attempt in range(5):
        if is_search:
            # Strict integer sleep to stay below GitHub 30 req/min Search API cap.
            time.sleep(3)
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode == 0:
            return json.loads(proc.stdout)
        err = (proc.stderr or "") + (proc.stdout or "")
        if ("403" in err or "429" in err or "rate limit" in err.lower()) and attempt < 4:
            time.sleep(15 * (attempt + 1))
            continue
        if "404" in err:
            return None
        raise RuntimeError(f"gh api failed ({endpoint}): {err.strip()[:400]}")
    raise RuntimeError(f"gh api retries exhausted ({endpoint})")


def _fetch_all_tags(github_repo: str) -> dict[str, str]:
    proc = subprocess.run(
        ["git", "ls-remote", "--tags", f"https://github.com/{github_repo}.git"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git ls-remote failed for {github_repo}: {proc.stderr.strip()[:300]}")
    return parse_ls_remote_tags(proc.stdout)


def _fetch_all_check_runs(github_repo: str, commit_sha: str) -> list[dict[str, Any]]:
    all_runs: list[dict[str, Any]] = []
    page = 1
    while True:
        data = _gh_api_json(
            f"/repos/{github_repo}/commits/{commit_sha}/check-runs",
            params={"per_page": "100", "page": str(page)},
        )
        if not isinstance(data, Mapping):
            break
        batch = data.get("check_runs", [])
        if not isinstance(batch, list) or not batch:
            break
        for cr in batch:
            if isinstance(cr, Mapping):
                all_runs.append(
                    {
                        "name": str(cr.get("name") or ""),
                        "status": str(cr.get("status") or ""),
                        "conclusion": None if cr.get("conclusion") is None else str(cr.get("conclusion")),
                        "started_at": cr.get("started_at"),
                        "completed_at": cr.get("completed_at"),
                        "html_url": cr.get("html_url"),
                    }
                )
        total = int(data.get("total_count", len(all_runs)))
        if len(all_runs) >= total or len(batch) < 100 or page >= 10:
            break
        page += 1
    return all_runs


def _fetch_commit_statuses(github_repo: str, commit_sha: str) -> list[dict[str, Any]]:
    data = _gh_api_json(f"/repos/{github_repo}/commits/{commit_sha}/status")
    if not isinstance(data, Mapping):
        return []
    out: list[dict[str, Any]] = []
    for st in data.get("statuses", ()):
        if isinstance(st, Mapping):
            out.append(
                {
                    "context": str(st.get("context") or ""),
                    "state": str(st.get("state") or ""),
                    "created_at": st.get("created_at"),
                    "updated_at": st.get("updated_at"),
                    "target_url": st.get("target_url"),
                }
            )
    return out


def _fetch_repo_labels(github_repo: str) -> list[str]:
    names: list[str] = []
    page = 1
    while True:
        data = _gh_api_json(
            f"/repos/{github_repo}/labels",
            params={"per_page": "100", "page": str(page)},
        )
        if not isinstance(data, list) or not data:
            break
        for item in data:
            if isinstance(item, Mapping) and isinstance(item.get("name"), str):
                names.append(item["name"])
        if len(data) < 100 or page >= 5:
            break
        page += 1
    return sorted(set(names))


def _search_issue_count(query: str, *, sample_limit: int = 0) -> dict[str, Any]:
    per_page = max(1, min(10, sample_limit)) if sample_limit > 0 else 1
    data = _gh_api_json(
        "/search/issues",
        params={"q": query, "per_page": str(per_page), "sort": "created", "order": "desc"},
        is_search=True,
    )
    if not isinstance(data, Mapping):
        raise RuntimeError(f"Unexpected search response for query: {query}")
    samples: list[dict[str, Any]] = []
    if sample_limit > 0:
        for item in data.get("items", ())[:sample_limit]:
            if isinstance(item, Mapping):
                samples.append(
                    {
                        "number": int(item.get("number", 0)),
                        "html_url": str(item.get("html_url") or ""),
                        "created_at": str(item.get("created_at") or ""),
                        "state_reason": None if item.get("state_reason") is None else str(item.get("state_reason")),
                        "labels": sorted(
                            str(lb.get("name"))
                            for lb in item.get("labels", ())
                            if isinstance(lb, Mapping) and isinstance(lb.get("name"), str)
                        ),
                    }
                )
    return {
        "query": query,
        "total_count": int(data.get("total_count", 0)),
        "incomplete_results": bool(data.get("incomplete_results", True)),
        "samples": samples,
    }


def collect_live_supply(pool_path: Path = POOL_PATH) -> dict[str, Any]:
    """Collect live public OSV + GitHub CI + GitHub issue-noise supply across the frozen pool."""
    pool = loads_strict_json(pool_path.read_text(encoding="utf-8"))
    win = pool["window"]
    start_date = str(win["start_date"])
    end_date = str(win["end_date"])
    start_iso = str(win["start_iso"])
    end_iso = str(win["end_iso"])
    half_days = int(win["advisory_local_half_window_days"])
    max_tags = int(pool["gate0_thresholds"]["max_affected_tags_checked_per_advisory"])
    excluded_info = frozenset(str(x).lower() for x in pool["excluded_informational_types"])
    allowed_noise_labels = frozenset(str(x).lower() for x in pool["noise_label_exact_matches"])

    collected_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    repo_records: list[dict[str, Any]] = []

    for repo_cfg in pool["repos"]:
        repo_id = str(repo_cfg["repo_id"])
        gh_repo = str(repo_cfg["github_repo"])
        crate_names = [str(c) for c in repo_cfg["crate_names"]]
        print(f"[fetch_contact2] {repo_id} ({gh_repo}, crates={crate_names})", file=sys.stderr, flush=True)

        # 1. Original (b): OSV query for every pre-registered crate in this repo.
        raw_osv_vulns: list[Mapping[str, Any]] = []
        osv_raw_counts_by_crate: dict[str, int] = {}
        for crate in crate_names:
            resp = _http_post_json(
                OSV_QUERY_URL,
                {"package": {"name": crate, "ecosystem": "crates.io"}},
            )
            vulns = resp.get("vulns", [])
            if not isinstance(vulns, list):
                vulns = []
            osv_raw_counts_by_crate[crate] = len(vulns)
            raw_osv_vulns.extend(v for v in vulns if isinstance(v, Mapping))

        kept_advs, excluded_advs = deduplicate_osv_vulns(
            raw_osv_vulns,
            crate_names,
            window_start_iso=start_iso,
            window_end_iso=end_iso,
            excluded_informational=excluded_info,
        )

        # 2. Original (a): fetch complete git tags once per repo, then inspect affected tags per advisory.
        tags_to_sha = _fetch_all_tags(gh_repo)
        advisory_audits: list[dict[str, Any]] = []
        for adv in kept_advs:
            cand_tags = select_candidate_affected_tags(tags_to_sha, adv, crate_names, max_tags=max_tags)
            tag_checks: list[dict[str, Any]] = []
            chosen_pass_tag: dict[str, Any] | None = None
            for ct in cand_tags:
                sha = ct["commit_sha"]
                commit_obj = _gh_api_json(f"/repos/{gh_repo}/commits/{sha}")
                commit_date_iso = None
                commit_html_url = f"https://github.com/{gh_repo}/commit/{sha}"
                if isinstance(commit_obj, Mapping):
                    c_inner = commit_obj.get("commit")
                    if isinstance(c_inner, Mapping):
                        committer = c_inner.get("committer") or c_inner.get("author")
                        if isinstance(committer, Mapping):
                            commit_date_iso = committer.get("date")
                    if isinstance(commit_obj.get("html_url"), str):
                        commit_html_url = commit_obj["html_url"]
                check_runs = _fetch_all_check_runs(gh_repo, sha)
                statuses = _fetch_commit_statuses(gh_repo, sha)
                ci_res = classify_pre_disclosure_ci(
                    commit_date_iso=commit_date_iso,
                    advisory_published_iso=adv["published_at"],
                    check_runs=check_runs,
                    commit_statuses=statuses,
                )
                row = {
                    "tag_name": ct["tag_name"],
                    "version": ct["version"],
                    "commit_sha": sha,
                    "commit_date": commit_date_iso,
                    "commit_html_url": commit_html_url,
                    "total_check_runs_fetched": len(check_runs),
                    "total_commit_statuses_fetched": len(statuses),
                    **ci_res,
                }
                tag_checks.append(row)
                if chosen_pass_tag is None and ci_res["ci_verdict"] == "VERIFIED_OLD_CI_PASS":
                    chosen_pass_tag = row
                    break

            advisory_audits.append(
                {
                    "advisory": adv,
                    "candidate_tags_found": len(cand_tags),
                    "tags_checked": tag_checks,
                    "original_a_verified": chosen_pass_tag is not None,
                    "verified_pre_disclosure_tag": chosen_pass_tag,
                    "local_window_noise": None,
                }
            )

        # 3. Original (c): Repo-level noise / DoS counts in exact window.
        repo_labels = _fetch_repo_labels(gh_repo)
        matched_noise_labels = match_noise_labels(repo_labels, allowed_noise_labels)
        q_total = _search_issue_count(f"repo:{gh_repo} is:issue created:{start_date}..{end_date}")
        q_closed = _search_issue_count(f"repo:{gh_repo} is:issue is:closed created:{start_date}..{end_date}")
        q_not_planned = _search_issue_count(
            f"repo:{gh_repo} is:issue is:closed reason:not-planned created:{start_date}..{end_date}",
            sample_limit=5,
        )
        q_completed = _search_issue_count(
            f"repo:{gh_repo} is:issue is:closed reason:completed created:{start_date}..{end_date}"
        )

        label_noise_details: list[dict[str, Any]] = []
        extra_counts: list[int] = []
        any_incomplete = (
            q_total["incomplete_results"]
            or q_closed["incomplete_results"]
            or q_not_planned["incomplete_results"]
            or q_completed["incomplete_results"]
        )
        for lbl in matched_noise_labels:
            safe_lbl = lbl.replace('"', '\\"')
            q_lbl_all = _search_issue_count(
                f'repo:{gh_repo} is:issue is:closed label:"{safe_lbl}" created:{start_date}..{end_date}'
            )
            q_lbl_extra = _search_issue_count(
                f'repo:{gh_repo} is:issue is:closed -reason:not-planned label:"{safe_lbl}" created:{start_date}..{end_date}'
            )
            any_incomplete = any_incomplete or q_lbl_all["incomplete_results"] or q_lbl_extra["incomplete_results"]
            extra_counts.append(q_lbl_extra["total_count"])
            label_noise_details.append(
                {
                    "label": lbl,
                    "closed_with_label": q_lbl_all["total_count"],
                    "closed_with_label_excluding_not_planned": q_lbl_extra["total_count"],
                    "incomplete_results": q_lbl_all["incomplete_results"] or q_lbl_extra["incomplete_results"],
                }
            )

        not_planned_n = q_not_planned["total_count"]
        noise_union_lower = not_planned_n + (max(extra_counts) if extra_counts else 0)
        noise_union_upper = not_planned_n + sum(extra_counts)

        # 4. Advisory-aligned local ±180d window noise counts for advisories passing (a)+(b).
        for audit in advisory_audits:
            if not audit["original_a_verified"]:
                continue
            loc_start, loc_end = compute_local_window(
                audit["advisory"]["published_at"], half_days, start_date, end_date
            )
            loc_total = _search_issue_count(f"repo:{gh_repo} is:issue created:{loc_start}..{loc_end}")
            loc_np = _search_issue_count(
                f"repo:{gh_repo} is:issue is:closed reason:not-planned created:{loc_start}..{loc_end}",
                sample_limit=3,
            )
            audit["local_window_noise"] = {
                "start_date": loc_start,
                "end_date": loc_end,
                "total_issues": loc_total["total_count"],
                "closed_not_planned": loc_np["total_count"],
                "incomplete_results": loc_total["incomplete_results"] or loc_np["incomplete_results"],
                "sample_not_planned_issues": loc_np["samples"],
            }

        repo_records.append(
            {
                "repo_id": repo_id,
                "github_repo": gh_repo,
                "crate_names": crate_names,
                "category": str(repo_cfg["category"]),
                "total_git_tags_fetched": len(tags_to_sha),
                "osv_raw_counts_by_crate": osv_raw_counts_by_crate,
                "in_window_advisories_count": len(kept_advs),
                "excluded_advisories_count": len(excluded_advs),
                "excluded_advisories": excluded_advs,
                "advisory_audits": advisory_audits,
                "repo_window_noise": {
                    "start_date": start_date,
                    "end_date": end_date,
                    "total_issues": q_total["total_count"],
                    "closed_issues": q_closed["total_count"],
                    "closed_not_planned": not_planned_n,
                    "closed_completed": q_completed["total_count"],
                    "matched_noise_labels": matched_noise_labels,
                    "label_noise_details": label_noise_details,
                    "noise_strict_not_planned": not_planned_n,
                    "noise_union_lower": noise_union_lower,
                    "noise_union_upper": noise_union_upper,
                    "any_incomplete_results": any_incomplete,
                    "sample_not_planned_issues": q_not_planned["samples"],
                },
            }
        )

    pool_sha256 = hashlib.sha256(pool_path.read_bytes()).hexdigest()
    body: dict[str, Any] = {
        "schema": SNAPSHOT_SCHEMA,
        "benchmark_id": str(pool["benchmark_id"]),
        "standing": "external-world",
        "collected_at_utc": collected_at,
        "pool_sha256": pool_sha256,
        "window": dict(win),
        "repos": repo_records,
    }
    body["snapshot_sha256"] = canonical_sha256(body)
    return body


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Collect public external-world supply for META-REV-CONTACT2-V1 ($0)."
    )
    parser.add_argument(
        "--pool",
        default=str(POOL_PATH),
        help="Path to frozen repo_pool_contact2_v1.json.",
    )
    parser.add_argument(
        "--output",
        default=str(DEFAULT_OUTPUT_PATH),
        help="Path to write strict no-float JSON snapshot.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    snapshot = collect_live_supply(Path(args.pool))
    out_path = Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(snapshot, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    # Verify emitted JSON is strictly float-free before finishing.
    loads_strict_json(rendered)
    out_path.write_text(rendered, encoding="utf-8")
    print(
        f"[META-REV-CONTACT2-V1] collected repos={len(snapshot['repos'])} "
        f"snapshot_sha256={snapshot['snapshot_sha256']} output={out_path}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
