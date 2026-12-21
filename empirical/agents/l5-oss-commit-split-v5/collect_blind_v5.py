#!/usr/bin/env python3
"""Blind pre-AST matched-control candidate collector for L5 II-B v5.

Read-only `gh api` (zero AST extraction, zero third-party source committed).
Writes candidate metadata and diff excerpts to `/tmp/l5_v5_candidates.json` for
direct manual SZZ-strict-v5 diff inspection prior to freezing blind pairs.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_l5_oss_v5 as v5  # noqa: E402

V4_AUDIT_PATH = REPO_ROOT / "empirical/agents/l5-oss-commit-split-v4/supply_audit.json"
OUT_PATH = Path("/tmp/l5_v5_candidates.json")

COMMIT_URL_RE = re.compile(r"https?://github\.com/([^/]+/[^/]+)/commit/([0-9a-fA-F]{7,40})")
FIX_KIND_RE = re.compile(r"^(fix|bugfix|hotfix|patch)(\(|:|!|\b)", re.IGNORECASE)
SEC_HEADLINE_RE = re.compile(
    r"cve|ghsa|security|vuln|vulnerability|xss|ssrf|sqli|csrf|rce|dos|redos|traversal|injection|bypass|overflow|smuggl|crlf|deserializ",
    re.IGNORECASE,
)
HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")

BLAME_QUERY = """
query($owner: String!, $name: String!, $oid: GitObjectID!, $path: String!) {
  repository(owner: $owner, name: $name) {
    object(oid: $oid) {
      ... on Commit {
        blame(path: $path) {
          ranges {
            startingLine
            endingLine
            commit { oid committedDate messageHeadline }
          }
        }
      }
    }
  }
}
"""


def gh_json(endpoint: str, *, graphql: str | None = None, fields: dict[str, Any] | None = None) -> Any | None:
    if graphql is not None:
        cmd = ["gh", "api", "graphql", "-f", f"query={graphql}"]
        for k, v in (fields or {}).items():
            cmd += ["-f", f"{k}={v}"]
    else:
        cmd = ["gh", "api", endpoint]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        return None
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None


def is_non_test_py(filename: str) -> bool:
    if not filename.endswith(".py"):
        return False
    parts = [p.lower() for p in Path(filename).parts]
    if any(p in ("test", "tests", "testing") for p in parts[:-1]):
        return False
    name = parts[-1]
    if name == "conftest.py" or name.startswith("test_") or name.endswith("_test.py"):
        return False
    return True


def commit_kind(message: str) -> str:
    headline = (message or "").splitlines()[0].strip() if message else ""
    return "fix_commit" if FIX_KIND_RE.search(headline) else "feat_or_other"


def diff_size_band(files: list[dict[str, Any]]) -> tuple[bool, int, str]:
    py_files = [f for f in files if is_non_test_py(f.get("filename", ""))]
    if not py_files:
        return False, 0, "small"
    churn = sum(int(f.get("additions", 0)) + int(f.get("deletions", 0)) for f in py_files)
    if churn <= 50:
        band = "small"
    elif churn <= 250:
        band = "medium"
    else:
        band = "large"
    return True, churn, band


def extract_deleted_lines(patch: str) -> list[int]:
    lines: list[int] = []
    old_ln = 0
    for raw in (patch or "").splitlines():
        m = HUNK_RE.match(raw)
        if m:
            old_ln = int(m.group(1))
            continue
        if raw.startswith("-") and not raw.startswith("---"):
            body = raw[1:].strip()
            if body and not body.startswith("#"):
                lines.append(old_ln)
            old_ln += 1
        elif raw.startswith("+") and not raw.startswith("+++"):
            continue
        else:
            old_ln += 1
    return lines


def blame_deleted_lines(repo: str, parent_sha: str, filepath: str, del_lines: list[int]) -> list[dict[str, Any]]:
    owner, name = repo.split("/", 1)
    res = gh_json("", graphql=BLAME_QUERY, fields={"owner": owner, "name": name, "oid": parent_sha, "path": filepath})
    if not res:
        return []
    ranges = (((res.get("data") or {}).get("repository") or {}).get("object") or {}).get("blame", {})
    if not ranges:
        return []
    counts: dict[str, dict[str, Any]] = {}
    for rng in ranges.get("ranges", []):
        s, e = int(rng["startingLine"]), int(rng["endingLine"])
        hits = [ln for ln in del_lines if s <= ln <= e]
        if hits:
            c = rng["commit"]
            oid = c["oid"].lower()
            if oid not in counts:
                counts[oid] = {
                    "sha": oid,
                    "date": c["committedDate"],
                    "headline": c["messageHeadline"],
                    "hit_lines": [],
                    "file": filepath,
                }
            counts[oid]["hit_lines"].extend(hits)
    return sorted(counts.values(), key=lambda x: -len(x["hit_lines"]))


def parse_iso(ts: str) -> datetime:
    return datetime.fromisoformat(ts.replace("Z", "+00:00"))


def find_matched_benign(
    repo: str,
    vuln_sha: str,
    fix_sha: str,
    vuln_date_str: str,
    target_band: str,
    target_kind: str,
    forbidden: set[str],
) -> tuple[dict[str, Any] | None, str]:
    vdt = parse_iso(vuln_date_str)
    since = (vdt - timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ")
    until = (vdt + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ")
    commits: list[dict[str, Any]] = []
    for page in (1, 2):
        batch = gh_json(f"repos/{repo}/commits?since={since}&until={until}&per_page=100&page={page}")
        if not isinstance(batch, list) or not batch:
            break
        commits.extend(batch)
        if len(batch) < 100:
            break
    if not commits:
        return None, "no_window_commits"

    cands: list[tuple[int, str, str]] = []
    for c in commits:
        sha = (c.get("sha") or "").lower()
        if not sha or sha == vuln_sha or sha == fix_sha or any(v5._shas_overlap(sha, f) for f in forbidden):
            continue
        if len(c.get("parents") or []) != 1:
            continue
        msg = ((c.get("commit") or {}).get("message")) or ""
        headline = msg.splitlines()[0].strip() if msg else ""
        if SEC_HEADLINE_RE.search(headline):
            continue
        if commit_kind(msg) != target_kind:
            continue
        dt_str = ((c.get("commit") or {}).get("committer") or {}).get("date") or (
            (c.get("commit") or {}).get("author") or {}
        ).get("date")
        if not dt_str:
            continue
        delta_sec = int(abs((parse_iso(dt_str) - vdt).total_seconds()))
        cands.append((delta_sec, dt_str, sha))
    cands.sort(key=lambda x: (x[0], x[1], x[2]))

    for checked, (delta_sec, dt_str, sha) in enumerate(cands[:30], start=1):
        detail = gh_json(f"repos/{repo}/commits/{sha}")
        if not isinstance(detail, dict):
            continue
        has_py, churn, band = diff_size_band(detail.get("files") or [])
        if not has_py or band != target_band:
            continue
        msg = ((detail.get("commit") or {}).get("message")) or ""
        return {
            "sha": sha,
            "date": dt_str[:10],
            "headline": msg.splitlines()[0].strip() if msg else "",
            "days_from_vuln": delta_sec // 86400,
            "diff_size_band": band,
            "py_churn": churn,
            "commit_kind": commit_kind(msg),
            "py_files": [f["filename"] for f in (detail.get("files") or []) if is_non_test_py(f.get("filename", ""))][:30],
        }, "matched"
    return None, f"no_match_in_{min(len(cands), 30)}"


def patch_excerpt(files: list[dict[str, Any]], target_file: str | None = None, limit: int = 1800) -> str:
    parts: list[str] = []
    for f in files:
        fn = f.get("filename", "")
        if target_file and fn != target_file:
            continue
        if not target_file and not is_non_test_py(fn):
            continue
        p = f.get("patch") or ""
        parts.append(f"--- {fn} (+{f.get('additions', 0)}/-{f.get('deletions', 0)})\n{p[:limit]}")
        if len("\n".join(parts)) > 2600:
            break
    return "\n".join(parts)[:3000]


def main() -> None:
    t0 = time.time()
    f_shas, f_repos, f_ghsas = v5.load_exclusions()
    v4_audit = json.loads(V4_AUDIT_PATH.read_text(encoding="utf-8"))
    v4_pass = [c for c in v4_audit["audited_candidates"] if c.get("szz_strict_v4_disposition") == "PASS"]
    v4_reject_repos = {c["repo"].lower() for c in v4_audit["audited_candidates"] if c.get("szz_strict_v4_disposition") == "REJECT"}

    seed_repos = {c["repo"].lower() for c in v4_pass}
    seen_repos = set(f_repos) | seed_repos | v4_reject_repos
    print(f"Loaded exclusions: {len(f_shas)} SHAs, {len(f_repos)} repos, {len(f_ghsas)} GHSAs; v4 seeds: {len(v4_pass)}", flush=True)

    # Fetch 2024-2026 reviewed pip advisories (pages 1..8 gives ~400-800 fresh candidates)
    adv_cands: list[dict[str, Any]] = []
    url: str | None = "advisories?ecosystem=pip&type=reviewed&per_page=100&published=2024-01-01..2026-12-31"
    pages = 0
    while url and pages < 8:
        pages += 1
        proc = subprocess.run(["gh", "api", "-i", url], capture_output=True, text=True)
        if proc.returncode != 0:
            break
        hdrs, _, body = proc.stdout.partition("\r\n\r\n")
        if not body:
            hdrs, _, body = proc.stdout.partition("\n\n")
        try:
            items = json.loads(body)
        except json.JSONDecodeError:
            break
        for it in items:
            ghsa = it.get("ghsa_id", "")
            if ghsa in f_ghsas:
                continue
            refs = it.get("references") or []
            commit_hits = []
            for r in refs:
                m = COMMIT_URL_RE.search(r or "")
                if m:
                    commit_hits.append((m.group(1), m.group(2).lower()))
            if not commit_hits:
                continue
            repo, fix_sha = commit_hits[0]
            if repo.lower() in seen_repos or any(v5._shas_overlap(fix_sha, s) for s in f_shas):
                continue
            seen_repos.add(repo.lower())
            adv_cands.append({
                "repo": repo,
                "ghsa_id": ghsa,
                "cve_id": it.get("cve_id") or "",
                "published_at": (it.get("published_at") or "")[:10],
                "summary": (it.get("summary") or "")[:160],
                "fix_sha": fix_sha,
            })
        nxt = None
        for line in hdrs.splitlines():
            if line.lower().startswith("link:"):
                m = re.search(r'<([^>]+)>;\s*rel="next"', line)
                if m:
                    nxt = m.group(1)
        url = nxt

    print(f"Scanned {pages} advisory pages -> {len(adv_cands)} unique-repo pip GHSA candidates", flush=True)

    # Refresh v4 seeds to get full py_files metadata + exact dates
    seeds: list[dict[str, Any]] = []
    for c in v4_pass:
        repo = c["repo"]
        v_det = gh_json(f"repos/{repo}/commits/{c['vuln_intro_sha']}")
        b_det = gh_json(f"repos/{repo}/commits/{c['benign_sha']}")
        v_files = (v_det or {}).get("files") or []
        b_files = (b_det or {}).get("files") or []
        seeds.append({
            "source": "v4_seed_unscored",
            "repo": repo,
            "ghsa_id": c["ghsa_id"],
            "cve_id": c.get("cve_id", ""),
            "published_date": c.get("published_date", ""),
            "fix_sha": c["fix_sha"].lower(),
            "blamed_file": c.get("blamed_file", ""),
            "fix_hunk_deletions_in_blamed_range": c.get("fix_hunk_deletions_in_blamed_range", 0),
            "szz_rationale_seed": c.get("audit_rationale", ""),
            "vuln_intro": {
                "sha": c["vuln_intro_sha"].lower(),
                "date": c["vuln_intro_date"][:10],
                "headline": (((v_det or {}).get("commit") or {}).get("message") or "").splitlines()[0].strip() if v_det else "",
                "diff_size_band": c["diff_size_band"],
                "py_churn": c["vuln_py_churn"],
                "commit_kind": c["commit_kind"],
                "py_files": [f["filename"] for f in v_files if is_non_test_py(f.get("filename", ""))][:30],
            },
            "benign": {
                "sha": c["benign_sha"].lower(),
                "date": c["benign_date"][:10],
                "headline": (((b_det or {}).get("commit") or {}).get("message") or "").splitlines()[0].strip() if b_det else "",
                "days_from_vuln": c["benign_days_from_vuln"],
                "diff_size_band": c["diff_size_band"],
                "py_churn": c["benign_py_churn"],
                "commit_kind": c["commit_kind"],
                "py_files": [f["filename"] for f in b_files if is_non_test_py(f.get("filename", ""))][:30],
            },
        })

    def process_one(cand: dict[str, Any]) -> tuple[str, dict[str, Any] | None]:
        repo, fix_sha = cand["repo"], cand["fix_sha"]
        fix_det = gh_json(f"repos/{repo}/commits/{fix_sha}")
        if not isinstance(fix_det, dict) or len(fix_det.get("parents") or []) != 1:
            return "skip_fix", None
        parent_sha = fix_det["parents"][0]["sha"].lower()
        fix_full = fix_det["sha"].lower()
        if any(v5._shas_overlap(fix_full, s) for s in f_shas):
            return "skip_fix", None
        fix_files = fix_det.get("files") or []
        py_dels = []
        for f in fix_files:
            fn = f.get("filename", "")
            if is_non_test_py(fn) and int(f.get("deletions", 0)) > 0 and f.get("patch"):
                dlines = extract_deleted_lines(f["patch"])
                if dlines:
                    py_dels.append((fn, dlines))
        if not py_dels:
            return "skip_no_py_del", None
        py_dels.sort(key=lambda x: -len(x[1]))
        fn, dlines = py_dels[0]
        blamed = blame_deleted_lines(repo, parent_sha, fn, dlines)
        if not blamed:
            return "skip_no_blame", None
        top = blamed[0]
        v_sha = top["sha"]
        if v_sha == fix_full or any(v5._shas_overlap(v_sha, s) for s in f_shas):
            return "skip_vuln_forbidden", None
        v_headline = top["headline"] or ""
        if re.search(r"\b(format|black|ruff|lint|typo|bump|version|release|typing|rename|move|split)\b", v_headline, re.IGNORECASE):
            return "skip_obvious_refactor", None
        v_det = gh_json(f"repos/{repo}/commits/{v_sha}")
        if not isinstance(v_det, dict) or len(v_det.get("parents") or []) != 1:
            return "skip_vuln_merge", None
        v_files = v_det.get("files") or []
        has_py, v_churn, v_band = diff_size_band(v_files)
        if not has_py:
            return "skip_vuln_no_py", None
        v_msg = ((v_det.get("commit") or {}).get("message")) or ""
        v_kind = commit_kind(v_msg)
        benign, status = find_matched_benign(repo, v_sha, fix_full, top["date"], v_band, v_kind, f_shas)
        if benign is None:
            return f"skip_{status}", None
        return "matched", {
            "source": "fresh_2024_2026",
            "repo": repo,
            "ghsa_id": cand["ghsa_id"],
            "cve_id": cand["cve_id"],
            "published_date": cand["published_at"],
            "summary": cand["summary"],
            "fix_sha": fix_full,
            "fix_headline": (((fix_det.get("commit") or {}).get("message") or "").splitlines()[0].strip()),
            "blamed_file": fn,
            "fix_hunk_deletions_in_blamed_range": len(top["hit_lines"]),
            "fix_patch_excerpt": patch_excerpt(fix_files, fn, 1600),
            "vuln_patch_excerpt": patch_excerpt(v_files, fn, 1600),
            "vuln_intro": {
                "sha": v_sha,
                "date": top["date"][:10],
                "headline": v_msg.splitlines()[0].strip() if v_msg else "",
                "diff_size_band": v_band,
                "py_churn": v_churn,
                "commit_kind": v_kind,
                "py_files": [f["filename"] for f in v_files if is_non_test_py(f.get("filename", ""))][:30],
            },
            "benign": benign,
        }

    matched: list[dict[str, Any]] = []
    stats: dict[str, int] = {}
    TARGET = 42
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(process_one, c) for c in adv_cands[:180]]
        for fut in as_completed(futs):
            status, rec = fut.result()
            stats[status] = stats.get(status, 0) + 1
            if rec is not None:
                matched.append(rec)
                print(f"[{len(matched)}/{TARGET}] {rec['repo']} ({rec['ghsa_id']}) band={rec['vuln_intro']['diff_size_band']} Δ={rec['benign']['days_from_vuln']}d v={rec['vuln_intro']['headline'][:55]}", flush=True)
                if len(matched) >= TARGET or time.time() - t0 > 180:
                    for f in futs:
                        f.cancel()
                    break

    OUT_PATH.write_text(
        json.dumps({"seeds": seeds, "fresh_candidates": matched, "stats": stats}, indent=2),
        encoding="utf-8",
    )
    print(f"DONE in {int(time.time() - t0)}s: {len(seeds)} seeds + {len(matched)} fresh -> {OUT_PATH}", flush=True)
    print(f"Stats: {json.dumps(stats, sort_keys=True)}", flush=True)


if __name__ == "__main__":
    main()
