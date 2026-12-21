#!/usr/bin/env python3
"""Gate 0 read-only GitHub supply scanner for L5 II-B v4 (matched-control OSS).

Pure Python 3 stdlib + authenticated `gh api` (read-only). Zero third-party
source files committed; zero AST inspection during candidate/benign selection.
Finds 2024-2026 reviewed pip GHSAs whose blamed vuln_intro commit has live
ci_status == "green" AND a deterministic pre-AST matched benign partner within
+-90 days in the same repo matching (ci_status="green", diff_size_band, commit_kind).
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]

V2_META = REPO_ROOT / "empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json"
V3_META = REPO_ROOT / "empirical/agents/l5-oss-commit-split-v3/data/oss_commit_metadata_v3.json"
MIR1_PATH = REPO_ROOT / "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json"
MIR2_PATH = REPO_ROOT / "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json"

HEX_RE = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{7,40}(?![0-9a-fA-F])")
COMMIT_URL_RE = re.compile(r"https?://github\.com/([^/]+/[^/]+)/commit/([0-9a-fA-F]{7,40})")
FIX_KIND_RE = re.compile(r"^(fix|bugfix|hotfix|patch)(\(|:|!|\b)", re.IGNORECASE)
SEC_HEADLINE_RE = re.compile(
    r"cve|ghsa|security|vuln|vulnerability|xss|ssrf|sqli|csrf|rce|dos|redos|traversal|injection|bypass|overflow|smuggl|crlf|deserializ",
    re.IGNORECASE,
)
HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")

FAIL_CONCLUSIONS = frozenset({"failure", "timed_out", "action_required", "startup_failure", "stale"})
PASS_CONCLUSIONS = frozenset({"success", "neutral", "skipped"})
FAIL_STATUSES = frozenset({"failure", "error"})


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


def load_exclusions() -> tuple[set[str], set[str], set[str]]:
    shas: set[str] = set()
    repos: set[str] = set()
    ghsas: set[str] = set()
    for p in (V2_META, V3_META):
        if p.is_file():
            d = json.loads(p.read_text(encoding="utf-8"))
            for pair in d.get("pairs", []):
                if pair.get("repo"):
                    repos.add(pair["repo"].lower())
                if pair.get("ghsa_id"):
                    ghsas.add(pair["ghsa_id"])
                for k in ("fix_sha",):
                    if pair.get(k):
                        shas.add(pair[k].lower())
                for side in ("benign", "vuln_intro"):
                    rec = pair.get(side, {})
                    if isinstance(rec, dict) and rec.get("sha"):
                        shas.add(rec["sha"].lower())
    for p in (MIR1_PATH, MIR2_PATH):
        if p.is_file():
            txt = p.read_text(encoding="utf-8")
            for tok in HEX_RE.findall(txt):
                low = tok.lower()
                if len(low) == 40 or (any(c in "abcdef" for c in low) and any(c.isdigit() for c in low)):
                    shas.add(low)
    return shas, repos, ghsas


def sha_forbidden(sha: str, forbidden: set[str]) -> bool:
    low = sha.lower()
    return any(low.startswith(f) or f.startswith(low) for f in forbidden)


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


def get_ci_status(repo: str, sha: str) -> tuple[str, dict[str, int]]:
    cr = gh_json(f"repos/{repo}/commits/{sha}/check-runs?per_page=100")
    st = gh_json(f"repos/{repo}/commits/{sha}/status?per_page=100")
    runs = (cr or {}).get("check_runs", []) if isinstance(cr, dict) else []
    statuses = (st or {}).get("statuses", []) if isinstance(st, dict) else []
    n_runs, n_st = len(runs), len(statuses)
    if n_runs == 0 and n_st == 0:
        return "other", {"check_runs": 0, "statuses": 0}
    has_fail = False
    has_pending = False
    n_pass = 0
    for r in runs:
        conc = (r.get("conclusion") or "").lower()
        status = (r.get("status") or "").lower()
        if conc in FAIL_CONCLUSIONS:
            has_fail = True
        elif status != "completed" or conc in ("cancelled", ""):
            has_pending = True
        elif conc in PASS_CONCLUSIONS:
            n_pass += 1
        else:
            has_pending = True
    for s in statuses:
        state = (s.get("state") or "").lower()
        if state in FAIL_STATUSES:
            has_fail = True
        elif state == "success":
            n_pass += 1
        else:
            has_pending = True
    if has_fail:
        return "red", {"check_runs": n_runs, "statuses": n_st}
    if n_pass >= 1 and not has_pending:
        return "green", {"check_runs": n_runs, "statuses": n_st}
    return "other", {"check_runs": n_runs, "statuses": n_st}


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
    # Fetch up to 2 pages (200 commits) in +-90d window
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

    # Sort deterministically by |date - vuln_date|, then earlier first, then sha
    cands: list[tuple[float, str, str, dict[str, Any]]] = []
    for c in commits:
        sha = (c.get("sha") or "").lower()
        if not sha or sha == vuln_sha or sha == fix_sha or sha_forbidden(sha, forbidden):
            continue
        parents = c.get("parents") or []
        if len(parents) != 1:
            continue
        msg = ((c.get("commit") or {}).get("message")) or ""
        headline = msg.splitlines()[0].strip() if msg else ""
        if SEC_HEADLINE_RE.search(headline):
            continue
        if commit_kind(msg) != target_kind:
            continue
        dt_str = ((c.get("commit") or {}).get("committer") or {}).get("date") or ((c.get("commit") or {}).get("author") or {}).get("date")
        if not dt_str:
            continue
        delta = abs((parse_iso(dt_str) - vdt).total_seconds())
        cands.append((delta, dt_str, sha, c))
    cands.sort(key=lambda x: (x[0], x[1], x[2]))

    checked = 0
    for delta, dt_str, sha, _ in cands:
        if checked >= 35:
            break
        checked += 1
        detail = gh_json(f"repos/{repo}/commits/{sha}")
        if not isinstance(detail, dict):
            continue
        has_py, churn, band = diff_size_band(detail.get("files") or [])
        if not has_py or band != target_band:
            continue
        ci, ci_counts = get_ci_status(repo, sha)
        if ci != "green":
            continue
        msg = ((detail.get("commit") or {}).get("message")) or ""
        return {
            "sha": sha,
            "date": dt_str,
            "headline": msg.splitlines()[0].strip() if msg else "",
            "days_from_vuln": int(round(delta / 86400)),
            "ci_status": ci,
            "ci_counts": ci_counts,
            "diff_size_band": band,
            "py_churn": churn,
            "commit_kind": commit_kind(msg),
            "py_files": [f["filename"] for f in (detail.get("files") or []) if is_non_test_py(f.get("filename", ""))],
        }, "matched"
    return None, f"no_matched_benign_after_{checked}_checked_of_{len(cands)}_kind_cands"


def main() -> None:
    t0 = time.time()
    forbidden_shas, forbidden_repos, forbidden_ghsas = load_exclusions()
    print(f"Loaded exclusions: {len(forbidden_shas)} SHAs, {len(forbidden_repos)} repos, {len(forbidden_ghsas)} GHSAs", flush=True)

    # Fetch 2024-2026 reviewed pip advisories with GitHub commit references
    adv_cands: list[dict[str, Any]] = []
    seen_repos = set(forbidden_repos)
    page_url = "advisories?ecosystem=pip&type=reviewed&per_page=100&published=2024-01-01..2026-12-31"
    # Use gh api --paginate -q or manual Link headers; simplest: gh api with -i for Link header
    url: str | None = page_url
    pages = 0
    while url and pages < 20:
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
            if ghsa in forbidden_ghsas:
                continue
            cve = it.get("cve_id") or ""
            refs = it.get("references") or []
            commit_hits = []
            for r in refs:
                m = COMMIT_URL_RE.search(r or "")
                if m:
                    commit_hits.append((m.group(1), m.group(2).lower()))
            if not commit_hits:
                continue
            repo, fix_sha = commit_hits[0]
            if repo.lower() in seen_repos or sha_forbidden(fix_sha, forbidden_shas):
                continue
            seen_repos.add(repo.lower())
            adv_cands.append({
                "repo": repo,
                "ghsa_id": ghsa,
                "cve_id": cve,
                "published_at": it.get("published_at", ""),
                "summary": (it.get("summary") or "")[:140],
                "fix_sha": fix_sha,
            })
        # Find rel="next"
        nxt = None
        for line in hdrs.splitlines():
            if line.lower().startswith("link:"):
                m = re.search(r'<([^>]+)>;\s*rel="next"', line)
                if m:
                    nxt = m.group(1)
        url = nxt
    print(f"Scanned {pages} advisory pages -> {len(adv_cands)} unique-repo pip GHSA commit candidates", flush=True)

    stats: dict[str, int] = {
        "advisory_candidates": len(adv_cands),
        "processed": 0,
        "skip_fix_fetch_or_merge": 0,
        "skip_no_py_deletions": 0,
        "skip_no_blame": 0,
        "skip_vuln_ci_not_green": 0,
        "skip_vuln_merge_or_forbidden": 0,
        "skip_no_matched_benign": 0,
        "matched_candidates": 0,
    }
    matched: list[dict[str, Any]] = []
    rejected_log: list[dict[str, Any]] = []

    TARGET_RAW = 45  # stop once we have 45 raw green-CI + matched-benign candidates for strict SZZ diff audit
    TIME_BUDGET_SEC = 240  # 4 minutes parallel I/O scan across full 2024-2026 pip GHSAs

    def process_one(cand: dict[str, Any]) -> tuple[str, dict[str, Any] | None]:
        repo, fix_sha = cand["repo"], cand["fix_sha"]
        fix_det = gh_json(f"repos/{repo}/commits/{fix_sha}")
        if not isinstance(fix_det, dict) or len(fix_det.get("parents") or []) != 1:
            return "skip_fix_fetch_or_merge", None
        parent_sha = fix_det["parents"][0]["sha"].lower()
        fix_full_sha = fix_det["sha"].lower()
        if sha_forbidden(fix_full_sha, forbidden_shas):
            return "skip_fix_fetch_or_merge", None

        py_dels: list[tuple[str, list[int], str]] = []
        for f in fix_det.get("files") or []:
            fn = f.get("filename", "")
            if is_non_test_py(fn) and int(f.get("deletions", 0)) > 0 and f.get("patch"):
                dlines = extract_deleted_lines(f["patch"])
                if dlines:
                    py_dels.append((fn, dlines, f["patch"]))
        if not py_dels:
            return "skip_no_py_deletions", None

        py_dels.sort(key=lambda x: -len(x[1]))
        blamed_all: list[dict[str, Any]] = []
        for fn, dlines, _ in py_dels[:2]:
            blamed_all.extend(blame_deleted_lines(repo, parent_sha, fn, dlines))
        if not blamed_all:
            return "skip_no_blame", None

        by_sha: dict[str, dict[str, Any]] = {}
        for b in blamed_all:
            s = b["sha"]
            if s not in by_sha or len(b["hit_lines"]) > len(by_sha[s]["hit_lines"]):
                by_sha[s] = b
        ranked = sorted(by_sha.values(), key=lambda x: -len(x["hit_lines"]))

        green_hit = None
        for b in ranked[:2]:
            vsha = b["sha"]
            if vsha == fix_full_sha or sha_forbidden(vsha, forbidden_shas):
                continue
            ci, ci_counts = get_ci_status(repo, vsha)
            if ci == "green":
                vdet = gh_json(f"repos/{repo}/commits/{vsha}")
                if not isinstance(vdet, dict) or len(vdet.get("parents") or []) != 1:
                    continue
                has_py, vchurn, vband = diff_size_band(vdet.get("files") or [])
                if not has_py:
                    continue
                vmsg = ((vdet.get("commit") or {}).get("message")) or ""
                vdate = ((vdet.get("commit") or {}).get("committer") or {}).get("date") or b["date"]
                green_hit = {
                    "sha": vsha,
                    "date": vdate,
                    "headline": vmsg.splitlines()[0].strip() if vmsg else "",
                    "ci_status": ci,
                    "ci_counts": ci_counts,
                    "diff_size_band": vband,
                    "py_churn": vchurn,
                    "commit_kind": commit_kind(vmsg),
                    "blamed_file": b["file"],
                    "fix_hunk_deletions_in_blamed_range": len(b["hit_lines"]),
                    "py_files": [f["filename"] for f in (vdet.get("files") or []) if is_non_test_py(f.get("filename", ""))],
                    "vuln_file_patch_preview": next(
                        ((f.get("patch") or "")[:3500] for f in (vdet.get("files") or []) if f.get("filename") == b["file"]),
                        "",
                    ),
                }
                break

        if not green_hit:
            return "skip_vuln_ci_not_green", {"repo": repo, "ghsa_id": cand["ghsa_id"], "reason": "vuln_intro_ci_not_green"}

        benign, breason = find_matched_benign(
            repo,
            green_hit["sha"],
            fix_full_sha,
            green_hit["date"],
            green_hit["diff_size_band"],
            green_hit["commit_kind"],
            forbidden_shas,
        )
        if not benign:
            return "skip_no_matched_benign", {
                "repo": repo,
                "ghsa_id": cand["ghsa_id"],
                "vuln_sha": green_hit["sha"],
                "vuln_band": green_hit["diff_size_band"],
                "vuln_kind": green_hit["commit_kind"],
                "reason": breason,
            }

        fix_patch_preview = next((patch[:3500] for fn, _, patch in py_dels if fn == green_hit["blamed_file"]), "")
        return "matched_candidates", {
            "repo": repo,
            "ghsa_id": cand["ghsa_id"],
            "cve_id": cand["cve_id"],
            "published_at": cand["published_at"],
            "summary": cand["summary"],
            "fix_sha": fix_full_sha,
            "fix_headline": (((fix_det.get("commit") or {}).get("message")) or "").splitlines()[0].strip(),
            "fix_patch_preview": fix_patch_preview,
            "vuln_intro": green_hit,
            "benign": benign,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {}
        it_cands = iter(adv_cands)
        for _ in range(16):
            c = next(it_cands, None)
            if c is None:
                break
            futs[ex.submit(process_one, c)] = c
        while futs:
            done_f = next(as_completed(futs))
            futs.pop(done_f)
            try:
                status, payload = done_f.result()
            except Exception:
                status, payload = "skip_fix_fetch_or_merge", None
            stats["processed"] += 1
            stats[status] = stats.get(status, 0) + 1
            if status == "matched_candidates" and payload is not None:
                matched.append(payload)
                gh_ = payload["vuln_intro"]
                bg = payload["benign"]
                print(
                    f"[MATCH {len(matched):02d}] {payload['repo']} {payload['ghsa_id']} | band={gh_['diff_size_band']} kind={gh_['commit_kind']} "
                    f"vuln={gh_['sha'][:10]}({gh_['date'][:10]}) benign={bg['sha'][:10]}(dt={bg['days_from_vuln']}d)",
                    flush=True,
                )
            elif payload is not None:
                rejected_log.append(payload)
            if len(matched) < TARGET_RAW and (time.time() - t0) < TIME_BUDGET_SEC:
                nxt = next(it_cands, None)
                if nxt is not None:
                    futs[ex.submit(process_one, nxt)] = nxt
            else:
                for f in list(futs):
                    f.cancel()
                break

    out = {
        "elapsed_seconds": int(round(time.time() - t0)),
        "stats": stats,
        "matched_candidates": matched,
        "rejected_sample": rejected_log[:60],
    }
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    if out_path is not None:
        out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"DONE in {out['elapsed_seconds']}s: {json.dumps(stats)}", flush=True)


if __name__ == "__main__":
    main()
