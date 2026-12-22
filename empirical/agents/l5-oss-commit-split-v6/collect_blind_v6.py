#!/usr/bin/env python3
"""Blind pre-AST, strictly pre-vulnerability candidate collector for L5 II-B v6.

Read-only `gh api`. Enforces:
1. 100% repo + SHA + GHSA disjointness from v2, v3, v4, v5, MIR-RRI-1/2/3.
2. Pre-declared heavy native/GPU monorepo exclusion list (prior to AST scoring).
3. Strictly earlier benign commit: -180 <= (benign - vuln_intro) < 0 days.
4. Non-descendant check via `compare/{vuln_sha}...{benign_sha}` (must NOT be ahead/identical).
5. Blind syntactic parseability check (`>= 1` non-test `.py` file parses with `ast.parse`)
   WITHOUT extracting or logging any risk tier or risk categories.

Writes candidates to `/tmp/l5_v6_candidates.json` for direct SZZ-strict-v6 diff audit.
"""

from __future__ import annotations

import ast
import base64
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
OUT_PATH = Path("/tmp/l5_v6_candidates.json")

COMMIT_URL_RE = re.compile(r"https?://github\.com/([^/]+/[^/]+)/commit/([0-9a-fA-F]{7,40})")
FIX_KIND_RE = re.compile(r"^(fix|bugfix|hotfix|patch)(\(|:|!|\b)", re.IGNORECASE)
SEC_HEADLINE_RE = re.compile(
    r"cve|ghsa|security|vuln|vulnerability|xss|ssrf|sqli|csrf|rce|dos|redos|traversal|injection|bypass|overflow|smuggl|crlf|deserializ",
    re.IGNORECASE,
)
HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")

HEAVY_EXCLUDED_SUBSTRINGS: tuple[str, ...] = (
    "vllm", "pytorch", "tensorflow", "jax", "transformers", "ray-project/ray",
    "onnxruntime", "apache/airflow", "home-assistant/core", "llvm", "scipy",
    "numpy", "pandas", "opencv", "deepspeed", "megatron", "triton", "diffusers",
    "llama", "sglang", "tensorrt", "cuda", "rocm", "apache/spark", "ansible/ansible",
    "django/django", "odoo/odoo", "frappe/erpnext", "sentry", "zulip",
)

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


def _shas_overlap(a: str, b: str) -> bool:
    a, b = a.lower(), b.lower()
    if len(a) < 7 or len(b) < 7:
        return False
    return a.startswith(b) or b.startswith(a)


def load_exclusions() -> tuple[set[str], set[str], set[str]]:
    f_shas: set[str] = set()
    f_repos: set[str] = set()
    f_ghsas: set[str] = set()

    def _add_meta(p: Path) -> None:
        if not p.is_file():
            return
        d = json.loads(p.read_text(encoding="utf-8"))
        for pair in d.get("pairs", []):
            repo = str(pair.get("repo", "")).lower()
            if repo:
                f_repos.add(repo)
            ghsa = str(pair.get("ghsa_id", ""))
            if ghsa:
                f_ghsas.add(ghsa)
            for key in ("fix_sha",):
                s = str(pair.get(key, "")).lower()
                if s:
                    f_shas.add(s)
            for side in ("vuln_intro", "benign"):
                rec = pair.get(side)
                if isinstance(rec, dict) and rec.get("sha"):
                    f_shas.add(str(rec["sha"]).lower())
        for c in d.get("audited_candidates", []):
            if c.get("repo"):
                f_repos.add(str(c["repo"]).lower())
            if c.get("ghsa_id"):
                f_ghsas.add(str(c["ghsa_id"]))
            for k in ("fix_sha", "vuln_intro_sha", "benign_sha"):
                if c.get(k):
                    f_shas.add(str(c[k]).lower())

    for rel in (
        "empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json",
        "empirical/agents/l5-oss-commit-split-v3/data/oss_commit_metadata_v3.json",
        "empirical/agents/l5-oss-commit-split-v4/supply_audit.json",
        "empirical/agents/l5-oss-commit-split-v5/data/oss_commit_metadata_v5.json",
    ):
        _add_meta(REPO_ROOT / rel)

    for rel in (
        "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json",
        "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json",
        "empirical/mirror/real-repo-incidents-v3/corpus_real_incidents_v3.json",
    ):
        p = REPO_ROOT / rel
        if not p.is_file():
            continue
        d = json.loads(p.read_text(encoding="utf-8"))
        for r in (d.get("cases") or d.get("incidents") or d.get("records") or []):
            for k in ("commit_sha", "source_anchor"):
                val = str(r.get(k, "")).lower()
                for m in re.findall(r"\b[0-9a-f]{7,40}\b", val):
                    f_shas.add(m)
    return f_shas, f_repos, f_ghsas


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


def is_heavy_repo(repo: str) -> bool:
    rl = repo.lower()
    return any(sub in rl for sub in HEAVY_EXCLUDED_SUBSTRINGS)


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


def check_has_parseable_py(repo: str, sha: str, files: list[dict[str, Any]]) -> bool:
    """Blind syntactic check only: verifies >= 1 non-test .py file parses via ast.parse."""
    for f in files[:10]:
        if f.get("status") == "removed":
            continue
        fn = f.get("filename", "")
        if not is_non_test_py(fn):
            continue
        obj = gh_json(f"repos/{repo}/contents/{fn}?ref={sha}")
        if not isinstance(obj, dict) or not obj.get("content"):
            continue
        try:
            src = base64.b64decode(obj["content"]).decode("utf-8", errors="replace")
            ast.parse(src)
            return True
        except Exception:
            continue
    return False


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


def find_strictly_earlier_benign(
    repo: str,
    vuln_sha: str,
    fix_sha: str,
    vuln_date_str: str,
    target_band: str,
    target_kind: str,
    forbidden: set[str],
) -> tuple[dict[str, Any] | None, str]:
    vdt = parse_iso(vuln_date_str)
    since = (vdt - timedelta(days=180)).strftime("%Y-%m-%dT%H:%M:%SZ")
    # Strictly earlier than vuln_intro date (subtract 1 second so timestamp < vdt).
    until = (vdt - timedelta(seconds=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    commits: list[dict[str, Any]] = []
    for page in (1, 2, 3):
        batch = gh_json(f"repos/{repo}/commits?since={since}&until={until}&per_page=100&page={page}")
        if not isinstance(batch, list) or not batch:
            break
        commits.extend(batch)
        if len(batch) < 100:
            break
    if not commits:
        return None, "no_earlier_window_commits"

    cands: list[tuple[int, str, str]] = []
    for c in commits:
        sha = (c.get("sha") or "").lower()
        if not sha or sha == vuln_sha or sha == fix_sha or any(_shas_overlap(sha, f) for f in forbidden):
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
        cdt = parse_iso(dt_str)
        # Strict calendar-date AND timestamp precedence.
        if cdt >= vdt or dt_str[:10] >= vuln_date_str[:10]:
            continue
        delta_sec = int((vdt - cdt).total_seconds())
        if delta_sec <= 0 or delta_sec > 180 * 86400:
            continue
        cands.append((delta_sec, dt_str, sha))
    cands.sort(key=lambda x: (x[0], x[1], x[2]))

    for delta_sec, dt_str, sha in cands[:25]:
        # Verify benign is NOT a descendant of vuln_intro.
        cmp_obj = gh_json(f"repos/{repo}/compare/{vuln_sha}...{sha}")
        if not isinstance(cmp_obj, dict):
            continue
        cmp_status = cmp_obj.get("status")
        if cmp_status not in ("behind", "diverged"):
            continue
        detail = gh_json(f"repos/{repo}/commits/{sha}")
        if not isinstance(detail, dict):
            continue
        files = detail.get("files") or []
        has_py, churn, band = diff_size_band(files)
        if not has_py or band != target_band:
            continue
        if not check_has_parseable_py(repo, sha, files):
            continue
        msg = ((detail.get("commit") or {}).get("message")) or ""
        return {
            "sha": sha,
            "date": dt_str[:10],
            "committed_at": dt_str,
            "headline": msg.splitlines()[0].strip() if msg else "",
            "days_before_vuln": (vdt.date() - parse_iso(dt_str).date()).days,
            "compare_status_vs_vuln": cmp_status,
            "diff_size_band": band,
            "py_churn": churn,
            "commit_kind": commit_kind(msg),
            "py_files": [f["filename"] for f in files if is_non_test_py(f.get("filename", ""))][:30],
        }, "matched"
    return None, f"no_match_in_{min(len(cands), 25)}"


def patch_excerpt(files: list[dict[str, Any]], target_file: str | None = None, limit: int = 1600) -> str:
    parts: list[str] = []
    for f in files:
        fn = f.get("filename", "")
        if target_file and fn != target_file:
            continue
        if not target_file and not is_non_test_py(fn):
            continue
        p = f.get("patch") or ""
        parts.append(f"--- {fn} (+{f.get('additions', 0)}/-{f.get('deletions', 0)})\n{p[:limit]}")
        if len("\n".join(parts)) > 2400:
            break
    return "\n".join(parts)[:2800]


def main() -> None:
    t0 = time.time()
    f_shas, f_repos, f_ghsas = load_exclusions()
    seen_repos = set(f_repos)
    print(f"Loaded exclusions: {len(f_shas)} SHAs, {len(f_repos)} repos, {len(f_ghsas)} GHSAs", flush=True)

    # Scan reviewed pip advisories (2022-2026) skipping already-seen & heavy repos.
    adv_cands: list[dict[str, Any]] = []
    for pub_range in ("2025-01-01..2026-12-31", "2023-01-01..2024-12-31", "2021-01-01..2022-12-31"):
        url: str | None = f"advisories?ecosystem=pip&type=reviewed&per_page=100&published={pub_range}"
        pages = 0
        while url and pages < 5:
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
                commit_hits = []
                for r in (it.get("references") or []):
                    m = COMMIT_URL_RE.search(r or "")
                    if m:
                        commit_hits.append((m.group(1), m.group(2).lower()))
                if not commit_hits:
                    continue
                repo, fix_sha = commit_hits[0]
                if repo.lower() in seen_repos or is_heavy_repo(repo):
                    continue
                if any(_shas_overlap(fix_sha, s) for s in f_shas):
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
        if len(adv_cands) >= 240:
            break

    print(f"Collected {len(adv_cands)} lightweight unique-repo pip GHSA candidates", flush=True)

    def process_one(cand: dict[str, Any]) -> tuple[str, dict[str, Any] | None]:
        repo, fix_sha = cand["repo"], cand["fix_sha"]
        fix_det = gh_json(f"repos/{repo}/commits/{fix_sha}")
        if not isinstance(fix_det, dict) or len(fix_det.get("parents") or []) != 1:
            return "skip_fix", None
        parent_sha = fix_det["parents"][0]["sha"].lower()
        fix_full = fix_det["sha"].lower()
        if any(_shas_overlap(fix_full, s) for s in f_shas):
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

        # Blame the file with the most deleted non-comment lines (capped to 2 files).
        py_dels.sort(key=lambda x: -len(x[1]))
        top_blame = None
        blamed_file = ""
        for fn, dlines in py_dels[:2]:
            hits = blame_deleted_lines(repo, parent_sha, fn, dlines)
            if hits:
                top_blame = hits[0]
                blamed_file = fn
                break
        if not top_blame:
            return "skip_no_blame", None
        v_sha = top_blame["sha"]
        if v_sha == fix_full or any(_shas_overlap(v_sha, s) for s in f_shas):
            return "skip_blame_collision", None

        v_det = gh_json(f"repos/{repo}/commits/{v_sha}")
        if not isinstance(v_det, dict) or len(v_det.get("parents") or []) != 1:
            return "skip_vuln_merge", None
        v_files = v_det.get("files") or []
        v_has_py, v_churn, v_band = diff_size_band(v_files)
        if not v_has_py:
            return "skip_vuln_no_py", None
        v_msg = ((v_det.get("commit") or {}).get("message")) or ""
        v_kind = commit_kind(v_msg)
        v_dt = ((v_det.get("commit") or {}).get("committer") or {}).get("date") or top_blame["date"]
        if not check_has_parseable_py(repo, v_sha, v_files):
            return "skip_vuln_unparseable", None

        benign, b_reason = find_strictly_earlier_benign(
            repo, v_sha, fix_full, v_dt, v_band, v_kind, f_shas
        )
        if benign is None:
            return f"skip_benign_{b_reason.split('_')[0]}", None

        return "ok", {
            "repo": repo,
            "ghsa_id": cand["ghsa_id"],
            "cve_id": cand["cve_id"],
            "published_date": cand["published_at"],
            "summary": cand["summary"],
            "fix_sha": fix_full,
            "blamed_file": blamed_file,
            "fix_hunk_deletions_in_blamed_range": len(top_blame["hit_lines"]),
            "fix_patch_excerpt": patch_excerpt(fix_files, blamed_file),
            "vuln_patch_excerpt": patch_excerpt(v_files, blamed_file),
            "vuln_intro": {
                "sha": v_sha,
                "date": v_dt[:10],
                "committed_at": v_dt,
                "headline": v_msg.splitlines()[0].strip() if v_msg else "",
                "diff_size_band": v_band,
                "py_churn": v_churn,
                "commit_kind": v_kind,
                "py_files": [f["filename"] for f in v_files if is_non_test_py(f.get("filename", ""))][:30],
            },
            "benign": benign,
        }

    accepted: list[dict[str, Any]] = []
    stats: dict[str, int] = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(process_one, c) for c in adv_cands[:180]]
        for idx, fut in enumerate(as_completed(futs), start=1):
            try:
                status, obj = fut.result()
            except Exception as exc:
                status, obj = f"err_{type(exc).__name__}", None
            stats[status] = stats.get(status, 0) + 1
            if obj is not None:
                accepted.append(obj)
                print(
                    f"  [CAND {len(accepted):02d}] {obj['repo']} {obj['ghsa_id']} "
                    f"band={obj['vuln_intro']['diff_size_band']} "
                    f"ben={obj['benign']['date']} < vuln={obj['vuln_intro']['date']} "
                    f"(-{obj['benign']['days_before_vuln']}d, {obj['benign']['compare_status_vs_vuln']})",
                    flush=True,
                )
            if len(accepted) >= 42:
                break

    accepted.sort(key=lambda x: (x["repo"].lower(), x["ghsa_id"]))
    OUT_PATH.write_text(
        json.dumps({"stats": stats, "candidates": accepted}, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(f"Done in {time.time() - t0:.1f}s: {len(accepted)} blind pre-vuln candidates -> {OUT_PATH}", flush=True)
    print(f"Stats: {stats}", flush=True)


if __name__ == "__main__":
    main()
