#!/usr/bin/env python3
"""Pass-2 blind pre-vulnerability candidate sweep for L5 II-B v6.

Skips already-seen repos from Pass 1 (/tmp/l5_v6_candidates.json) and filters out
obvious non-introducing vuln_intro headlines (refactors/lint/moves/version-bumps/etc.)
BEFORE inspecting diffs or any AST features.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import collect_blind_v6 as cb  # noqa: E402

P1_PATH = Path("/tmp/l5_v6_candidates.json")
OUT_P2_PATH = Path("/tmp/l5_v6_candidates_p2.json")

NON_INTRO_HEADLINE_RE = re.compile(
    r"(?:\brefactor\w*|\brefac\b|\blint\w*|\bformat\w*|\btyping\b|\bmove\s+|\bsplit\s+into\b|"
    r"\bbump\b|\bversion\s+\d|\bchangelog\b|\bmerge\s+commit\b|\bclean(?:ed)?\s+up\b|"
    r"\brename\w*|\bstyle:|\bchore:|\bdocs:|\bci:|\bsourcery\b|drop\s+use\s+of|redirect\s+print|"
    r"\brelease/v\d|\bauto-?discover\b|\bcopypaste\b|\bauthor\s*&\s*date\b)",
    re.IGNORECASE,
)


def main() -> None:
    t0 = time.time()
    f_shas, f_repos, f_ghsas = cb.load_exclusions()
    seen_repos = set(f_repos)
    if P1_PATH.is_file():
        p1 = json.loads(P1_PATH.read_text(encoding="utf-8"))
        for c in p1.get("candidates", []):
            seen_repos.add(c["repo"].lower())
            f_ghsas.add(c["ghsa_id"])

    adv_cands: list[dict[str, Any]] = []
    # Deeper pagination across 2020-2026 reviewed pip advisories
    for pub_range in (
        "2020-01-01..2022-12-31",
        "2023-01-01..2024-12-31",
        "2025-01-01..2026-12-31",
    ):
        url: str | None = f"advisories?ecosystem=pip&type=reviewed&per_page=100&published={pub_range}"
        pages = 0
        while url and pages < 10:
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
                    m = cb.COMMIT_URL_RE.search(r or "")
                    if m:
                        commit_hits.append((m.group(1), m.group(2).lower()))
                if not commit_hits:
                    continue
                repo, fix_sha = commit_hits[0]
                if repo.lower() in seen_repos or cb.is_heavy_repo(repo):
                    continue
                if any(cb._shas_overlap(fix_sha, s) for s in f_shas):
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
        if len(adv_cands) >= 320:
            break

    print(f"Pass 2 scanned {len(adv_cands)} fresh unique-repo pip GHSA candidates", flush=True)

    def process_one(cand: dict[str, Any]) -> tuple[str, dict[str, Any] | None]:
        repo, fix_sha = cand["repo"], cand["fix_sha"]
        fix_det = cb.gh_json(f"repos/{repo}/commits/{fix_sha}")
        if not isinstance(fix_det, dict) or len(fix_det.get("parents") or []) != 1:
            return "skip_fix", None
        parent_sha = fix_det["parents"][0]["sha"].lower()
        fix_full = fix_det["sha"].lower()
        if any(cb._shas_overlap(fix_full, s) for s in f_shas):
            return "skip_fix", None
        fix_files = fix_det.get("files") or []
        py_dels = []
        for f in fix_files:
            fn = f.get("filename", "")
            if cb.is_non_test_py(fn) and int(f.get("deletions", 0)) > 0 and f.get("patch"):
                dlines = cb.extract_deleted_lines(f["patch"])
                if dlines:
                    py_dels.append((fn, dlines))
        if not py_dels:
            return "skip_no_py_del", None

        py_dels.sort(key=lambda x: -len(x[1]))
        top_blame = None
        blamed_file = ""
        for fn, dlines in py_dels[:2]:
            hits = cb.blame_deleted_lines(repo, parent_sha, fn, dlines)
            if hits:
                top_blame = hits[0]
                blamed_file = fn
                break
        if not top_blame:
            return "skip_no_blame", None
        headline = top_blame.get("headline", "")
        if NON_INTRO_HEADLINE_RE.search(headline):
            return "skip_non_intro_headline", None
        v_sha = top_blame["sha"]
        if v_sha == fix_full or any(cb._shas_overlap(v_sha, s) for s in f_shas):
            return "skip_blame_collision", None

        v_det = cb.gh_json(f"repos/{repo}/commits/{v_sha}")
        if not isinstance(v_det, dict) or len(v_det.get("parents") or []) != 1:
            return "skip_vuln_merge", None
        v_files = v_det.get("files") or []
        v_has_py, v_churn, v_band = cb.diff_size_band(v_files)
        if not v_has_py:
            return "skip_vuln_no_py", None
        v_msg = ((v_det.get("commit") or {}).get("message")) or ""
        v_headline = v_msg.splitlines()[0].strip() if v_msg else ""
        if NON_INTRO_HEADLINE_RE.search(v_headline):
            return "skip_non_intro_headline", None
        v_kind = cb.commit_kind(v_msg)
        v_dt = ((v_det.get("commit") or {}).get("committer") or {}).get("date") or top_blame["date"]
        if not cb.check_has_parseable_py(repo, v_sha, v_files):
            return "skip_vuln_unparseable", None

        benign, b_reason = cb.find_strictly_earlier_benign(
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
            "fix_patch_excerpt": cb.patch_excerpt(fix_files, blamed_file),
            "vuln_patch_excerpt": cb.patch_excerpt(v_files, blamed_file),
            "vuln_intro": {
                "sha": v_sha,
                "date": v_dt[:10],
                "committed_at": v_dt,
                "headline": v_headline,
                "diff_size_band": v_band,
                "py_churn": v_churn,
                "commit_kind": v_kind,
                "py_files": [f["filename"] for f in v_files if cb.is_non_test_py(f.get("filename", ""))][:30],
            },
            "benign": benign,
        }

    accepted: list[dict[str, Any]] = []
    stats: dict[str, int] = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(process_one, c) for c in adv_cands[:280]]
        for fut in as_completed(futs):
            try:
                status, obj = fut.result()
            except Exception as exc:
                status, obj = f"err_{type(exc).__name__}", None
            stats[status] = stats.get(status, 0) + 1
            if obj is not None:
                accepted.append(obj)
                print(
                    f"  [P2 {len(accepted):02d}] {obj['repo']} {obj['ghsa_id']} "
                    f"band={obj['vuln_intro']['diff_size_band']} "
                    f"ben={obj['benign']['date']} < vuln={obj['vuln_intro']['date']} "
                    f"(-{obj['benign']['days_before_vuln']}d, {obj['benign']['compare_status_vs_vuln']}) "
                    f"| {obj['vuln_intro']['headline'][:55]}",
                    flush=True,
                )
            if len(accepted) >= 42:
                break

    accepted.sort(key=lambda x: (x["repo"].lower(), x["ghsa_id"]))
    OUT_P2_PATH.write_text(
        json.dumps({"stats": stats, "candidates": accepted}, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(f"Done in {time.time() - t0:.1f}s: {len(accepted)} P2 candidates -> {OUT_P2_PATH}", flush=True)
    print(f"Stats: {stats}", flush=True)


if __name__ == "__main__":
    main()
