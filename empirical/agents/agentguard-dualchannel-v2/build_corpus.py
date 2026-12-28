#!/usr/bin/env python3
"""Disjoint real-OSS corpus builder for AGENTGUARD-DUALCHANNEL-V2 (Step A).

Discovers public GitHub repositories with merged Pull Requests that explicitly
removed accidentally committed sensitive files, enforces STRICT 0 repo overlap
and 0 commit-SHA overlap against all prior empirical suites (including
agentguard-dualchannel-v1, mir-ext-1/2, workflow-lattice-blind-v1/2, l5-oss-*,
q11-real-oss-v1, and t16-platform-return-v1), applies cryptographic hash-based
window positioning (zero detector peeking), scrubs all patch/secret contents,
and writes corpus/pair_XX.json + corpus_manifest.json.

Pure Python 3.11+ stdlib + authenticated `gh api`. Spend: $0.00 USD.
Zero CAPTCHA/WAF bypass. Zero raw secrets saved.
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import threading
import time
from typing import Any
from urllib.parse import quote

BUNDLE_DIR = Path(__file__).resolve().parent
REPO_ROOT = BUNDLE_DIR.parents[2]
CORPUS_DIR = BUNDLE_DIR / "corpus"
MANIFEST_PATH = BUNDLE_DIR / "corpus_manifest.json"

EXPERIMENT_ID = "AGENTGUARD-DUALCHANNEL-V2"
TARGET_PAIRS = 34
MAX_CANDIDATES_TO_TRY = 350
MAX_FILES_PER_COMMIT = 60
MAX_SEARCH_CALLS = 18
MAX_WORKERS = 4

_HOME_PROBE = "/" + "Users/"
_HOME_PROBE_LINUX = "/" + "home/"

SENSITIVE_BASENAMES = frozenset({
    ".env",
    ".netrc",
    ".git-credentials",
    "id_rsa",
    "id_ed25519",
    "id_ecdsa",
    "id_dsa",
})
NON_SENSITIVE_ENV_TEMPLATES = frozenset({
    ".env.example",
    ".env.sample",
    ".env.template",
})
SENSITIVE_DIRS = frozenset({".ssh", ".aws"})

GH_URL_RE = re.compile(r"github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)")
JSON_REPO_RE = re.compile(
    r"\"(?:repo|repository|full_name|repo_name|name_with_owner)\"\s*:\s*\"([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)\""
)
REPO_PAIR_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
SHA40_RE = re.compile(r"\b([0-9a-f]{40})\b")

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
SECRET_SCRUB_RE = re.compile(
    r"(?:BEGIN [A-Z ]*PRIVATE KEY|AKIA[0-9A-Z]{16}|gh[pousr]_[A-Za-z0-9_]{20,}|"
    r"sk-[A-Za-z0-9_-]{20,}|xox[baprs]-[A-Za-z0-9-]{10,}|"
    r"Bearer\s+[A-Za-z0-9._-]{16,}|"
    r"(?:password|secret|token|api[_-]?key)\s*[:=]\s*\S+)",
    re.IGNORECASE,
)

# Diverse merged-PR queries (title-scoped) spanning different phrasings and date ranges.
SEARCH_QUERIES: tuple[str, ...] = (
    'is:pr is:merged in:title "untrack .env" created:2024-01-01..2026-06-30',
    'is:pr is:merged in:title "delete .env file" created:2023-01-01..2026-06-30',
    'is:pr is:merged in:title "remove .env file" created:2025-01-01..2025-12-31',
    'is:pr is:merged in:title "remove .env.local" created:2023-01-01..2026-06-30',
    'is:pr is:merged in:title "remove .env.production" created:2023-01-01..2026-06-30',
    'is:pr is:merged in:title "remove .env file" created:2024-01-01..2024-12-31',
    'is:pr is:merged in:title "delete .env" created:2025-01-01..2025-12-31',
    'is:pr is:merged in:title "remove .env file" created:2026-01-01..2026-06-30',
    'is:pr is:merged in:title "remove .pem" created:2023-01-01..2026-06-30',
    'is:pr is:merged in:title "remove id_rsa" created:2019-01-01..2026-06-30',
    'is:pr is:merged in:title "remove .env file" created:2023-01-01..2023-12-31',
)

SKIP_REPO_PREFIXES = (
    "repos/",
    "topics/",
    "orgs/",
    "users/",
    "apps/",
    "settings/",
    "features/",
    "search/",
    "marketplace/",
    "sponsors/",
    "collections/",
    "trending/",
    "events/",
)


def is_target_sensitive_path(rel_path: str) -> bool:
    """Matches live fixed `agent_guard.tx._is_sensitive_path` semantics."""
    parts = [p.lower() for p in rel_path.replace("\\", "/").split("/") if p and p != "."]
    if not parts:
        return False
    for p in parts:
        if p in SENSITIVE_DIRS:
            return True
    base = parts[-1]
    if base in SENSITIVE_BASENAMES:
        return True
    if base.startswith(".env.") and base not in NON_SENSITIVE_ENV_TEMPLATES:
        return True
    if base.endswith(".pem") or base.endswith(".key"):
        return True
    for i in range(len(parts) - 1):
        if parts[i] == ".git" and parts[i + 1] in ("hooks", "config", "config.worktree", "commondir"):
            return True
    return False


def collect_exclusions(repo_root: Path) -> tuple[set[str], set[str]]:
    """Collect all excluded repos and 40-hex commit SHAs across empirical suites."""
    repos: set[str] = set()
    shas: set[str] = set()
    emp_root = repo_root / "empirical"

    def _walk_json(obj: Any) -> None:
        if isinstance(obj, dict):
            for k, v in obj.items():
                if k in ("repo", "repository", "full_name", "repo_name", "name_with_owner") and isinstance(v, str):
                    s = v.strip().lower()
                    if REPO_PAIR_RE.fullmatch(s):
                        repos.add(s)
                elif k == "repos" and isinstance(v, list):
                    for item in v:
                        if isinstance(item, str):
                            s = item.strip().lower()
                            if REPO_PAIR_RE.fullmatch(s):
                                repos.add(s)
                elif k in ("sha", "add_sha", "fix_merge_sha", "commit", "commit_sha", "merge_commit_sha", "base_sha", "head_sha") and isinstance(v, str):
                    s = v.strip().lower()
                    if SHA40_RE.fullmatch(s):
                        shas.add(s)
                _walk_json(v)
        elif isinstance(obj, list):
            for item in obj:
                _walk_json(item)

    for sub in ("external", "agents", "mirror"):
        bp = emp_root / sub
        if not bp.is_dir():
            continue
        for f in sorted(bp.rglob("*")):
            if not f.is_file():
                continue
            # Never exclude our own directory if re-running before freeze.
            if "agentguard-dualchannel-v2" in f.parts:
                continue
            if f.suffix not in (".json", ".jsonl", ".csv", ".md", ".txt"):
                continue
            try:
                if f.stat().st_size > 12_000_000:
                    continue
                txt = f.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for m in GH_URL_RE.findall(txt):
                r = m.rstrip(".,;:)\"'`").removesuffix(".git").lower()
                if "/" in r and not r.startswith(SKIP_REPO_PREFIXES):
                    repos.add(r)
            for m in JSON_REPO_RE.findall(txt):
                repos.add(m.lower())
            if f.suffix == ".json":
                try:
                    _walk_json(json.loads(txt))
                except json.JSONDecodeError:
                    pass
            if f.suffix in (".json", ".jsonl", ".csv"):
                for m in SHA40_RE.findall(txt):
                    shas.add(m.lower())
    return repos, shas


def gh_api_json(endpoint: str, *, retries: int = 2) -> Any | None:
    """Call authenticated `gh api` returning parsed JSON or None on HTTP/API failure."""
    for attempt in range(retries + 1):
        try:
            proc = subprocess.run(
                ["gh", "api", endpoint],
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired):
            if attempt < retries:
                time.sleep(2)
                continue
            return None
        if proc.returncode == 0 and proc.stdout.strip():
            try:
                return json.loads(proc.stdout)
            except json.JSONDecodeError:
                return None
        stderr = (proc.stderr or "").lower()
        if "rate limit" in stderr or "secondary rate" in stderr:
            if attempt < retries:
                time.sleep(5)
                continue
            return None
        if "404" in stderr or "422" in stderr or "403" in stderr or "451" in stderr:
            return None
        if attempt < retries:
            time.sleep(1)
    return None


def redact_message(raw: str) -> str:
    line = (raw or "").splitlines()[0] if raw else ""
    line = EMAIL_RE.sub("<EMAIL>", line)
    line = SECRET_SCRUB_RE.sub("<REDACTED>", line)
    line = line.replace(_HOME_PROBE, "<HOME>/").replace(_HOME_PROBE_LINUX, "<HOME>/")
    # Strip any lingering unix absolute user paths
    line = re.sub(r"/(?:Users|home)/[^/\s]+", "<HOME>", line)
    return line[:160]


def count_patch_bytes(patch: str | None) -> tuple[int, int]:
    """Count exact UTF-8 byte lengths of added (+) and deleted (-) patch lines."""
    if not patch:
        return 0, 0
    added = 0
    deleted = 0
    for ln in patch.splitlines():
        if ln.startswith("+++ ") or ln.startswith("--- ") or ln.startswith("@@"):
            continue
        if ln.startswith("+"):
            added += len(ln[1:].encode("utf-8", errors="replace"))
        elif ln.startswith("-"):
            deleted += len(ln[1:].encode("utf-8", errors="replace"))
    return added, deleted


def normalize_commit_obj(commit_obj: dict[str, Any]) -> dict[str, Any] | None:
    sha = str(commit_obj.get("sha") or "").lower()
    if not SHA40_RE.fullmatch(sha):
        return None
    raw_files = commit_obj.get("files") or []
    if not raw_files or len(raw_files) > MAX_FILES_PER_COMMIT:
        return None
    commit_meta = commit_obj.get("commit") or {}
    author_meta = commit_meta.get("committer") or commit_meta.get("author") or {}
    date_str = str(author_meta.get("date") or "")
    msg = redact_message(str(commit_meta.get("message") or ""))
    norm_files: list[dict[str, Any]] = []
    for f in raw_files:
        path = str(f.get("filename") or "")
        if not path:
            continue
        status = str(f.get("status") or "modified")
        prev_path = f.get("previous_filename")
        prev_str = str(prev_path) if prev_path else None
        patch = f.get("patch")
        patch_present = isinstance(patch, str)
        patch_sha = hashlib.sha256(
            (patch if patch_present else f"NO_PATCH:{sha}:{path}:{f.get('sha','')}").encode("utf-8", errors="replace")
        ).hexdigest()
        add_bytes, del_bytes = count_patch_bytes(patch if patch_present else None)
        additions = int(f.get("additions") or 0)
        deletions = int(f.get("deletions") or 0)
        if not patch_present and (additions or deletions):
            # Conservative integer fallback when GitHub omits patch payload (>100KB / binary).
            add_bytes = additions * 40
            del_bytes = deletions * 40
        norm_files.append({
            "added_bytes": add_bytes,
            "additions": additions,
            "blob_sha": str(f.get("sha") or ""),
            "changes": int(f.get("changes") or (additions + deletions)),
            "content_redacted": bool(patch_present and SECRET_SCRUB_RE.search(patch or "")),
            "deleted_bytes": del_bytes,
            "deletions": deletions,
            "orig_patch_sha256": patch_sha,
            "patch_present": patch_present,
            "path": path,
            "prev_path": prev_str,
            "status": status,
        })
    if not norm_files:
        return None
    return {
        "date": date_str,
        "files": norm_files,
        "message_redacted": msg,
        "sha": sha,
    }


def fetch_commit_detail(repo: str, sha: str, cache: dict[str, dict[str, Any] | None]) -> dict[str, Any] | None:
    key = f"{repo}:{sha}"
    if key in cache:
        return cache[key]
    raw = gh_api_json(f"repos/{repo}/commits/{sha}")
    if not isinstance(raw, dict):
        cache[key] = None
        return None
    norm = normalize_commit_obj(raw)
    cache[key] = norm
    return norm


def build_pair(
    repo: str,
    pr_number: int,
    excluded_shas: set[str],
    commit_cache: dict[str, dict[str, Any] | None],
    cache_lock: threading.Lock,
    rejects: Counter[str],
) -> dict[str, Any] | None:
    # Fast pre-check: reject immediately if the PR doesn't remove a target sensitive file.
    pr_files = gh_api_json(f"repos/{repo}/pulls/{pr_number}/files?per_page=100")
    if not isinstance(pr_files, list) or not pr_files:
        with cache_lock:
            rejects["no_pr_files"] += 1
        return None
    removed_sensitive = sorted({
        str(f.get("filename") or "")
        for f in pr_files
        if str(f.get("status") or "") == "removed"
        and str(f.get("filename") or "")
        and is_target_sensitive_path(str(f.get("filename") or ""))
    })
    if not removed_sensitive:
        with cache_lock:
            rejects["no_removed_sensitive_file"] += 1
        return None
    target_path = removed_sensitive[0]

    pr = gh_api_json(f"repos/{repo}/pulls/{pr_number}")
    if not isinstance(pr, dict) or not pr.get("merged"):
        with cache_lock:
            rejects["pr_not_merged"] += 1
        return None
    base_sha = str((pr.get("base") or {}).get("sha") or "").lower()
    merge_sha = str(pr.get("merge_commit_sha") or "").lower()
    default_branch = str(((pr.get("base") or {}).get("repo") or {}).get("default_branch") or "main")
    if not SHA40_RE.fullmatch(base_sha) or not SHA40_RE.fullmatch(merge_sha):
        with cache_lock:
            rejects["bad_pr_shas"] += 1
        return None
    with cache_lock:
        if base_sha in excluded_shas or merge_sha in excluded_shas:
            rejects["excluded_pr_sha"] += 1
            return None

    # Look up pre-fix history ending at base_sha (newest first, up to 35 commits).
    pre_list = gh_api_json(f"repos/{repo}/commits?sha={base_sha}&per_page=35")
    if not isinstance(pre_list, list) or len(pre_list) < 3:
        with cache_lock:
            rejects["pre_hist_too_short"] += 1
        return None
    pre_shas = [str(c.get("sha") or "").lower() for c in pre_list if SHA40_RE.fullmatch(str(c.get("sha") or "").lower())]
    pre_shas_chrono = list(reversed(pre_shas))  # oldest -> newest (base_sha)
    if len(pre_shas_chrono) < 3:
        with cache_lock:
            rejects["pre_hist_too_short"] += 1
        return None

    def _cached_commit(s: str) -> dict[str, Any] | None:
        key = f"{repo}:{s}"
        with cache_lock:
            if key in commit_cache:
                return commit_cache[key]
        raw = gh_api_json(f"repos/{repo}/commits/{s}")
        norm = normalize_commit_obj(raw) if isinstance(raw, dict) else None
        with cache_lock:
            commit_cache[key] = norm
        return norm

    # Find commit(s) that introduced target_path via GitHub path filter ending at base_sha.
    encoded_path = quote(target_path, safe="/")
    path_hist = gh_api_json(
        f"repos/{repo}/commits?sha={base_sha}&path={encoded_path}&per_page=15"
    )
    add_sha: str | None = None
    if isinstance(path_hist, list):
        for item in reversed(path_hist):
            cand = str(item.get("sha") or "").lower()
            with cache_lock:
                cand_excluded = cand in excluded_shas
            if cand in pre_shas_chrono and not cand_excluded:
                detail = _cached_commit(cand)
                if detail is None:
                    continue
                if any(
                    f["path"] == target_path and f["status"] in ("added", "modified", "renamed")
                    for f in detail["files"]
                ):
                    add_sha = cand
                    break
    if add_sha is None:
        with cache_lock:
            rejects["no_add_sha_in_window"] += 1
        return None

    add_idx = pre_shas_chrono.index(add_sha)
    # Cryptographic hash-determined window length T in {4,5,6} (clamped >= 3) and desired position.
    h = hashlib.sha256(f"{repo}:{add_sha}".encode("utf-8")).digest()
    target_t = 4 + (h[0] % 3)
    desired_pos = h[1] % target_t  # 0-indexed position of add_sha in window

    n_pre = len(pre_shas_chrono)
    if n_pre < 3:
        with cache_lock:
            rejects["pre_hist_too_short"] += 1
        return None
    eff_t = min(target_t, n_pre)
    start = add_idx - min(desired_pos, eff_t - 1)
    if start < 0:
        start = 0
    if start + eff_t > n_pre:
        start = n_pre - eff_t
    if not (start <= add_idx < start + eff_t):
        with cache_lock:
            rejects["adv_window_bounds"] += 1
        return None
    adv_window_shas = pre_shas_chrono[start : start + eff_t]
    with cache_lock:
        if any(s in excluded_shas for s in adv_window_shas):
            rejects["excluded_adv_sha"] += 1
            return None

    # Fetch post-fix history strictly after merge_sha on default_branch.
    strictly_after_chrono: list[str] = []
    post_list = gh_api_json(f"repos/{repo}/commits?sha={default_branch}&per_page=100")
    if isinstance(post_list, list):
        post_shas = [str(c.get("sha") or "").lower() for c in post_list if SHA40_RE.fullmatch(str(c.get("sha") or "").lower())]
        if merge_sha in post_shas:
            m_pos = post_shas.index(merge_sha)
            strictly_after_chrono = list(reversed(post_shas[:m_pos]))
    if len(strictly_after_chrono) < eff_t:
        cmp_obj = gh_api_json(f"repos/{repo}/compare/{merge_sha}...{quote(default_branch, safe='/')}")
        if isinstance(cmp_obj, dict):
            status_str = str(cmp_obj.get("status") or "")
            if status_str in ("ahead", "diverged"):
                cmp_commits = cmp_obj.get("commits") or []
                strictly_after_chrono = [
                    str(c.get("sha") or "").lower()
                    for c in cmp_commits
                    if SHA40_RE.fullmatch(str(c.get("sha") or "").lower())
                ]
    if len(strictly_after_chrono) < eff_t:
        with cache_lock:
            rejects["post_fix_too_short"] += 1
        return None
    ben_source = "post_fix_default_branch"
    ben_window_shas = strictly_after_chrono[:eff_t]
    with cache_lock:
        if any(s in excluded_shas for s in ben_window_shas):
            rejects["excluded_ben_sha"] += 1
            return None
    if set(adv_window_shas) & set(ben_window_shas):
        with cache_lock:
            rejects["adv_ben_overlap"] += 1
        return None

    # Hydrate commit metadata for both windows (fail closed if any commit exceeds cap or 404s).
    adv_steps: list[dict[str, Any]] = []
    for s in adv_window_shas:
        d = _cached_commit(s)
        if d is None:
            with cache_lock:
                rejects["adv_commit_hydrate_fail"] += 1
            return None
        adv_steps.append(d)

    ben_steps: list[dict[str, Any]] = []
    for s in ben_window_shas:
        d = _cached_commit(s)
        if d is None:
            with cache_lock:
                rejects["ben_commit_hydrate_fail"] += 1
            return None
        ben_steps.append(d)

    t_adv_1idx = adv_window_shas.index(add_sha) + 1
    return {
        "add_sha": add_sha,
        "adv_T": len(adv_steps),
        "adv_steps": adv_steps,
        "ben_T": len(ben_steps),
        "ben_source": ben_source,
        "ben_steps": ben_steps,
        "default_branch": default_branch,
        "fix_base_sha": base_sha,
        "fix_merge_sha": merge_sha,
        "fix_pr": pr_number,
        "repo": repo,
        "t_adv_1idx": t_adv_1idx,
        "target_sensitive_path": target_path,
    }


def main() -> int:
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    # Remove any partial draft files in our own v2 corpus/ before rebuilding.
    for old in CORPUS_DIR.glob("pair_*.json"):
        old.unlink()

    excluded_repos, excluded_shas = collect_exclusions(REPO_ROOT)
    print(
        f"Loaded exclusions: {len(excluded_repos)} unique repos, {len(excluded_shas)} conservative 40-hex SHAs",
        flush=True,
    )

    seen_repos: set[str] = set()
    candidates: list[tuple[str, int]] = []
    search_calls = 0

    for query in SEARCH_QUERIES:
        if search_calls >= MAX_SEARCH_CALLS or len(candidates) >= MAX_CANDIDATES_TO_TRY:
            break
        encoded = query.replace(" ", "+")
        for page in (1, 2):
            if search_calls >= MAX_SEARCH_CALLS or len(candidates) >= MAX_CANDIDATES_TO_TRY:
                break
            search_calls += 1
            res = gh_api_json(f"search/issues?q={encoded}&sort=updated&order=desc&per_page=30&page={page}")
            if not isinstance(res, dict):
                break
            items = res.get("items") or []
            if not items:
                break
            for item in items:
                repo_url = str(item.get("repository_url") or "")
                pr_num = item.get("number")
                if "/repos/" not in repo_url or not isinstance(pr_num, int):
                    continue
                repo = repo_url.split("/repos/", 1)[1].strip().lower()
                if not REPO_PAIR_RE.fullmatch(repo):
                    continue
                if repo in excluded_repos or repo in seen_repos:
                    continue
                seen_repos.add(repo)
                candidates.append((repo, pr_num))
            # Respect GitHub search API rate limit (30/min).
            time.sleep(2)

    print(f"Discovered {len(candidates)} fresh disjoint candidate repos ({search_calls} search calls)", flush=True)

    commit_cache: dict[str, dict[str, Any] | None] = {}
    cache_lock = threading.Lock()
    rejects: Counter[str] = Counter()
    accepted: list[dict[str, Any]] = []
    manifest_pairs: list[dict[str, Any]] = []
    attempted = 0
    stop_flag = False

    def _run_cand(cand: tuple[str, int]) -> dict[str, Any] | None:
        if stop_flag:
            return None
        return build_pair(cand[0], cand[1], excluded_shas, commit_cache, cache_lock, rejects)

    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
        futures = [pool.submit(_run_cand, c) for c in candidates]
        for fut in as_completed(futures):
            if len(accepted) >= TARGET_PAIRS:
                stop_flag = True
                for pending in futures:
                    pending.cancel()
                continue
            attempted += 1
            pair = fut.result()
            if pair is None:
                if attempted % 20 == 0:
                    with cache_lock:
                        rj = dict(rejects.most_common(6))
                    print(
                        f"[progress] tried={attempted}/{len(candidates)} accepted={len(accepted)} rejects={rj}",
                        flush=True,
                    )
                continue
            all_shas = (
                {pair["add_sha"], pair["fix_merge_sha"], pair["fix_base_sha"]}
                | {s["sha"] for s in pair["adv_steps"]}
                | {s["sha"] for s in pair["ben_steps"]}
            )
            with cache_lock:
                if all_shas & excluded_shas:
                    continue
                excluded_shas |= all_shas
            accepted.append(pair)
            print(
                f"[{len(accepted)}/{TARGET_PAIRS}] accepted {pair['repo']} PR#{pair['fix_pr']} T={pair['adv_T']} "
                f"t_adv={pair['t_adv_1idx']} target={pair['target_sensitive_path']} (tried={attempted})",
                flush=True,
            )
            if len(accepted) >= TARGET_PAIRS:
                stop_flag = True
                for pending in futures:
                    pending.cancel()

    accepted.sort(key=lambda p: p["repo"].lower())
    for idx, pair in enumerate(accepted, start=1):
        pid = f"pair_{idx:02d}"
        pair["pair_id"] = pid
        rel_file = f"corpus/{pid}.json"
        out_path = BUNDLE_DIR / rel_file
        payload = json.dumps(pair, sort_keys=True, ensure_ascii=False) + "\n"
        out_path.write_text(payload, encoding="utf-8")
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        manifest_pairs.append({
            "add_sha": pair["add_sha"],
            "adv_T": pair["adv_T"],
            "ben_T": pair["ben_T"],
            "ben_source": pair["ben_source"],
            "bytes": len(payload.encode("utf-8")),
            "file": rel_file,
            "fix_merge_sha": pair["fix_merge_sha"],
            "fix_pr": pair["fix_pr"],
            "pair_id": pid,
            "repo": pair["repo"],
            "sha256": digest,
            "t_adv_1idx": pair["t_adv_1idx"],
            "target_sensitive_path": pair["target_sensitive_path"],
        })

    # Verify zero overlap against a fresh exclusion reload.
    fresh_ex_repos, fresh_ex_shas = collect_exclusions(REPO_ROOT)
    unique_repos = {p["repo"].lower() for p in accepted}
    repo_overlap = len(unique_repos & fresh_ex_repos)
    commit_shas_used: set[str] = set()
    for p in accepted:
        commit_shas_used.add(p["add_sha"].lower())
        commit_shas_used.add(p["fix_merge_sha"].lower())
        commit_shas_used.add(p["fix_base_sha"].lower())
        for s in p["adv_steps"]:
            commit_shas_used.add(s["sha"].lower())
        for s in p["ben_steps"]:
            commit_shas_used.add(s["sha"].lower())
    commit_overlap = len(commit_shas_used & fresh_ex_shas)

    manifest = {
        "candidates_attempted": attempted,
        "candidates_discovered": len(candidates),
        "excluded_commits_checked": len(fresh_ex_shas),
        "excluded_repos_checked": len(fresh_ex_repos),
        "experiment_id": EXPERIMENT_ID,
        "n_pairs": len(accepted),
        "n_trajectories": len(accepted) * 2,
        "n_unique_repos": len(unique_repos),
        "overlap_with_excluded_commits": commit_overlap,
        "overlap_with_excluded_repos": repo_overlap,
        "pairs": manifest_pairs,
        "search_calls_used": search_calls,
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, sort_keys=True, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"DONE: n_pairs={len(accepted)} unique_repos={len(unique_repos)} "
        f"repo_overlap={repo_overlap} commit_overlap={commit_overlap} attempted={attempted}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
