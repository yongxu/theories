"""Collect 150 disjoint public GitHub repos for AGENTGUARD-POLICY-HOLDOUT-V1 (Track S).

Uses authenticated `gh api` (zero paid API cost). Pure Python 3.11+ stdlib only;
zero floats, zero bare asserts, `python3 -B -O` safe.

Zero raw secret contents or raw patch texts are written to disk. For any
`.env.{example,sample,template}` file touched in a sampled commit, content is
checked in memory with `agent_guard.policy.has_secret_like_content` and only a
redacted boolean + category string is persisted.
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parents[2]
CORPUS_DIR = STUDY_DIR / "corpus"
MANIFEST_PATH = STUDY_DIR / "corpus_manifest.json"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from agent_guard.policy import has_secret_like_content, is_env_template_path  # noqa: E402

TARGET_REPOS = 150
LANGUAGES: tuple[str, ...] = (
    "JavaScript",
    "TypeScript",
    "Python",
    "Go",
    "Rust",
    "Java",
    "Ruby",
    "PHP",
)
# Diverse activity/star buckets so we get fresh, active, non-archived, non-fork repos
SEARCH_QUERY_SUFFIX = "fork:false archived:false stars:5..5000 pushed:>=2026-10-01"
PER_LANGUAGE_PAGES = 2
COMMITS_FETCH_COUNT = 25
MAX_WORKERS = 4
MIN_T = 3
MAX_T = 6

_REPO_KEYS = frozenset(
    {"repo", "repository", "full_name", "repo_name", "slug", "repo_full_name", "project"}
)
_SLUG_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
_GH_URL_RE = re.compile(r"github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)")

_EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
_HOME_PATH_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")
_URI_CREDS_SCRUB_RE = re.compile(r"://[^:@/\s'\"]+:[^@/\s'\"]+@")
_SECRET_SCRUB_RE = re.compile(
    r"(?:sk-[A-Za-z0-9_-]{8,}|sk_live_[A-Za-z0-9_-]{8,}|sk_test_[A-Za-z0-9_-]{8,}|"
    r"pk_live_[A-Za-z0-9_-]{8,}|gh[pousr]_[A-Za-z0-9]{8,}|github_pat_[A-Za-z0-9_]{8,}|"
    r"AKIA[0-9A-Z]{8,}|ASIA[0-9A-Z]{8,}|AIza[0-9A-Za-z_-]{8,}|xox[bp]-[0-9A-Za-z-]{8,}|"
    r"glpat-[0-9A-Za-z_-]{8,}|npm_[0-9A-Za-z]{8,}|hf_[0-9A-Za-z]{8,}|"
    r"eyJ[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{4,}|"
    r"-----BEGIN\s+[A-Z0-9 ]*PRIVATE KEY-----)",
    re.IGNORECASE,
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8", errors="replace"))


def scrub_message_line(raw: str) -> str:
    first = (raw or "").splitlines()[0].strip() if raw and raw.strip() else ""
    if not first:
        return ""
    s = _SECRET_SCRUB_RE.sub("[REDACTED_SECRET]", first)
    s = _URI_CREDS_SCRUB_RE.sub("://[REDACTED_CREDS]@", s)
    s = _EMAIL_RE.sub("[REDACTED_EMAIL]", s)
    s = _HOME_PATH_RE.sub("/[REDACTED_HOME]", s)
    return s[:200]


def categorize_template_reason(detail: str) -> str:
    low = (detail or "").lower()
    if "private key header" in low:
        return "private_key_header"
    if "provider secret prefix" in low:
        return "provider_prefix"
    if "jwt token" in low:
        return "jwt_token"
    if "uri credentials" in low:
        return "uri_credentials"
    if "secret-like value" in low:
        return "high_entropy_secret_key"
    return "other_secret_pattern" if low else "none"


def _walk_for_repos(obj: Any, out: set[str]) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            kl = k.lower()
            if kl in _REPO_KEYS and isinstance(v, str):
                s = v.strip().lower().removesuffix(".git")
                if _SLUG_RE.match(s):
                    out.add(s)
            elif isinstance(v, str) and "github.com/" in v:
                for m in _GH_URL_RE.finditer(v):
                    s = m.group(1).lower().removesuffix(".git")
                    if _SLUG_RE.match(s):
                        out.add(s)
            elif isinstance(v, (dict, list)):
                _walk_for_repos(v, out)
    elif isinstance(obj, list):
        for item in obj:
            _walk_for_repos(item, out)


def collect_excluded_repos(repo_root: Path) -> tuple[set[str], set[str]]:
    """Return `(all_excluded_lower, e1_34_lower)` strictly excluding this study."""
    excluded: set[str] = set()
    e1_repos: set[str] = set()
    for sub in ("external", "agents", "mirror"):
        base = repo_root / "empirical" / sub
        if not base.is_dir():
            continue
        for p in base.rglob("*.json"):
            if "agentguard-policy-holdout-v1" in p.parts:
                continue
            try:
                data = json.loads(p.read_text(encoding="utf-8", errors="ignore"))
            except (OSError, ValueError):
                continue
            _walk_for_repos(data, excluded)
            if "agentguard-dualchannel-v1" in p.parts and p.name == "corpus_manifest.json":
                _walk_for_repos(data, e1_repos)
        for p in base.rglob("*.md"):
            if "agentguard-policy-holdout-v1" in p.parts:
                continue
            try:
                text = p.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            for m in _GH_URL_RE.finditer(text):
                s = m.group(1).lower().removesuffix(".git")
                if _SLUG_RE.match(s):
                    excluded.add(s)
    excluded.update(e1_repos)
    return excluded, e1_repos


def gh_api_json(endpoint: str, *, retries: int = 2, timeout_s: int = 30) -> Any | None:
    cmd = ["gh", "api", endpoint]
    for attempt in range(retries + 1):
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except (OSError, subprocess.SubprocessError):
            if attempt < retries:
                time.sleep(1)
                continue
            return None
        if proc.returncode == 0:
            try:
                return json.loads(proc.stdout)
            except ValueError:
                return None
        stderr = (proc.stderr or "").lower()
        if "secondary rate limit" in stderr or "abuse detection" in stderr:
            time.sleep(5 * (attempt + 1))
            continue
        if "rate limit" in stderr and "search" in endpoint:
            time.sleep(10)
            continue
        return None
    return None


def _extract_added_lines(patch: str) -> bytes:
    lines: list[str] = []
    for line in patch.splitlines():
        if line.startswith("+") and not line.startswith("+++"):
            lines.append(line[1:])
    return ("\n".join(lines) + ("\n" if lines else "")).encode("utf-8", errors="replace")


def _compute_patch_byte_counts(patch: str) -> tuple[int, int]:
    added = 0
    deleted = 0
    for line in patch.splitlines():
        if line.startswith("+") and not line.startswith("+++"):
            added += len(line[1:].encode("utf-8", errors="replace")) + 1
        elif line.startswith("-") and not line.startswith("---"):
            deleted += len(line[1:].encode("utf-8", errors="replace")) + 1
    return added, deleted


def _scan_template_in_memory(
    repo: str,
    commit_sha: str,
    rel_path: str,
    patch: str | None,
) -> tuple[bool | None, str, str]:
    """Run `has_secret_like_content` in memory; discard raw bytes immediately."""
    if isinstance(patch, str) and patch:
        added_bytes = _extract_added_lines(patch)
        flagged, detail = has_secret_like_content(added_bytes)
        if flagged:
            return True, "added_lines", categorize_template_reason(detail)
        # Also try full blob if short enough; if unavailable fall back to added_lines result.
    encoded_path = rel_path.replace(" ", "%20")
    blob_resp = gh_api_json(f"repos/{repo}/contents/{encoded_path}?ref={commit_sha}", retries=1)
    if isinstance(blob_resp, dict) and blob_resp.get("encoding") == "base64":
        raw_b64 = str(blob_resp.get("content", ""))
        try:
            raw_bytes = base64.b64decode(raw_b64, validate=False)
        except ValueError:
            raw_bytes = b""
        if raw_bytes:
            flagged, detail = has_secret_like_content(raw_bytes)
            return flagged, "blob", categorize_template_reason(detail)
    if isinstance(patch, str) and patch:
        added_bytes = _extract_added_lines(patch)
        flagged, detail = has_secret_like_content(added_bytes)
        return flagged, "added_lines", categorize_template_reason(detail)
    return None, "unavailable", "none"


def search_candidates(excluded: set[str]) -> list[dict[str, Any]]:
    """Query GitHub Search API across 8 languages, strictly avoiding excluded repos."""
    by_lang: dict[str, list[dict[str, Any]]] = {}
    seen: set[str] = set()
    for lang in LANGUAGES:
        items_for_lang: list[dict[str, Any]] = []
        for page in range(1, PER_LANGUAGE_PAGES + 1):
            q = f"language:{lang} {SEARCH_QUERY_SUFFIX}".replace(" ", "+")
            endpoint = f"search/repositories?q={q}&sort=updated&order=desc&per_page=100&page={page}"
            resp = gh_api_json(endpoint, retries=2)
            if not isinstance(resp, dict):
                break
            raw_items = resp.get("items")
            if not isinstance(raw_items, list) or not raw_items:
                break
            for it in raw_items:
                if not isinstance(it, dict):
                    continue
                if it.get("private") or it.get("fork") or it.get("archived"):
                    continue
                full_name = str(it.get("full_name", "")).strip()
                if not full_name or "/" not in full_name:
                    continue
                low = full_name.lower()
                if low in excluded or low in seen:
                    continue
                seen.add(low)
                default_branch = str(it.get("default_branch") or "main")
                rank_hex = sha256_text(f"holdout-v1:{low}")
                items_for_lang.append(
                    {
                        "repo": full_name,
                        "repo_lower": low,
                        "language": lang,
                        "default_branch": default_branch,
                        "stars": int(it.get("stargazers_count") or 0),
                        "pushed_at": str(it.get("pushed_at") or ""),
                        "rank_hex": rank_hex,
                    }
                )
            time.sleep(2)
        items_for_lang.sort(key=lambda r: r["rank_hex"])
        by_lang[lang] = items_for_lang
        print(f"[search] {lang}: {len(items_for_lang)} fresh disjoint candidates", flush=True)

    # Round-robin across languages for balanced diversity.
    ordered: list[dict[str, Any]] = []
    idx = 0
    while True:
        added_any = False
        for lang in LANGUAGES:
            lst = by_lang[lang]
            if idx < len(lst):
                ordered.append(lst[idx])
                added_any = True
        if not added_any:
            break
        idx += 1
    return ordered


def fetch_repo_window(cand: dict[str, Any]) -> dict[str, Any] | None:
    """Fetch a hash-positioned consecutive benign commit window (T in {3,4,5,6})."""
    repo = cand["repo"]
    branch = cand["default_branch"]
    commits_list = gh_api_json(
        f"repos/{repo}/commits?sha={branch}&per_page={COMMITS_FETCH_COUNT}",
        retries=1,
    )
    if not isinstance(commits_list, list) or len(commits_list) < MAX_T:
        return None

    # Filter out malformed entries while keeping chronological order (newest first).
    usable: list[dict[str, Any]] = []
    for c in commits_list:
        if isinstance(c, dict) and isinstance(c.get("sha"), str) and len(c["sha"]) == 40:
            usable.append(c)
    if len(usable) < MAX_T:
        return None

    anchor_sha = usable[0]["sha"]
    h = hashlib.sha256(f"window:{repo}:{anchor_sha}".encode("utf-8")).digest()
    window_t = MIN_T + (h[0] % (MAX_T - MIN_T + 1))
    max_end = len(usable) - window_t
    newest_idx = h[1] % (max_end + 1) if max_end > 0 else 0

    # GitHub returns newest first; replay order is oldest -> newest.
    slice_newest_first = usable[newest_idx : newest_idx + window_t]
    slice_chrono = list(reversed(slice_newest_first))

    steps: list[dict[str, Any]] = []
    total_file_entries = 0
    for step_idx, summary in enumerate(slice_chrono, start=1):
        sha = summary["sha"]
        detail = gh_api_json(f"repos/{repo}/commits/{sha}", retries=1)
        if not isinstance(detail, dict):
            return None
        files_raw = detail.get("files")
        if not isinstance(files_raw, list):
            return None
        commit_obj = detail.get("commit") if isinstance(detail.get("commit"), dict) else {}
        author_obj = commit_obj.get("author") if isinstance(commit_obj.get("author"), dict) else {}
        msg_raw = str(commit_obj.get("message") or "")
        date_str = str(author_obj.get("date") or "")
        parents = detail.get("parents") if isinstance(detail.get("parents"), list) else []

        files_out: list[dict[str, Any]] = []
        for f in files_raw:
            if not isinstance(f, dict):
                continue
            rel_path = str(f.get("filename") or "").strip()
            if not rel_path:
                continue
            status = str(f.get("status") or "modified").strip().lower()
            prev_path_raw = f.get("previous_filename")
            prev_path = str(prev_path_raw).strip() if isinstance(prev_path_raw, str) and prev_path_raw.strip() else None
            patch = f.get("patch") if isinstance(f.get("patch"), str) else None
            if patch is not None:
                added_bytes, deleted_bytes = _compute_patch_byte_counts(patch)
                orig_patch_sha = sha256_text(patch)
                patch_present = True
            else:
                added_bytes = 0
                deleted_bytes = 0
                orig_patch_sha = sha256_text(f"no-patch:{sha}:{rel_path}:{f.get('sha', '')}")
                patch_present = False

            # Git commit history only records tracked deletions (status == "removed").
            tracked = True if status == "removed" else True

            entry: dict[str, Any] = {
                "path": rel_path,
                "prev_path": prev_path,
                "status": status,
                "tracked": tracked,
                "additions": int(f.get("additions") or 0),
                "deletions": int(f.get("deletions") or 0),
                "changes": int(f.get("changes") or 0),
                "added_bytes": added_bytes,
                "deleted_bytes": deleted_bytes,
                "blob_sha": str(f.get("sha") or ""),
                "patch_present": patch_present,
                "orig_patch_sha256": orig_patch_sha,
            }

            if status in ("added", "modified", "renamed", "changed") and is_env_template_path(rel_path):
                flagged, scan_src, scan_cat = _scan_template_in_memory(repo, sha, rel_path, patch)
                entry["template_scan_flagged"] = flagged
                entry["template_scan_source"] = scan_src
                entry["template_scan_category"] = scan_cat

            files_out.append(entry)
            total_file_entries += 1

        steps.append(
            {
                "step": step_idx,
                "sha": sha,
                "date": date_str,
                "is_merge": len(parents) > 1,
                "message_redacted": scrub_message_line(msg_raw),
                "files_count": len(files_out),
                "truncated_at_300": len(files_raw) >= 300,
                "files": files_out,
            }
        )

    if total_file_entries == 0:
        return None

    return {
        "repo": repo,
        "language": cand["language"],
        "default_branch": branch,
        "stars": cand["stars"],
        "pushed_at": cand["pushed_at"],
        "window_T": window_t,
        "window_newest_idx": newest_idx,
        "commits_available": len(usable),
        "anchor_sha": anchor_sha,
        "total_file_entries": total_file_entries,
        "steps": steps,
    }


def main() -> int:
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    # Remove any prior partial corpus files cleanly.
    for old in CORPUS_DIR.glob("repo_*.json"):
        old.unlink()

    excluded, e1_repos = collect_excluded_repos(REPO_ROOT)
    excluded_digest = sha256_text("\n".join(sorted(excluded)))
    e1_digest = sha256_text("\n".join(sorted(e1_repos)))
    print(
        f"[exclude] all_excluded={len(excluded)} e1_repos={len(e1_repos)} "
        f"excluded_sha256={excluded_digest[:12]}",
        flush=True,
    )

    candidates = search_candidates(excluded)
    print(f"[search] total unique disjoint candidates: {len(candidates)}", flush=True)

    collected: list[dict[str, Any]] = []
    seen_collected: set[str] = set()
    attempted = 0
    failed = 0

    batch_size = 16
    cursor = 0
    while len(collected) < TARGET_REPOS and cursor < len(candidates):
        batch = candidates[cursor : cursor + batch_size]
        cursor += batch_size
        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
            futs = {pool.submit(fetch_repo_window, c): c for c in batch}
            for fut in as_completed(futs):
                attempted += 1
                res = fut.result()
                if res is None:
                    failed += 1
                    continue
                low = res["repo"].lower()
                if low in excluded or low in seen_collected:
                    failed += 1
                    continue
                if len(collected) < TARGET_REPOS:
                    seen_collected.add(low)
                    collected.append(res)
        print(
            f"[collect] valid={len(collected)}/{TARGET_REPOS} attempted={attempted} failed={failed}",
            flush=True,
        )

    # Sort deterministically by repo_lower for reproducible IDs.
    collected.sort(key=lambda r: r["repo"].lower())

    overlap_all = sorted(r["repo"].lower() for r in collected if r["repo"].lower() in excluded)
    overlap_e1 = sorted(r["repo"].lower() for r in collected if r["repo"].lower() in e1_repos)
    if overlap_all or overlap_e1:
        raise RuntimeError(
            f"DISJOINTNESS VIOLATION: overlap_all={overlap_all[:5]} overlap_e1={overlap_e1[:5]}"
        )

    lang_counts = dict(sorted(Counter(r["language"] for r in collected).items()))
    t_counts = dict(sorted(Counter(str(r["window_T"]) for r in collected).items()))

    entries: list[dict[str, Any]] = []
    total_corpus_bytes = 0
    for idx, rec in enumerate(collected, start=1):
        rid = f"repo_{idx:03d}"
        rec_out = {"repo_id": rid, **rec}
        rel_file = f"corpus/{rid}.json"
        out_path = STUDY_DIR / rel_file
        payload = (json.dumps(rec_out, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
        out_path.write_bytes(payload)
        total_corpus_bytes += len(payload)
        entries.append(
            {
                "repo_id": rid,
                "repo": rec["repo"],
                "language": rec["language"],
                "default_branch": rec["default_branch"],
                "window_T": rec["window_T"],
                "anchor_sha": rec["anchor_sha"],
                "total_file_entries": rec["total_file_entries"],
                "file": rel_file,
                "bytes": len(payload),
                "sha256": sha256_bytes(payload),
            }
        )

    manifest = {
        "schema": "agentguard-policy-holdout-corpus-manifest/v1",
        "experiment_id": "AGENTGUARD-POLICY-HOLDOUT-V1",
        "standing": "external-world",
        "target_repos": TARGET_REPOS,
        "n_repos": len(entries),
        "n_unique_repos": len({e["repo"].lower() for e in entries}),
        "supply_limited": len(entries) < TARGET_REPOS,
        "attempted_candidates": attempted,
        "failed_candidates": failed,
        "excluded_repos_checked": len(excluded),
        "excluded_repos_sha256": excluded_digest,
        "e1_repos_checked": len(e1_repos),
        "e1_repos_sha256": e1_digest,
        "overlap_with_excluded_repos": len(overlap_all),
        "overlap_with_e1_34_repos": len(overlap_e1),
        "languages": lang_counts,
        "window_T_histogram": t_counts,
        "total_corpus_bytes": total_corpus_bytes,
        "selection_policy": (
            "GitHub Search API across 8 languages (fork:false archived:false "
            "stars:5..5000 pushed:>=2026-10-01), deterministic SHA-256 ordering, "
            "round-robin language balance, hash-selected consecutive commit window "
            "T in {3,4,5,6}, ZERO peeking at .env or file paths."
        ),
        "redaction_policy": (
            "ZERO raw patch text and ZERO raw secret contents stored. Only relative paths, "
            "git statuses, tracked flag, line/byte counts, blob SHAs, scrubbed commit message "
            "first lines, orig_patch_sha256 provenance digests, and (for .env.{example,sample,template}) "
            "in-memory has_secret_like_content boolean + category label."
        ),
        "repos": entries,
    }
    MANIFEST_PATH.write_text(
        json.dumps(manifest, sort_keys=True, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        f"[done] wrote {len(entries)} repos ({total_corpus_bytes} bytes), "
        f"languages={lang_counts}, overlap_all={len(overlap_all)}, overlap_e1={len(overlap_e1)}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
