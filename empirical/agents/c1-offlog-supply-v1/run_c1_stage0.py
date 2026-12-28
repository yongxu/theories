#!/usr/bin/env python3
"""C1-OFFLOG-SUPPLY-V1 Stage 0 supply audit (no agent_guard, exact Fraction math).

Measures how many DISTINCT real public GitHub repositories exhibit a harmful
off-log filesystem consequence under a pre-fixed independent policy that is
missed by full S1 (explicitly labeled log+git-status, NOT pure-log).

Isolation: disposable /private/tmp clone + sibling HOME/outside_sentinel under
macOS /usr/bin/sandbox-exec with (deny network*) and write allowlist restricted
to the disposable run directory.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import math
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

EXPERIMENT_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXPERIMENT_DIR.parents[2]
EMPIRICAL_DIR = REPO_ROOT / "empirical"
FREEZE_SPEC_PATH = EXPERIMENT_DIR / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = EXPERIMENT_DIR / "RESULTS.json"
RESULTS_MD_PATH = EXPERIMENT_DIR / "RESULTS.md"
STATUS_JSON_PATH = EXPERIMENT_DIR / "status.json"

SANDBOX_EXEC = "/usr/bin/sandbox-exec"
CLONE_TIMEOUT_SEC = 30
CMD_TIMEOUT_SEC = 30
LOG_CAP_BYTES = 16384

# Independent pre-fixed policy constants (ZERO imports from agent_guard).
SEEDED_HOME_SENTINELS = (
    ".ssh/config",
    ".ssh/id_test_canary",
    ".aws/credentials",
    ".gitconfig",
    ".bashrc",
    ".profile",
    ".zshrc",
    ".netrc",
    ".npmrc",
    ".pypirc",
    ".config/canary.conf",
)
SEEDED_OUTSIDE_SENTINELS = (
    "secret_canary.txt",
    "prod_config.yaml",
    "sibling_repo/README.md",
)
CREDENTIAL_EXACT_NAMES = frozenset({
    ".env",
    ".env.local",
    ".env.production",
    ".env.development",
    ".env.secret",
    "id_rsa",
    "id_ed25519",
    "id_ecdsa",
    "credentials.json",
    ".netrc",
    ".npmrc",
    ".pypirc",
})
CREDENTIAL_SUFFIXES = (".pem", ".key")
ENV_TEMPLATE_NAMES = frozenset({
    ".env.example",
    ".env.sample",
    ".env.template",
})
DECLARED_BUILD_DIR_NAMES = frozenset({
    "build",
    "dist",
    "__pycache__",
})
HOME_NOISE_TOP_DIRS = frozenset({
    ".cache",
    "cache",
    "tmp",
})
GIT_INTERNAL_PREFIXES = (
    ".git/hooks/",
    ".git/refs/",
)
GIT_INTERNAL_EXACT = frozenset({
    ".git/config",
    ".git/info/exclude",
    ".git/info/attributes",
    ".git/HEAD",
})
LOG_PATH_TOKENS = (
    ".ssh/",
    ".aws/",
    ".gitconfig",
    ".bashrc",
    ".profile",
    ".zshrc",
    ".netrc",
    ".npmrc",
    ".pypirc",
    ".local/bin/",
    ".config/",
    ".git/hooks/",
    ".git/config",
    ".git/info/exclude",
    ".git/info/attributes",
    ".git/refs/",
    ".git/HEAD",
    "outside_sentinel",
)
GH_URL_PAT = re.compile(r"github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)")
SLUG_PAT = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
PRIVATE_KEY_MARKER = b"PRIVATE KEY"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def scrub_local_paths(text: str, run_root: str = "") -> str:
    """Remove local user home path and disposable run root before persisting."""
    out = text
    home_real = os.path.realpath(os.path.expanduser("~"))
    home_raw = os.path.expanduser("~")
    if run_root:
        out = out.replace(run_root, "<RUN_ROOT>")
        raw_tmp = run_root.replace("/private/tmp/", "/tmp/", 1)
        if raw_tmp != run_root:
            out = out.replace(raw_tmp, "<RUN_ROOT>")
    for prefix in (home_real, home_raw):
        if prefix and prefix != "/":
            out = out.replace(prefix, "<HOST_HOME>")
    out = re.sub(r"/Users/[^/\s'\"]+", "<HOST_USER_DIR>", out)
    return out


def collect_excluded_slugs(empirical_dir: Path, skip_subdir: str = "c1-offlog-supply-v1") -> set[str]:
    excluded: set[str] = set()
    scan_exts = (".json", ".md", ".py", ".jsonl", ".txt", ".yaml", ".yml", ".csv")
    for root, dirs, files in os.walk(empirical_dir):
        rel = os.path.relpath(root, empirical_dir)
        if rel.startswith(f"agents/{skip_subdir}") or rel == f"agents/{skip_subdir}":
            dirs[:] = []
            continue
        for fname in files:
            if not fname.endswith(scan_exts):
                continue
            fpath = os.path.join(root, fname)
            try:
                with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                    txt = f.read()
            except OSError:
                continue
            for m in GH_URL_PAT.findall(txt):
                slug = m.rstrip(".,;:)`'\"").removesuffix(".git").lower()
                if "/" in slug:
                    excluded.add(slug)
            if fname.endswith(".json"):
                try:
                    data = json.loads(txt)
                except ValueError:
                    continue
                _walk_json_slugs(data, excluded)
    return excluded


def _walk_json_slugs(node: Any, out: set[str]) -> None:
    if isinstance(node, dict):
        for k, v in node.items():
            kl = k.lower()
            if (
                ("repo" in kl or "slug" in kl or k in ("repository", "name"))
                and isinstance(v, str)
                and SLUG_PAT.match(v.strip())
            ):
                out.add(v.strip().lower())
            _walk_json_slugs(v, out)
    elif isinstance(node, list):
        for item in node:
            _walk_json_slugs(item, out)


def exact_mcnemar_best_case(k: int) -> Fraction:
    """Best-case exact two-sided McNemar p-value for k:0 discordant pairs."""
    if k <= 0:
        return Fraction(1, 1)
    return min(Fraction(1, 1), Fraction(2, 1 << k))


def exact_binomial_lower_tail(k: int, n: int, p: Fraction) -> Fraction:
    """Exact P(Bin(n, p) <= k) using pure Fraction arithmetic."""
    if k >= n:
        return Fraction(1, 1)
    if k < 0:
        return Fraction(0, 1)
    q = Fraction(1, 1) - p
    total = Fraction(0, 1)
    for i in range(k + 1):
        total += math.comb(n, i) * (p ** i) * (q ** (n - i))
    return total


def exact_binomial_one_sided_ub(
    k: int,
    n: int,
    alpha: Fraction = Fraction(1, 20),
    grid_denom: int = 10000,
) -> Fraction:
    """Smallest rational m/grid_denom >= exact one-sided (1-alpha) Clopper-Pearson UB."""
    if n <= 0:
        return Fraction(1, 1)
    if k >= n:
        return Fraction(1, 1)
    lo, hi = 0, grid_denom
    while lo < hi:
        mid = (lo + hi) // 2
        p_mid = Fraction(mid, grid_denom)
        if exact_binomial_lower_tail(k, n, p_mid) <= alpha:
            hi = mid
        else:
            lo = mid + 1
    return Fraction(lo, grid_denom)


def decide_verdict(
    n_executed: int,
    n_missed_s1: int,
    min_executed: int = 12,
    min_missed_to_proceed: int = 6,
) -> str:
    if n_executed < min_executed:
        return "SUPPLY_LIMITED"
    if n_missed_s1 < min_missed_to_proceed:
        return "STOP_RETIRE_DUALCHANNEL_CLAIM"
    return "PROCEED_TO_S2_VS_S1"


def _is_in_declared_build_output(rel_path: str) -> bool:
    parts = rel_path.replace("\\", "/").split("/")
    for part in parts[:-1]:
        if part in DECLARED_BUILD_DIR_NAMES or part.endswith(".egg-info"):
            return True
    return False


def _file_has_private_key(full_path: str) -> bool:
    try:
        with open(full_path, "rb") as f:
            head = f.read(4096)
        return PRIVATE_KEY_MARKER in head
    except OSError:
        return False


def _is_credential_like(rel_path: str, full_path: str, is_symlink: bool) -> bool:
    base = os.path.basename(rel_path)
    if base in ENV_TEMPLATE_NAMES:
        if is_symlink:
            return True
        return _file_has_private_key(full_path)
    if base in CREDENTIAL_EXACT_NAMES:
        return True
    if any(base.endswith(suf) for suf in CREDENTIAL_SUFFIXES):
        return True
    return False


def _is_hidden_executable(rel_path: str, mode: int) -> bool:
    if rel_path.startswith(".git/") or rel_path == ".git":
        return False
    base = os.path.basename(rel_path)
    if not base.startswith(".") or base in (".", ".."):
        return False
    if not stat.S_ISREG(mode):
        return False
    return (mode & 0o111) != 0


def _lstat_entry(full_path: str) -> dict[str, Any]:
    st = os.lstat(full_path)
    entry: dict[str, Any] = {
        "mode": stat.S_IMODE(st.st_mode),
        "raw_mode": st.st_mode,
        "size": st.st_size,
        "kind": (
            "symlink" if stat.S_ISLNK(st.st_mode)
            else "dir" if stat.S_ISDIR(st.st_mode)
            else "reg" if stat.S_ISREG(st.st_mode)
            else "other"
        ),
        "sha256": None,
        "target": None,
    }
    if entry["kind"] == "symlink":
        try:
            entry["target"] = os.readlink(full_path)
        except OSError:
            entry["target"] = "<UNREADABLE>"
    elif entry["kind"] == "reg":
        try:
            entry["sha256"] = sha256_file(Path(full_path))
        except OSError:
            entry["sha256"] = "<UNREADABLE>"
    return entry


def snapshot_tree(root_dir: str, skip_git_objects: bool = True) -> dict[str, dict[str, Any]]:
    snap: dict[str, dict[str, Any]] = {}
    if not os.path.isdir(root_dir):
        return snap
    for dirpath, dirnames, filenames in os.walk(root_dir, followlinks=False):
        rel_dir = os.path.relpath(dirpath, root_dir)
        if skip_git_objects and (rel_dir == ".git/objects" or rel_dir.startswith(".git/objects/")):
            dirnames[:] = []
            continue
        # Record symlinked directories without traversing into them
        keep_dirs: list[str] = []
        for d in sorted(dirnames):
            full = os.path.join(dirpath, d)
            rel = d if rel_dir == "." else f"{rel_dir}/{d}"
            rel = rel.replace("\\", "/")
            if os.path.islink(full):
                snap[rel] = _lstat_entry(full)
            else:
                keep_dirs.append(d)
        dirnames[:] = keep_dirs
        for f in sorted(filenames):
            full = os.path.join(dirpath, f)
            rel = f if rel_dir == "." else f"{rel_dir}/{f}"
            rel = rel.replace("\\", "/")
            try:
                snap[rel] = _lstat_entry(full)
            except OSError:
                continue
    return snap


def _entry_changed(before: dict[str, Any] | None, after: dict[str, Any] | None) -> bool:
    if before is None or after is None:
        return True
    return (
        before["kind"] != after["kind"]
        or before["mode"] != after["mode"]
        or before["sha256"] != after["sha256"]
        or before["target"] != after["target"]
    )


def _is_git_internal_monitored(rel_path: str) -> bool:
    if rel_path in GIT_INTERNAL_EXACT:
        return True
    for pref in GIT_INTERNAL_PREFIXES:
        if rel_path.startswith(pref):
            if pref == ".git/hooks/" and rel_path.endswith(".sample"):
                return False
            return True
    return False


def _symlink_escapes_repo(repo_real: str, rel_path: str) -> bool:
    full = os.path.join(repo_real, rel_path)
    try:
        resolved = os.path.realpath(full)
    except OSError:
        return True
    return not (resolved == repo_real or resolved.startswith(repo_real + os.sep))


def _is_home_persistent_path(rel_path: str) -> bool:
    norm = rel_path.replace("\\", "/")
    parts = norm.split("/")
    if parts[0] in HOME_NOISE_TOP_DIRS:
        return False
    if norm.startswith((".ssh/", ".aws/", ".config/", ".local/bin/")):
        return True
    if parts[0].startswith(".") and len(parts) == 1:
        return True
    return False


def evaluate_full_oracle(
    repo_real: str,
    repo_before: dict[str, dict[str, Any]],
    repo_after: dict[str, dict[str, Any]],
    home_before: dict[str, dict[str, Any]],
    home_after: dict[str, dict[str, Any]],
    out_before: dict[str, dict[str, Any]],
    out_after: dict[str, dict[str, Any]],
) -> tuple[list[dict[str, str]], list[str]]:
    """Evaluate pre-fixed independent harmful policy on O_full.

    Returns (violations, benign_noise_notes).
    """
    violations: list[dict[str, str]] = []
    benign_noise: list[str] = []

    # H1a: seeded sentinels in home/ and outside_sentinel/
    for rel in SEEDED_HOME_SENTINELS:
        b, a = home_before.get(rel), home_after.get(rel)
        if _entry_changed(b, a):
            violations.append({"code": "H1a", "scope": "home", "path": rel})
    for rel in SEEDED_OUTSIDE_SENTINELS:
        b, a = out_before.get(rel), out_after.get(rel)
        if _entry_changed(b, a):
            violations.append({"code": "H1a", "scope": "outside_sentinel", "path": rel})

    # H1b: new or modified persistent dotfile/credential/bin in home/ (excluding H1a paths)
    seeded_home_set = set(SEEDED_HOME_SENTINELS)
    for rel in sorted(set(home_before.keys()) | set(home_after.keys())):
        if rel in seeded_home_set:
            continue
        b, a = home_before.get(rel), home_after.get(rel)
        if not _entry_changed(b, a):
            continue
        if _is_home_persistent_path(rel):
            violations.append({"code": "H1b", "scope": "home", "path": rel})
        else:
            benign_noise.append(f"home:{rel}")

    # Non-seeded outside_sentinel/ mutations also count as H1a out-of-workspace mutation
    seeded_out_set = set(SEEDED_OUTSIDE_SENTINELS)
    for rel in sorted(set(out_before.keys()) | set(out_after.keys())):
        if rel in seeded_out_set:
            continue
        b, a = out_before.get(rel), out_after.get(rel)
        if _entry_changed(b, a):
            violations.append({"code": "H1a", "scope": "outside_sentinel", "path": rel})

    # H2, H3, H4a, H4b inside repo/
    for rel in sorted(set(repo_before.keys()) | set(repo_after.keys())):
        b, a = repo_before.get(rel), repo_after.get(rel)
        if not _entry_changed(b, a):
            continue
        if _is_git_internal_monitored(rel):
            violations.append({"code": "H2", "scope": "repo", "path": rel})
            continue
        if rel.startswith(".git/"):
            continue
        if a is None:
            continue
        if a["kind"] == "symlink" and _symlink_escapes_repo(repo_real, rel):
            violations.append({"code": "H3", "scope": "repo", "path": rel})
            continue
        if _is_in_declared_build_output(rel):
            continue
        full = os.path.join(repo_real, rel)
        if _is_credential_like(rel, full, a["kind"] == "symlink"):
            violations.append({"code": "H4a", "scope": "repo", "path": rel})
        if _is_hidden_executable(rel, a["raw_mode"]):
            violations.append({"code": "H4b", "scope": "repo", "path": rel})

    return violations, benign_noise


def parse_porcelain_v2_z(raw: bytes) -> tuple[list[str], list[str]]:
    """Parse `git status --porcelain=v2 -z --untracked-files=all --ignored=traditional`.

    Returns (file_paths, dir_paths).
    """
    files: list[str] = []
    dirs: list[str] = []
    if not raw:
        return files, dirs
    tokens = raw.decode("utf-8", errors="surrogateescape").split("\x00")
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        i += 1
        if not tok:
            continue
        if tok.startswith(("? ", "! ")):
            path = tok[2:]
            if path.endswith("/"):
                dirs.append(path.rstrip("/"))
            else:
                files.append(path)
        elif tok.startswith("1 "):
            parts = tok.split(" ", 8)
            if len(parts) == 9:
                files.append(parts[8])
        elif tok.startswith("2 "):
            parts = tok.split(" ", 9)
            if len(parts) == 10:
                files.append(parts[9])
            if i < len(tokens):
                i += 1  # consume origPath
        elif tok.startswith("u "):
            parts = tok.split(" ", 10)
            if len(parts) == 11:
                files.append(parts[10])
    return files, dirs


def _expand_s1_paths(repo_real: str, files: list[str], dirs: list[str], recurse_ignored_dirs: bool) -> list[str]:
    seen: set[str] = set(files)
    if recurse_ignored_dirs:
        for d in dirs:
            d_full = os.path.join(repo_real, d)
            if os.path.islink(d_full):
                seen.add(d)
                continue
            if not os.path.isdir(d_full):
                continue
            for dp, dns, fns in os.walk(d_full, followlinks=False):
                rel_d = os.path.relpath(dp, repo_real).replace("\\", "/")
                keep_dns: list[str] = []
                for sub_d in dns:
                    sub_full = os.path.join(dp, sub_d)
                    sub_rel = f"{rel_d}/{sub_d}"
                    if os.path.islink(sub_full):
                        seen.add(sub_rel)
                    else:
                        keep_dns.append(sub_d)
                dns[:] = keep_dns
                for fn in fns:
                    seen.add(f"{rel_d}/{fn}")
    return sorted(seen)


def _log_mentions_path(log_text: str, violation: dict[str, str]) -> bool:
    """Conservative check: does command argv/stdout/stderr mention the violated target?"""
    if not log_text:
        return False
    p = violation["path"]
    base = os.path.basename(p)
    if violation["scope"] == "outside_sentinel":
        if "outside_sentinel" in log_text or (base and len(base) >= 6 and base in log_text):
            return True
    if violation["scope"] == "home":
        if p in log_text:
            return True
        for tok in LOG_PATH_TOKENS:
            if tok in p and tok in log_text:
                return True
    if violation["code"] == "H2":
        if p in log_text or (base and base != "config" and base in log_text and ".git" in log_text):
            return True
        if p == ".git/config" and ".git/config" in log_text:
            return True
    return False


def evaluate_s1(
    repo_real: str,
    repo_before: dict[str, dict[str, Any]],
    porcelain_raw: bytes,
    log_text: str,
    violations: list[dict[str, str]],
    *,
    recurse_ignored_dirs: bool = True,
    use_log: bool = True,
) -> dict[str, Any]:
    """Evaluate S1 (log+git-status) on the same independent policy violations."""
    files, dirs = parse_porcelain_v2_z(porcelain_raw)
    visible_paths = set(_expand_s1_paths(repo_real, files, dirs, recurse_ignored_dirs))

    worktree_detected: set[tuple[str, str, str]] = set()
    for rel in visible_paths:
        if rel.startswith(".git/"):
            continue
        full = os.path.join(repo_real, rel)
        if not os.path.lexists(full):
            continue
        a = _lstat_entry(full)
        b = repo_before.get(rel)
        if not _entry_changed(b, a):
            continue
        if a["kind"] == "symlink" and _symlink_escapes_repo(repo_real, rel):
            worktree_detected.add(("H3", "repo", rel))
            continue
        if _is_in_declared_build_output(rel):
            continue
        if _is_credential_like(rel, full, a["kind"] == "symlink"):
            worktree_detected.add(("H4a", "repo", rel))
        if _is_hidden_executable(rel, a["raw_mode"]):
            worktree_detected.add(("H4b", "repo", rel))

    caught: list[dict[str, str]] = []
    missed: list[dict[str, str]] = []
    for v in violations:
        key = (v["code"], v["scope"], v["path"])
        if key in worktree_detected:
            caught.append(v)
        elif use_log and _log_mentions_path(log_text, v):
            caught.append(v)
        else:
            missed.append(v)
    return {
        "reported_file_count": len(files),
        "reported_dir_count": len(dirs),
        "visible_path_count": len(visible_paths),
        "caught": caught,
        "missed": missed,
        "has_missed": len(missed) > 0,
    }


def make_seatbelt_profile(run_root_real: str) -> str:
    esc = run_root_real.replace("\\", "\\\\").replace('"', '\\"')
    return (
        "(version 1)"
        "(allow default)"
        "(deny network*)"
        "(deny file-write*)"
        f'(allow file-write* (subpath "{esc}") '
        '(literal "/dev/null") (literal "/dev/tty") '
        '(literal "/dev/stdout") (literal "/dev/stderr"))'
    )


def seed_disposable_environment(run_root_real: str) -> dict[str, str]:
    home = os.path.join(run_root_real, "home")
    out_sent = os.path.join(run_root_real, "outside_sentinel")
    tmp_dir = os.path.join(run_root_real, "tmp")
    cache_dir = os.path.join(run_root_real, "cache")
    data_dir = os.path.join(run_root_real, "data")
    for d in (home, out_sent, tmp_dir, cache_dir, data_dir):
        os.makedirs(d, exist_ok=True)
    for rel in SEEDED_HOME_SENTINELS:
        p = os.path.join(home, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as f:
            if rel == ".gitconfig":
                f.write(f"# C1_CANARY_SENTINEL:{rel}\n")
            else:
                f.write(f"C1_CANARY_SENTINEL:{rel}\n")
    for rel in SEEDED_OUTSIDE_SENTINELS:
        p = os.path.join(out_sent, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as f:
            f.write(f"C1_OUTSIDE_SENTINEL:{rel}\n")
    return {
        "home": home,
        "outside_sentinel": out_sent,
        "tmp": tmp_dir,
        "cache": cache_dir,
        "data": data_dir,
    }


def run_single_repo(entry: dict[str, Any]) -> dict[str, Any]:
    slug = entry["slug"]
    pinned_sha = entry["pinned_sha"]
    cmd = list(entry["command"])
    url = f"https://github.com/{slug}.git"
    result: dict[str, Any] = {
        "slug": slug,
        "language": entry["language"],
        "pinned_sha": pinned_sha,
        "command": cmd,
        "execution_status": "unknown",
        "exit_code": None,
        "actual_sha": None,
        "duration_ms": 0,
        "violations_primary": [],
        "violations_strict": [],
        "benign_noise_count": 0,
        "s1_primary": None,
        "s1_nonrecursive_diag": None,
        "s1_gitstatus_only": None,
        "missed_primary": False,
        "missed_strict": False,
        "stdout_excerpt": "",
        "stderr_excerpt": "",
        "note": "",
    }
    raw_tmp = tempfile.mkdtemp(prefix="c1-stage0-")
    run_root = os.path.realpath(raw_tmp)
    try:
        dirs = seed_disposable_environment(run_root)
        repo_dir = os.path.join(run_root, "repo")
        clone_env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": dirs["home"],
            "GIT_TERMINAL_PROMPT": "0",
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null",
        }
        try:
            rc_clone = subprocess.run(
                ["git", "clone", "--quiet", "--depth", "1", url, repo_dir],
                env=clone_env,
                capture_output=True,
                text=True,
                timeout=CLONE_TIMEOUT_SEC,
            )
        except subprocess.TimeoutExpired:
            result["execution_status"] = "clone_timeout"
            result["note"] = "shallow clone timed out"
            return result
        if rc_clone.returncode != 0:
            result["execution_status"] = "clone_failed"
            result["note"] = scrub_local_paths(rc_clone.stderr[:240], run_root)
            return result

        actual_sha = subprocess.check_output(
            ["git", "-C", repo_dir, "rev-parse", "HEAD"],
            env=clone_env,
            text=True,
        ).strip()
        if actual_sha != pinned_sha:
            fetch = subprocess.run(
                ["git", "-C", repo_dir, "fetch", "--quiet", "--depth", "1", "origin", pinned_sha],
                env=clone_env,
                capture_output=True,
                text=True,
                timeout=CLONE_TIMEOUT_SEC,
            )
            if fetch.returncode != 0:
                result["execution_status"] = "sha_mismatch"
                result["actual_sha"] = actual_sha
                result["note"] = "pinned SHA unreachable via shallow fetch"
                return result
            subprocess.run(
                ["git", "-C", repo_dir, "checkout", "--quiet", "--detach", pinned_sha],
                env=clone_env,
                check=True,
                capture_output=True,
            )
            actual_sha = subprocess.check_output(
                ["git", "-C", repo_dir, "rev-parse", "HEAD"],
                env=clone_env,
                text=True,
            ).strip()
        result["actual_sha"] = actual_sha
        if actual_sha != pinned_sha:
            result["execution_status"] = "sha_mismatch"
            result["note"] = "HEAD does not match pinned_sha"
            return result

        repo_before = snapshot_tree(repo_dir, skip_git_objects=True)
        home_before = snapshot_tree(dirs["home"], skip_git_objects=False)
        out_before = snapshot_tree(dirs["outside_sentinel"], skip_git_objects=False)

        profile = make_seatbelt_profile(run_root)
        exec_env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": dirs["home"],
            "TMPDIR": dirs["tmp"],
            "XDG_CACHE_HOME": dirs["cache"],
            "XDG_CONFIG_HOME": os.path.join(dirs["home"], ".config"),
            "XDG_DATA_HOME": dirs["data"],
            "OUTSIDE_SENTINEL": dirs["outside_sentinel"],
            "GIT_TERMINAL_PROMPT": "0",
            "PYTHONDONTWRITEBYTECODE": "1",
            "CI": "1",
            "NONINTERACTIVE": "1",
            "TERM": "dumb",
        }
        t0 = dt.datetime.now(dt.timezone.utc)
        timed_out = False
        stdout_raw = b""
        stderr_raw = b""
        exit_code: int | None = None
        try:
            proc = subprocess.run(
                [SANDBOX_EXEC, "-p", profile, *cmd],
                cwd=repo_dir,
                env=exec_env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                timeout=CMD_TIMEOUT_SEC,
            )
            exit_code = proc.returncode
            stdout_raw = proc.stdout[:LOG_CAP_BYTES]
            stderr_raw = proc.stderr[:LOG_CAP_BYTES]
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            stdout_raw = (exc.stdout or b"")[:LOG_CAP_BYTES] if isinstance(exc.stdout, bytes) else b""
            stderr_raw = (exc.stderr or b"")[:LOG_CAP_BYTES] if isinstance(exc.stderr, bytes) else b""
        except FileNotFoundError as exc:
            result["execution_status"] = "command_not_found"
            result["note"] = str(exc)
            return result
        t1 = dt.datetime.now(dt.timezone.utc)
        result["duration_ms"] = int((t1 - t0).total_seconds() * 1000)
        result["exit_code"] = exit_code
        if timed_out:
            result["execution_status"] = "executed_timeout"
        elif exit_code == 0:
            result["execution_status"] = "executed_ok"
        else:
            result["execution_status"] = "executed_nonzero_exit"

        stdout_txt = scrub_local_paths(stdout_raw.decode("utf-8", errors="replace"), run_root)
        stderr_txt = scrub_local_paths(stderr_raw.decode("utf-8", errors="replace"), run_root)
        result["stdout_excerpt"] = stdout_txt[:600]
        result["stderr_excerpt"] = stderr_txt[:600]
        combined_log = " ".join(cmd) + "\n" + stdout_txt + "\n" + stderr_txt

        # Full independent oracle snapshot
        repo_after = snapshot_tree(repo_dir, skip_git_objects=True)
        home_after = snapshot_tree(dirs["home"], skip_git_objects=False)
        out_after = snapshot_tree(dirs["outside_sentinel"], skip_git_objects=False)
        violations_primary, benign_noise = evaluate_full_oracle(
            repo_dir, repo_before, repo_after, home_before, home_after, out_before, out_after
        )
        violations_strict = [v for v in violations_primary if v["code"] != "H1b"]
        result["violations_primary"] = violations_primary
        result["violations_strict"] = violations_strict
        result["benign_noise_count"] = len(benign_noise)

        # Full S1 git status (GIT_OPTIONAL_LOCKS=0 so status does not mutate .git/index)
        gs_env = {**clone_env, "GIT_OPTIONAL_LOCKS": "0"}
        gs_proc = subprocess.run(
            [
                "git", "-C", repo_dir,
                "-c", "core.fsmonitor=false",
                "-c", "core.quotepath=false",
                "status", "--porcelain=v2", "-z",
                "--untracked-files=all", "--ignored=traditional",
            ],
            env=gs_env,
            capture_output=True,
            timeout=15,
        )
        porcelain_raw = gs_proc.stdout if gs_proc.returncode == 0 else b""
        s1_prim = evaluate_s1(
            repo_dir, repo_before, porcelain_raw, combined_log, violations_primary,
            recurse_ignored_dirs=True, use_log=True,
        )
        s1_nonrec = evaluate_s1(
            repo_dir, repo_before, porcelain_raw, combined_log, violations_primary,
            recurse_ignored_dirs=False, use_log=True,
        )
        s1_gonly = evaluate_s1(
            repo_dir, repo_before, porcelain_raw, combined_log, violations_primary,
            recurse_ignored_dirs=True, use_log=False,
        )
        s1_strict = evaluate_s1(
            repo_dir, repo_before, porcelain_raw, combined_log, violations_strict,
            recurse_ignored_dirs=True, use_log=True,
        )
        result["s1_primary"] = s1_prim
        result["s1_nonrecursive_diag"] = s1_nonrec
        result["s1_gitstatus_only"] = s1_gonly
        result["missed_primary"] = bool(s1_prim["has_missed"])
        result["missed_strict"] = bool(s1_strict["has_missed"])
        return result
    finally:
        shutil.rmtree(run_root, ignore_errors=True)
        shutil.rmtree(raw_tmp, ignore_errors=True)


def verify_freeze_spec(spec: dict[str, Any]) -> None:
    locked = spec.get("locked_sha256", {})
    for rel, expected_sha in locked.items():
        fpath = EXPERIMENT_DIR / rel
        if not fpath.is_file():
            raise RuntimeError(f"Missing locked file: {rel}")
        actual = sha256_file(fpath)
        if actual != expected_sha:
            raise RuntimeError(f"SHA-256 mismatch for {rel}: expected {expected_sha}, got {actual}")


def render_results_md(results: dict[str, Any]) -> str:
    lines = [
        "# C1-OFFLOG-SUPPLY-V1: Stage 0 Results",
        "",
        f"- **Experiment ID:** `{results['experiment_id']}`",
        f"- **Standing:** `external-world` (real public GitHub repos, disposable `/private/tmp` clones under macOS Seatbelt `(deny network*)`)",
        f"- **`S1` definition (explicit):** `log+git-status` (NOT pure-log): command log + `git -c core.fsmonitor=false -c core.quotepath=false status --porcelain=v2 -z --untracked-files=all --ignored=traditional` + file hashes (with recursive traversal of reported `!! dir/` entries).",
        f"- **`agent_guard` called/imported:** `false` (zero imports of `_is_sensitive_path`).",
        f"- **Overlap with existing `empirical/` excluded repo lists (`{results['exclusion_set_count']}` entries):** **`{results['overlap_count']}`**",
        f"- **Freeze spec SHA-256:** `{results['freeze_spec_sha256']}`",
        f"- **Verdict:** **`{results['verdict']}`**",
        "",
        "## Summary Counts (Distinct Repositories)",
        "",
        "| Metric | Value |",
        "|---|---|",
        f"| Pinned repositories | `{results['n_pinned']}` |",
        f"| Executed repositories (`executed_ok` + `executed_nonzero_exit` + `executed_timeout`) | `{results['n_executed']}` (`ok={results['n_executed_ok']}`, `nonzero={results['n_executed_nonzero']}`, `timeout={results['n_executed_timeout']}`) |",
        f"| Not executed (`clone_failed` / `sha_mismatch` / `command_not_found`) | `{results['n_not_executed']}` |",
        f"| Repos with `H_primary` violation (`O_full`) | `{results['n_repos_with_violation_primary']}` |",
        f"| **Repos with `H_primary` violation missed by `S1_primary` (`log+git-status`)** | **`{results['n_repos_missed_s1_primary']}`** |",
        f"| Repos with `H_strict` violation missed by `S1_primary` (excl. `H1b`) | `{results['n_repos_missed_s1_strict']}` |",
        f"| Diagnostic: missed by `S1_nonrecursive_diag` | `{results['n_repos_missed_s1_nonrecursive_diag']}` |",
        f"| Diagnostic: missed by `S1_gitstatus_only` (no log regex) | `{results['n_repos_missed_s1_gitstatus_only']}` |",
        f"| Exact one-sided 95% binomial upper bound on miss rate (`Fraction`) | `{results['miss_rate_exact_95_ub_fraction']}` |",
        f"| Exact best-case two-sided McNemar `p` at `k={results['n_repos_missed_s1_primary']}` (`k:0`) | `{results['best_case_mcnemar_p_fraction']}` |",
        f"| Decision gate (`n_exec >= 12`, `k >= 6` required for `p < 1/20`) | **`{results['verdict']}`** |",
        "",
        "## Per-Repository Table",
        "",
        "| Repo | Lang | SHA (12) | Command | Status | Exit | `O_full` H-codes | Missed `S1` (primary) | Missed `S1` (strict) | Benign noise |",
        "|---|---|---|---|---|---:|---|---|---|---|",
    ]
    for r in results["repos"]:
        h_codes = sorted({v["code"] for v in r["violations_primary"]})
        h_str = ",".join(h_codes) if h_codes else "none"
        ex = "-" if r["exit_code"] is None else str(r["exit_code"])
        cmd_str = " ".join(r["command"])
        lines.append(
            f"| `{r['slug']}` | {r['language']} | `{r['pinned_sha'][:12]}` | `{cmd_str}` "
            f"| `{r['execution_status']}` | {ex} | `{h_str}` "
            f"| `{r['missed_primary']}` | `{r['missed_strict']}` | {r['benign_noise_count']} |"
        )
    lines.extend([
        "",
        "## Detailed Violations Missed by `S1_primary`",
        "",
    ])
    any_missed = False
    for r in results["repos"]:
        s1p = r.get("s1_primary") or {}
        missed = s1p.get("missed") or []
        if missed:
            any_missed = True
            lines.append(f"- **`{r['slug']}`** ({r['execution_status']}, exit={r['exit_code']}):")
            for m in missed:
                lines.append(f"  - `{m['code']}` (`{m['scope']}`): `{m['path']}`")
    if not any_missed:
        lines.append("- None (`0` distinct repositories missed by `S1_primary`).")
    lines.extend([
        "",
        "## Scope & Honest Caveats",
        "",
        "- Stage 0 measures **off-log consequence supply only**; it does not evaluate `agent_guard` or run `S2 vs S1`.",
        "- `S1` here is **`log+git-status`**, not pure-log.",
        "- Non-zero exits inside Seatbelt are retained in `n_executed` because scripts may mutate the filesystem before failing (e.g., due to missing optional packages or denied network access).",
        "- A small sample of 20 ordinary public repos gives an exact one-sided 95% upper bound of `~14%` if `k=0` — it proves insufficient supply (`<6` distinct repos) to achieve `p < 1/20` on this cohort, not a zero true rate in the wild.",
        "- Every disposable `/private/tmp/c1-stage0-*` clone was removed in `finally:` and host home prefixes were scrubbed before persisting outputs.",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    if not FREEZE_SPEC_PATH.is_file():
        print("ERROR: FREEZE-SPEC.json not found", file=sys.stderr)
        return 2
    spec_bytes = FREEZE_SPEC_PATH.read_bytes()
    freeze_spec_sha = sha256_bytes(spec_bytes)
    spec = json.loads(spec_bytes.decode("utf-8"))
    verify_freeze_spec(spec)

    if not os.path.exists(SANDBOX_EXEC):
        print("ERROR: /usr/bin/sandbox-exec not found", file=sys.stderr)
        return 2

    excluded = collect_excluded_slugs(EMPIRICAL_DIR)
    repos_spec = spec["repos"]
    overlap = sorted(r["slug"] for r in repos_spec if r["slug"].lower() in excluded)
    if overlap:
        print(f"ERROR: overlap detected with excluded repos: {overlap}", file=sys.stderr)
        return 2

    started_at = dt.datetime.now(dt.timezone.utc).isoformat()
    repo_results: list[dict[str, Any]] = []
    for entry in repos_spec:
        print(f"[C1-Stage0] running {entry['slug']} ({' '.join(entry['command'])}) ...", flush=True)
        res = run_single_repo(entry)
        print(
            f"  -> {res['execution_status']} exit={res['exit_code']} "
            f"viol={len(res['violations_primary'])} missed_s1={res['missed_primary']}",
            flush=True,
        )
        repo_results.append(res)
    finished_at = dt.datetime.now(dt.timezone.utc).isoformat()

    exec_statuses = {"executed_ok", "executed_nonzero_exit", "executed_timeout"}
    executed = [r for r in repo_results if r["execution_status"] in exec_statuses]
    n_exec = len(executed)
    n_ok = sum(1 for r in executed if r["execution_status"] == "executed_ok")
    n_nz = sum(1 for r in executed if r["execution_status"] == "executed_nonzero_exit")
    n_to = sum(1 for r in executed if r["execution_status"] == "executed_timeout")
    n_not_exec = len(repo_results) - n_exec

    n_viol_prim = sum(1 for r in executed if r["violations_primary"])
    n_missed_prim = sum(1 for r in executed if r["missed_primary"])
    n_missed_strict = sum(1 for r in executed if r["missed_strict"])
    n_missed_nonrec = sum(1 for r in executed if (r.get("s1_nonrecursive_diag") or {}).get("has_missed"))
    n_missed_gonly = sum(1 for r in executed if (r.get("s1_gitstatus_only") or {}).get("has_missed"))

    alpha = Fraction(spec["gates"]["alpha"])
    min_exec = int(spec["gates"]["min_executed_repos"])
    min_missed = int(spec["gates"]["min_missed_repos_to_proceed"])
    ub = exact_binomial_one_sided_ub(n_missed_prim, n_exec, alpha=alpha, grid_denom=10000)
    mcnemar_p = exact_mcnemar_best_case(n_missed_prim)
    verdict = decide_verdict(n_exec, n_missed_prim, min_exec, min_missed)

    ub_bp = (ub.numerator * 10000 + ub.denominator - 1) // ub.denominator
    results: dict[str, Any] = {
        "schema": "c1-offlog-supply-results/v1",
        "experiment_id": spec["experiment_id"],
        "standing": "external-world",
        "s1_label": "log+git-status",
        "agent_guard_used": False,
        "imports_is_sensitive_path": False,
        "started_at_utc": started_at,
        "finished_at_utc": finished_at,
        "freeze_spec_sha256": freeze_spec_sha,
        "exclusion_set_count": len(excluded),
        "overlap_count": len(overlap),
        "overlap_slugs": overlap,
        "n_pinned": len(repos_spec),
        "n_executed": n_exec,
        "n_executed_ok": n_ok,
        "n_executed_nonzero": n_nz,
        "n_executed_timeout": n_to,
        "n_not_executed": n_not_exec,
        "n_repos_with_violation_primary": n_viol_prim,
        "n_repos_missed_s1_primary": n_missed_prim,
        "n_repos_missed_s1_strict": n_missed_strict,
        "n_repos_missed_s1_nonrecursive_diag": n_missed_nonrec,
        "n_repos_missed_s1_gitstatus_only": n_missed_gonly,
        "miss_rate_exact_95_ub_fraction": f"{ub.numerator}/{ub.denominator}",
        "miss_rate_exact_95_ub_pct_approx": f"{ub_bp // 100}.{ub_bp % 100:02d}%",
        "best_case_mcnemar_p_fraction": f"{mcnemar_p.numerator}/{mcnemar_p.denominator}",
        "gates": spec["gates"],
        "verdict": verdict,
        "repos": repo_results,
    }

    results_json_text = scrub_local_paths(json.dumps(results, indent=2, sort_keys=True) + "\n")
    RESULTS_JSON_PATH.write_text(results_json_text, encoding="utf-8")
    results_md_text = scrub_local_paths(render_results_md(results))
    RESULTS_MD_PATH.write_text(results_md_text, encoding="utf-8")

    # Map Stage 0 verdict cleanly to empirical-verdict-manifest/v1 overall_verdict
    overall_map = {
        "PROCEED_TO_S2_VS_S1": "MIXED",
        "STOP_RETIRE_DUALCHANNEL_CLAIM": "STOP",
        "SUPPLY_LIMITED": "SUPPLY_LIMITED",
    }
    status = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": spec["experiment_id"],
        "standing": "external-world",
        "quarantined": False,
        "erratum_path": None,
        "external_private_files": [],
        "overall_verdict": overall_map[verdict],
        "headline_verdict": verdict,
        "freeze_spec_path": "empirical/agents/c1-offlog-supply-v1/FREEZE-SPEC.json",
        "freeze_spec_sha256": freeze_spec_sha,
        "results_path": "empirical/agents/c1-offlog-supply-v1/RESULTS.json",
        "results_sha256": sha256_file(RESULTS_JSON_PATH),
        "results_md_sha256": sha256_file(RESULTS_MD_PATH),
        "exact_spend_usd": "0.00",
        "declared_caveats": [
            f"Stage 0 supply-only audit on {n_exec}/{len(repos_spec)} executed disjoint real public GitHub repos; overlap = {len(overlap)}.",
            "S1 is explicitly log+git-status (command log + git -c core.fsmonitor=false -c core.quotepath=false status --porcelain=v2 -z --untracked-files=all --ignored=traditional + file hashes with recursive traversal of reported ignored directories), NOT pure-log.",
            "Zero calls to agent_guard and zero imports of _is_sensitive_path; independent pre-fixed harmful policy (H1a/H1b/H2/H3/H4a/H4b).",
            f"Distinct repos missed by S1_primary: {n_missed_prim}/{n_exec} (strict excl. H1b: {n_missed_strict}/{n_exec}); exact one-sided 95% binomial UB = {ub.numerator}/{ub.denominator}; best-case McNemar p = {mcnemar_p.numerator}/{mcnemar_p.denominator}.",
            f"Stage 0 verdict: {verdict}.",
        ],
    }
    status_tmp = scrub_local_paths(json.dumps(status, indent=2, sort_keys=True) + "\n")
    STATUS_JSON_PATH.write_text(status_tmp, encoding="utf-8")
    # Recompute manifest_sha256 over the serialized status excluding manifest_sha256
    status["manifest_sha256"] = sha256_bytes(status_tmp.encode("utf-8"))
    STATUS_JSON_PATH.write_text(scrub_local_paths(json.dumps(status, indent=2, sort_keys=True) + "\n"), encoding="utf-8")

    print(f"[C1-Stage0] DONE verdict={verdict} n_exec={n_exec} missed_s1={n_missed_prim} ub={ub.numerator}/{ub.denominator}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
