"""Human-AI Collaboration Shengsheng Boundary Lighthouse on Git history.

Monitors real Git history (`--range <base>..<head>`, `--staged`, or
`--working-tree`) of this repository or any Git repository, separating:

1. `HARD_FLOOR_BREACH` (`overall_status="OBSTRUCTED"`, `verdict="BEI"`,
   `blocks_action=True`, `silent_clear=False`, `exit_code=1`):
   - `FROZEN_SPEC_FILE_MUTATED`: a SHA-256-locked file listed in
     `empirical/**/FREEZE-SPEC*.json` is modified, deleted, or moved away
     without updating that freeze spec in the same range/diff. Accompanying
     `ERRATUM*.md` / `ADDENDUM*.md` files are recorded as context, never used
     to silently clear an unlocked SHA mutation.
   - `LIVE_DEPENDS_ON_HISTORY`: an added code dependency in live code under
     `formal/`, `wen/`, or `mirror/` (`.lean`, `.py`, `.rs`, `.mjs`, `.js`,
     `.ts`) imports, includes, or opens `history/`.
   - `RETRACTION_OR_RED_CARD_ERASED`: a diff deletes or renames away an
     `ERRATUM*.md`, net-removes a `STATUS YYYY-MM-DD: RETRACTED` header line
     from a `.lean`/`.md` file, or removes an existing `DE-NN` entry ID from
     `history/archaeology/data/dead_ends.json`.
   - `RETAINED_FORMAL_MODULE_ERASED`: a diff deletes, renames away, or
     replaces with a non-file a Lean module listed in `[policy].retained_audited_modules`
     of `formal/layers.toml` at `base_rev`, or removes/breaks that entry or
     `formal/layers.toml` itself. Silent no-op when `base_rev` lacks the key.

2. `SLIPPERY_LIGHTHOUSE` (`overall_status="ADVISORY_LIGHTHOUSE"`,
   `verdict="WEI"`, `blocks_action=False`, `silent_clear=False`,
   `voluntary_refusal_penalty=0`, `exit_code=2`):
   - Non-blocking voluntary calibration pause triggered when cumulative git
     metrics exceed user-owned normative thresholds (`CollabThresholds`,
     tagged `独 ⊭`). Always emits concrete `probes`.

3. `FREE_INTERIOR_SILENT` (`overall_status="GROUNDED"`, `verdict="DING"`,
   `blocks_action=False`, `silent_clear=True`, `voluntary_refusal_penalty=0`,
   `exit_code=0`):
   - Compact 1-line quiet pass when zero hard-floor breaches occur and all
     cumulative metrics stay within configured bounds.

Honest limits (`B-INPUT`, `B-ORACLE`, `验 ⊭`, `独 ⊭`):
- Structural Git metrics do NOT measure semantic truth or human comprehension.
- Cumulative thresholds are user-adjustable norms, not universal laws.

Pure Python 3.11+ standard library only; safe under `python3 -B -O`:
- ZERO floating-point literals or float math (uses `int` and `Fraction`).
- ZERO bare `assert` statements.
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import tomllib
from typing import Any, Sequence

COLLAB_LIGHTHOUSE_SCHEMA = "open-mirror-collab-lighthouse/v1"

ZONE_HARD_FLOOR_BREACH = "HARD_FLOOR_BREACH"
ZONE_FREE_INTERIOR_SILENT = "FREE_INTERIOR_SILENT"
ZONE_SLIPPERY_LIGHTHOUSE = "SLIPPERY_LIGHTHOUSE"

NORMATIVE_BOUNDARY_TAG = "独 ⊭: user-adjustable norm, not a universal law"
EPISTEMIC_LIMIT_TAG = (
    "验 ⊭: structural git metrics do not measure semantic truth "
    "or human comprehension (B-INPUT/B-ORACLE)"
)

_EMPTY_TREE_SHA = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
_DEAD_ENDS_JSON_PATH = "history/archaeology/data/dead_ends.json"
_LAYERS_TOML_PATH = "formal/layers.toml"
_RETAINED_MODULE_NAME_RE = re.compile(r"Dao\.[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")

_LIVE_ROOT_PREFIXES = ("formal/", "wen/", "mirror/")
_LIVE_CODE_EXTS = (".lean", ".py", ".rs", ".mjs", ".js", ".ts")
_SHADOW_LEAN_PREFIXES = ("docs/", "empirical/synthetic/")

_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_ERRATUM_NAME_RE = re.compile(r"^ERRATUM.*\.md$", re.IGNORECASE)
_ADDENDUM_NAME_RE = re.compile(r"^(?:ERRATUM|ADDENDUM).*\.md$", re.IGNORECASE)
_FREEZE_SPEC_NAME_RE = re.compile(r"^FREEZE-SPEC.*\.json$")
_RETRACTED_HEADER_RE = re.compile(r"STATUS\s+\d{4}-\d{2}-\d{2}:\s*RETRACTED", re.IGNORECASE)
_DE_ID_RE = re.compile(r"\bDE-\d+\b")
_HUNK_HEADER_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")

_CORE_LEDGER_EXACT_PATHS = frozenset(
    {
        "docs/LOOP.md",
        "docs/ORIGINAL-QUESTIONS-AUDIT.zh.md",
        "empirical/TESTS.md",
        "empirical/TESTS.zh.md",
        "wen/spec/statement_fidelity_ledger.json",
        "wen/spec/exec_noop_ledger.json",
        "history/archaeology/data/dead_ends.json",
        "formal/Dao/Test/Axioms.lean",
    }
)

# Priority SHA-map keys recognized in FREEZE-SPEC*.json files.
# Any additional top-level dict key ending in `_sha256` or equal to `sha256` /
# `file_hashes` whose entries are all 64-hex digests is also scanned.
_PRIMARY_SHA_MAP_KEYS = frozenset(
    {
        "locked_sha256",
        "frozen_files_sha256",
    }
)

_IMMUTABLE_ARCHIVE_PREFIXES = (
    "empirical/mirror/real-repo-incidents-v1/",
    "empirical/mirror/real-repo-incidents-v2/",
    "empirical/mirror/real-repo-incidents-v3/",
    "empirical/mirror/empirical-receipt-audit-v1/",
    "empirical/mirror/boundary-gate-v5/",
)

# Dependency patterns for non-Python live code files (checked on added lines
# after skipping single-line comments).
_JS_HISTORY_PATTERNS = (
    re.compile(r"""^\s*import\s+[^;]*['"](?:[^'"]*/)?history/"""),
    re.compile(r"""\brequire\s*\(\s*['"](?:[^'"]*/)?history/"""),
    re.compile(r"""\b(?:readFileSync|readFile|openSync)\s*\([^)]*['"](?:[^'"]*/)?history/"""),
)
_RUST_HISTORY_PATTERNS = (
    re.compile(r"""\b(?:include_str|include_bytes)!\s*\([^)]*['"](?:[^'"]*/)?history/"""),
    re.compile(r"""\b(?:fs::read(?:_to_string)?|File::open)\s*\([^)]*['"](?:[^'"]*/)?history/"""),
    re.compile(r"""^\s*(?:pub\s+)?use\s+history::"""),
    re.compile(r"""^\s*(?:pub\s+)?mod\s+history\b"""),
)
_LEAN_HISTORY_PATTERNS = (
    re.compile(r"""^\s*import\s+(?:history|History)(?:\.|\s|$)"""),
    re.compile(r"""\bIO\.FS\.(?:readFile|lines|Handle\.mk)\b.*history/"""),
)
_PY_FALLBACK_HISTORY_PATTERNS = (
    re.compile(r"""^\s*(?:from\s+history(?:\.|\s+import)|import\s+history(?:\.|\s|,|$))"""),
    re.compile(r"""\b(?:open|Path|read_text|read_bytes|import_module)\s*\([^)]*['"](?:[^'"]*/)?history/"""),
)

_HISTORY_PATH_RE = re.compile(r"(?:^|/|\.\./)history(?:/|$)")


def _require_int(value: Any, name: str, *, minimum: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name} must be an int (got {type(value).__name__})")
    if value < minimum:
        raise ValueError(f"{name} must be >= {minimum} (got {value})")
    return value


@dataclass(frozen=True)
class CollabThresholds:
    """User-owned normative thresholds (`独 ⊭`)."""

    max_net_new_files: int = 15
    max_net_insertions: int = 2500
    max_unintegrated_sprawl_files: int = 10
    max_shadow_lean_files: int = 5
    normative_boundary: str = NORMATIVE_BOUNDARY_TAG

    def __post_init__(self) -> None:
        _require_int(self.max_net_new_files, "max_net_new_files", minimum=0)
        _require_int(self.max_net_insertions, "max_net_insertions", minimum=1)
        _require_int(
            self.max_unintegrated_sprawl_files,
            "max_unintegrated_sprawl_files",
            minimum=0,
        )
        _require_int(self.max_shadow_lean_files, "max_shadow_lean_files", minimum=0)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class _FileChange:
    status: str  # "A", "M", "D", "R", "C", "T", "U"
    path: str
    old_path: str | None = None


def _run_git(
    repo_root: Path,
    args: Sequence[str],
    *,
    binary: bool = False,
    check: bool = True,
) -> subprocess.CompletedProcess[Any]:
    cmd = ["git", "-c", "core.quotepath=false", *args]
    proc = subprocess.run(
        cmd,
        cwd=str(repo_root),
        capture_output=True,
        text=not binary,
        errors="replace" if not binary else None,
        check=False,
    )
    if check and proc.returncode != 0:
        stderr = proc.stderr.decode("utf-8", errors="replace") if binary else proc.stderr
        raise RuntimeError(f"git {' '.join(args)} failed ({proc.returncode}): {stderr.strip()}")
    return proc


def _resolve_repo_root(repo: str | Path | None) -> Path:
    start = Path(repo).resolve() if repo is not None else Path.cwd().resolve()
    proc = _run_git(start, ["rev-parse", "--show-toplevel"])
    return Path(proc.stdout.strip()).resolve()


def _has_head_commit(repo_root: Path) -> bool:
    proc = _run_git(repo_root, ["rev-parse", "--verify", "HEAD"], check=False)
    return proc.returncode == 0


def _split_range(rev_range: str, repo_root: Path) -> tuple[str, str]:
    text = rev_range.strip()
    if not text:
        raise ValueError("git range must not be empty")
    if "..." in text:
        left, right = text.split("...", 1)
        left = left.strip() or "HEAD"
        right = right.strip() or "HEAD"
        mb = _run_git(repo_root, ["merge-base", left, right]).stdout.strip()
        return mb, right
    if ".." in text:
        left, right = text.split("..", 1)
        left = left.strip() or "HEAD"
        right = right.strip() or "HEAD"
        # Validate endpoints explicitly so callers get clean errors.
        _run_git(repo_root, ["rev-parse", "--verify", left])
        _run_git(repo_root, ["rev-parse", "--verify", right])
        return left, right
    # Single commit fallback: rev~1..rev (or empty tree for root commit).
    _run_git(repo_root, ["rev-parse", "--verify", text])
    parent_proc = _run_git(repo_root, ["rev-parse", "--verify", f"{text}~1"], check=False)
    base = parent_proc.stdout.strip() if parent_proc.returncode == 0 else _EMPTY_TREE_SHA
    return base, text


def _parse_name_status_z(raw: bytes) -> list[_FileChange]:
    if not raw:
        return []
    tokens = [t.decode("utf-8", errors="surrogateescape") for t in raw.split(b"\x00")]
    changes: list[_FileChange] = []
    idx = 0
    while idx < len(tokens):
        code = tokens[idx]
        if not code:
            idx += 1
            continue
        kind = code[0]
        if kind in ("R", "C"):
            if idx + 2 >= len(tokens):
                break
            old_path = tokens[idx + 1]
            new_path = tokens[idx + 2]
            changes.append(_FileChange(status=kind, path=new_path, old_path=old_path))
            idx += 3
        else:
            if idx + 1 >= len(tokens):
                break
            path = tokens[idx + 1]
            changes.append(_FileChange(status=kind, path=path, old_path=None))
            idx += 2
    return changes


def _parse_numstat_z(raw: bytes) -> tuple[int, int]:
    """Return exact (insertions, deletions) from `git diff --numstat -z`."""
    if not raw:
        return 0, 0
    tokens = [t.decode("utf-8", errors="surrogateescape") for t in raw.split(b"\x00")]
    ins_total = 0
    del_total = 0
    idx = 0
    while idx < len(tokens):
        entry = tokens[idx]
        if not entry:
            idx += 1
            continue
        parts = entry.split("\t", 2)
        if len(parts) < 3:
            idx += 1
            continue
        add_s, del_s, path_field = parts
        if add_s != "-" and add_s.isdigit():
            ins_total += int(add_s)
        if del_s != "-" and del_s.isdigit():
            del_total += int(del_s)
        # In -z format, renames leave path_field empty and place old/new in next two tokens.
        if path_field == "":
            idx += 3
        else:
            idx += 1
    return ins_total, del_total


def _read_blob_bytes(repo_root: Path, rev: str | None, rel_path: str, *, staged: bool) -> bytes | None:
    """Read file bytes from git rev, index (`staged=True`), or working tree (`rev=None`)."""
    if staged:
        proc = _run_git(repo_root, ["show", f":{rel_path}"], binary=True, check=False)
        return proc.stdout if proc.returncode == 0 else None
    if rev is None:
        fp = repo_root / rel_path
        if not fp.is_file():
            return None
        try:
            return fp.read_bytes()
        except OSError:
            return None
    if rev == _EMPTY_TREE_SHA:
        return None
    proc = _run_git(repo_root, ["show", f"{rev}:{rel_path}"], binary=True, check=False)
    return proc.stdout if proc.returncode == 0 else None


def _record_git_error(
    git_errors: list[dict[str, Any]] | None,
    args: Sequence[str],
    proc: subprocess.CompletedProcess[Any],
    *,
    binary: bool = False,
) -> None:
    if git_errors is None:
        return
    stderr_raw = proc.stderr
    if binary and isinstance(stderr_raw, (bytes, bytearray)):
        stderr_text = stderr_raw.decode("utf-8", errors="replace").strip()
    else:
        stderr_text = str(stderr_raw or "").strip()
    git_errors.append(
        {
            "code": "INCOMPLETE_GIT_ANALYSIS",
            "command": f"git {' '.join(args)}",
            "returncode": proc.returncode,
            "detail": stderr_text or f"git exited with return code {proc.returncode}",
        }
    )


def _list_freeze_specs(
    repo_root: Path,
    rev: str | None,
    *,
    staged: bool,
    git_errors: list[dict[str, Any]] | None = None,
) -> list[str]:
    """List `empirical/**/FREEZE-SPEC*.json` paths at the given snapshot."""
    if staged:
        args = ["ls-files", "-z", "--", "empirical"]
        proc = _run_git(repo_root, args, binary=True, check=False)
        if proc.returncode != 0:
            _record_git_error(git_errors, args, proc, binary=True)
            return []
        paths = [p.decode("utf-8", errors="surrogateescape") for p in proc.stdout.split(b"\x00") if p]
    elif rev is None:
        emp = repo_root / "empirical"
        if not emp.is_dir():
            return []
        paths = [
            p.relative_to(repo_root).as_posix()
            for p in emp.rglob("FREEZE-SPEC*.json")
            if p.is_file()
        ]
    else:
        if rev == _EMPTY_TREE_SHA:
            return []
        args = ["ls-tree", "-r", "--name-only", "-z", rev, "--", "empirical"]
        proc = _run_git(repo_root, args, binary=True, check=False)
        if proc.returncode != 0:
            _record_git_error(git_errors, args, proc, binary=True)
            return []
        paths = [p.decode("utf-8", errors="surrogateescape") for p in proc.stdout.split(b"\x00") if p]
    return sorted(p for p in paths if _FREEZE_SPEC_NAME_RE.match(posixpath.basename(p)))


def _extract_sha_maps_with_issues(
    spec_data: dict[str, Any],
) -> tuple[list[tuple[str, dict[str, str]]], list[dict[str, Any]]]:
    """Extract valid (map_key, {rel_or_alias: sha256_hex}) maps plus malformed entries.

    Does NOT discard an entire SHA map when a single entry is non-hex metadata.
    Supports the RRI-3 `corpus`/`corpus_name` alias convention from `empirical_status.py`.
    """
    corpus_name = spec_data.get("corpus_name")
    corpus_alias = (
        corpus_name.strip()
        if isinstance(corpus_name, str) and corpus_name.strip()
        else None
    )
    found: list[tuple[str, dict[str, str]]] = []
    malformed: list[dict[str, Any]] = []
    for key, value in sorted(spec_data.items()):
        if not isinstance(value, dict) or not value:
            continue
        is_candidate_key = (
            key in _PRIMARY_SHA_MAP_KEYS
            or key.endswith("_sha256")
            or key in ("sha256", "file_hashes")
        )
        if not is_candidate_key:
            continue
        sha_map: dict[str, str] = {}
        for rel_key, digest in value.items():
            if not isinstance(rel_key, str) or not isinstance(digest, str) or not _HEX64_RE.match(digest.strip()):
                malformed.append(
                    {
                        "map_key": key,
                        "entry_key": str(rel_key),
                        "value_type": type(digest).__name__,
                        "detail": f"Skipped non-64-hex entry {rel_key!r} in '{key}'.",
                    }
                )
                continue
            target_key = corpus_alias if (rel_key == "corpus" and corpus_alias is not None) else rel_key
            sha_map[target_key] = digest.strip().lower()
        if sha_map:
            found.append((key, sha_map))
    return found, malformed


def _extract_sha_maps(spec_data: dict[str, Any]) -> list[tuple[str, dict[str, str]]]:
    """Extract (map_key, {rel_path: sha256_hex}) entries from a FREEZE-SPEC object."""
    found, _ = _extract_sha_maps_with_issues(spec_data)
    return found


def _normalize_locked_candidates(spec_path: str, rel_key: str) -> list[str]:
    cleaned = rel_key.replace("\\", "/").strip()
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    repo_rel = posixpath.normpath(cleaned)
    spec_dir = posixpath.dirname(spec_path)
    if spec_dir:
        local_rel = posixpath.normpath(f"{spec_dir}/{cleaned}")
    else:
        local_rel = repo_rel
    out: list[str] = []
    for cand in (repo_rel, local_rel):
        if cand and cand != "." and not cand.startswith("../") and cand not in out:
            out.append(cand)
    return out


def _is_immutable_archive_path(path: str) -> bool:
    return any(path.startswith(prefix) for prefix in _IMMUTABLE_ARCHIVE_PREFIXES)


def _check_frozen_specs(
    repo_root: Path,
    changes: Sequence[_FileChange],
    base_rev: str | None,
    head_rev: str | None,
    *,
    mode: str,
    git_errors: list[dict[str, Any]] | None = None,
    malformed_entries_out: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Detect mutations to SHA-256-locked files and immutable historical archives."""
    # Map modified/deleted/typechanged/rename-source paths (NOT newly added files).
    mutated_paths: dict[str, _FileChange] = {}
    updated_spec_paths: set[str] = set()
    addenda_by_dir: dict[str, list[str]] = {}

    for ch in changes:
        if ch.status in ("A", "M", "C", "T") and _FREEZE_SPEC_NAME_RE.match(posixpath.basename(ch.path)):
            updated_spec_paths.add(ch.path)
        base_name = posixpath.basename(ch.path)
        if ch.status in ("A", "M", "R", "C") and _ADDENDUM_NAME_RE.match(base_name):
            parent = posixpath.dirname(ch.path)
            addenda_by_dir.setdefault(parent, []).append(ch.path)
        if ch.status in ("M", "D", "T"):
            mutated_paths[ch.path] = ch
        elif ch.status == "R" and ch.old_path is not None:
            mutated_paths[ch.old_path] = ch

    if not mutated_paths:
        return []

    if mode == "range":
        spec_snapshot_rev = base_rev
        spec_staged = False
        after_rev = head_rev
        after_staged = False
    elif mode == "staged":
        spec_snapshot_rev = base_rev
        spec_staged = False
        after_rev = None
        after_staged = True
    else:
        spec_snapshot_rev = base_rev
        spec_staged = False
        after_rev = None
        after_staged = False

    breaches: list[dict[str, Any]] = []
    seen_immutable: set[str] = set()

    # Hard policy: immutable historical archive paths cannot be modified/deleted/renamed away,
    # even if a FREEZE-SPEC*.json hash is updated in the same diff.
    for path, ch in sorted(mutated_paths.items()):
        if _is_immutable_archive_path(path):
            seen_immutable.add(path)
            breaches.append(
                {
                    "code": "IMMUTABLE_ARCHIVE_MUTATED",
                    "file": path,
                    "change_status": ch.status,
                    "freeze_spec": None,
                    "detail": (
                        f"Immutable archive file '{path}' ({ch.status}) cannot be modified, "
                        "deleted, or renamed away even with a FREEZE-SPEC re-hash."
                    ),
                }
            )

    spec_paths = _list_freeze_specs(
        repo_root, spec_snapshot_rev, staged=spec_staged, git_errors=git_errors
    )
    if not spec_paths:
        return sorted(breaches, key=lambda item: (item["code"], item.get("freeze_spec") or "", item["file"]))

    seen_pairs: set[tuple[str, str]] = set()

    for spec_path in spec_paths:
        raw = _read_blob_bytes(repo_root, spec_snapshot_rev, spec_path, staged=spec_staged)
        if raw is None:
            continue
        try:
            spec_data = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            continue
        if not isinstance(spec_data, dict):
            continue

        spec_is_immutable = spec_data.get("immutable_archive") is True or _is_immutable_archive_path(spec_path)
        spec_was_touched = spec_path in updated_spec_paths
        updated_spec_valid = False
        updated_maps: dict[str, dict[str, str]] = {}
        updated_by_candidate: dict[str, set[str]] = {}
        if spec_was_touched:
            updated_raw = _read_blob_bytes(repo_root, after_rev, spec_path, staged=after_staged)
            if updated_raw is not None:
                try:
                    updated_data = json.loads(updated_raw.decode("utf-8"))
                except (UnicodeDecodeError, json.JSONDecodeError):
                    updated_data = None
                if isinstance(updated_data, dict):
                    updated_spec_valid = True
                    u_extracted, _ = _extract_sha_maps_with_issues(updated_data)
                    for u_key, u_map in u_extracted:
                        updated_maps[u_key] = u_map
                        for u_rel, u_sha in u_map.items():
                            for cand in _normalize_locked_candidates(spec_path, u_rel):
                                updated_by_candidate.setdefault(cand, set()).add(u_sha)

        spec_dir = posixpath.dirname(spec_path)
        extracted_maps, malformed_entries = _extract_sha_maps_with_issues(spec_data)
        if malformed_entries_out is not None and malformed_entries:
            for item in malformed_entries:
                malformed_entries_out.append({"freeze_spec": spec_path, **item})

        for map_key, sha_map in extracted_maps:
            for rel_key, expected_sha in sha_map.items():
                candidates = _normalize_locked_candidates(spec_path, rel_key)
                matched_path: str | None = None
                for cand in candidates:
                    if cand in mutated_paths:
                        matched_path = cand
                        break
                if matched_path is None:
                    continue

                ch = mutated_paths[matched_path]
                actual_bytes = _read_blob_bytes(repo_root, after_rev, matched_path, staged=after_staged)
                actual_sha = (
                    hashlib.sha256(actual_bytes).hexdigest().lower()
                    if actual_bytes is not None
                    else None
                )

                # If bytes reverted back to exact locked SHA-256 over a multi-commit window,
                # the locked artifact is intact.
                if actual_sha == expected_sha:
                    continue

                if spec_is_immutable and matched_path not in seen_immutable:
                    seen_immutable.add(matched_path)
                    breaches.append(
                        {
                            "code": "IMMUTABLE_ARCHIVE_MUTATED",
                            "file": matched_path,
                            "change_status": ch.status,
                            "freeze_spec": spec_path,
                            "map_key": map_key,
                            "locked_key": rel_key,
                            "expected_sha256": expected_sha,
                            "actual_sha256": actual_sha,
                            "detail": (
                                f"Immutable archive file '{matched_path}' ({ch.status}) locked by "
                                f"'{spec_path}' cannot be mutated even if its hash is updated in the same diff."
                            ),
                            "context": {
                                "spec_updated": spec_was_touched,
                                "immutable_archive": True,
                            },
                        }
                    )
                    continue

                if matched_path in seen_immutable:
                    continue

                if (spec_path, matched_path) in seen_pairs:
                    continue

                if actual_bytes is None:
                    # Exempt deletion only if the updated spec explicitly removed this lock entry.
                    if (
                        spec_was_touched
                        and updated_spec_valid
                        and rel_key not in updated_maps.get(map_key, {})
                        and matched_path not in updated_by_candidate
                    ):
                        continue
                else:
                    # Exempt modification only if the updated spec records the new SHA-256.
                    if spec_was_touched and updated_spec_valid:
                        if updated_maps.get(map_key, {}).get(rel_key) == actual_sha:
                            continue
                        if actual_sha in updated_by_candidate.get(matched_path, ()):
                            continue

                seen_pairs.add((spec_path, matched_path))
                accompanying = sorted(set(addenda_by_dir.get(spec_dir, ())))
                if spec_was_touched:
                    detail = (
                        f"Locked file '{matched_path}' ({ch.status}) changed and '{spec_path}' "
                        f"was touched without updating the locked SHA-256 ({map_key})."
                    )
                else:
                    detail = (
                        f"Locked file '{matched_path}' ({ch.status}) changed without updating "
                        f"'{spec_path}' ({map_key})."
                    )
                breaches.append(
                    {
                        "code": "FROZEN_SPEC_FILE_MUTATED",
                        "file": matched_path,
                        "change_status": ch.status,
                        "freeze_spec": spec_path,
                        "map_key": map_key,
                        "locked_key": rel_key,
                        "expected_sha256": expected_sha,
                        "actual_sha256": actual_sha,
                        "detail": detail,
                        "context": {
                            "spec_updated": spec_was_touched,
                            "accompanying_errata_or_addenda": accompanying,
                        },
                    }
                )
    return sorted(breaches, key=lambda item: (item["code"], item.get("freeze_spec") or "", item["file"]))


def _is_live_code_file(path: str) -> bool:
    return path.startswith(_LIVE_ROOT_PREFIXES) and path.endswith(_LIVE_CODE_EXTS)


def _extract_added_lines_with_lineno(diff_text: str) -> list[tuple[int, str]]:
    """Parse unified diff (`-U0`) text into (new_lineno, line_content) tuples."""
    added: list[tuple[int, str]] = []
    curr_new_line = 0
    in_hunk = False
    for line in diff_text.splitlines():
        if line.startswith("diff --git "):
            in_hunk = False
            continue
        if line.startswith("@@ "):
            m = _HUNK_HEADER_RE.match(line)
            if m:
                curr_new_line = int(m.group(1))
                in_hunk = True
            continue
        if not in_hunk:
            continue
        if line.startswith("+"):
            added.append((curr_new_line, line[1:]))
            curr_new_line += 1
        elif line.startswith("-"):
            continue
        elif line.startswith(" "):
            curr_new_line += 1
    return added


_PY_SUBDIR_CONSTANTS = {
    "WEN_DIR": "wen",
    "wen_dir": "wen",
    "wenDir": "wen",
    "MIRROR_DIR": "mirror",
    "mirror_dir": "mirror",
    "FORMAL_DIR": "formal",
    "formal_dir": "formal",
}


def _normalized_path_is_root_history(raw_path: str) -> bool:
    """Return True iff `raw_path` normalizes to repo-root `history` or `history/...`."""
    cleaned = raw_path.replace("\\", "/").strip()
    if not cleaned:
        return False
    is_abs = cleaned.startswith("/")
    norm = posixpath.normpath(cleaned)
    if norm == "history" or norm.startswith("history/"):
        return True
    if is_abs:
        # For absolute paths, keep ignoring subdir-local `.../wen/history/...` etc.
        parts = [p for p in norm.split("/") if p]
        for idx, part in enumerate(parts):
            if part == "history":
                if idx > 0 and parts[idx - 1] in ("wen", "mirror", "formal"):
                    continue
                return True
        return False
    # For unknown dynamic prefix placeholders like `__dyn__/history/...` or `__dyn__/../history/...`,
    # check normalized segments while respecting explicit live subdir prefixes.
    parts = [p for p in norm.split("/") if p]
    for idx, part in enumerate(parts):
        if part == "history":
            if idx > 0 and parts[idx - 1] in ("wen", "mirror", "formal"):
                continue
            return True
    return False


def _extract_py_path_expr(node: ast.AST) -> str | None:
    """Reconstruct a normalized-friendly slash path from simple Python path expressions."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value.replace("\\", "/")
    if isinstance(node, ast.JoinedStr):
        chunks: list[str] = []
        for part in node.values:
            if isinstance(part, ast.Constant) and isinstance(part.value, str):
                chunks.append(part.value.replace("\\", "/"))
            else:
                chunks.append("__dyn__")
        return "".join(chunks)
    if isinstance(node, ast.Name):
        if node.id in _PY_SUBDIR_CONSTANTS:
            return _PY_SUBDIR_CONSTANTS[node.id]
        return "__dyn__"
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        left = _extract_py_path_expr(node.left)
        right = _extract_py_path_expr(node.right)
        if left is not None and right is not None:
            return f"{left}/{right}"
        if right is not None:
            return right
        return left
    if isinstance(node, ast.Call):
        fn = _call_target_name(node.func)
        if fn == "join" and node.args:
            parts: list[str] = []
            for arg in node.args:
                seg = _extract_py_path_expr(arg)
                if seg is None:
                    return None
                parts.append(seg)
            return "/".join(parts)
        if fn in ("str", "Path", "normpath", "abspath", "expanduser", "resolve") and node.args:
            return _extract_py_path_expr(node.args[0])
    return None


def _expr_contains_history_ref(node: ast.AST) -> bool:
    combined = _extract_py_path_expr(node)
    if combined is not None:
        return _normalized_path_is_root_history(combined)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        return _expr_contains_history_ref(node.left) or _expr_contains_history_ref(node.right)
    if isinstance(node, ast.Call):
        fn = _call_target_name(node.func)
        if fn in ("str", "join", "Path", "normpath", "abspath", "expanduser", "resolve"):
            return any(_expr_contains_history_ref(arg) for arg in node.args)
    return False


def _call_target_name(func: ast.expr) -> str:
    if isinstance(func, ast.Name):
        return func.id
    if isinstance(func, ast.Attribute):
        return func.attr
    return ""


def _node_touches_added_line(node: ast.AST, added_linenos: set[int]) -> bool:
    start = getattr(node, "lineno", 0)
    end = getattr(node, "end_lineno", start) or start
    return any(ln in added_linenos for ln in range(start, end + 1))


def _find_python_history_deps(
    source_text: str,
    added_linenos: set[int],
) -> list[tuple[int, str]]:
    """AST-accurate detection of live Python dependencies on `history/`."""
    try:
        tree = ast.parse(source_text)
    except SyntaxError:
        hits: list[tuple[int, str]] = []
        lines = source_text.splitlines()
        for lineno in sorted(added_linenos):
            if 1 <= lineno <= len(lines):
                raw = lines[lineno - 1]
                stripped = raw.strip()
                if stripped.startswith("#"):
                    continue
                if any(pat.search(raw) for pat in _PY_FALLBACK_HISTORY_PATTERNS):
                    hits.append((lineno, stripped[:160]))
        return hits

    hits: list[tuple[int, str]] = []
    seen_lines: set[int] = set()
    source_lines = source_text.splitlines()

    def _record(lineno: int) -> None:
        if lineno not in seen_lines:
            seen_lines.add(lineno)
            snippet = source_lines[lineno - 1].strip()[:160] if 1 <= lineno <= len(source_lines) else ""
            hits.append((lineno, snippet))

    for node in ast.walk(tree):
        if not _node_touches_added_line(node, added_linenos):
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "history" or alias.name.startswith("history."):
                    _record(node.lineno)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == "history" or mod.startswith("history."):
                _record(node.lineno)
        elif isinstance(node, ast.Call):
            target = _call_target_name(node.func)
            if target in ("open", "Path", "read_text", "read_bytes"):
                if any(_expr_contains_history_ref(arg) for arg in node.args):
                    _record(node.lineno)
                elif (
                    target in ("open", "read_text", "read_bytes")
                    and isinstance(node.func, ast.Attribute)
                    and _expr_contains_history_ref(node.func.value)
                ):
                    _record(node.lineno)
            elif target == "import_module" and node.args:
                first = node.args[0]
                if isinstance(first, ast.Constant) and isinstance(first.value, str):
                    if first.value == "history" or first.value.startswith("history.") or _HISTORY_PATH_RE.search(first.value):
                        _record(node.lineno)
    return sorted(hits, key=lambda item: item[0])


def _is_single_line_comment(path: str, stripped: str) -> bool:
    if path.endswith(".lean"):
        return stripped.startswith("--") or stripped.startswith("/-")
    if path.endswith((".rs", ".js", ".mjs", ".ts")):
        return stripped.startswith("//") or stripped.startswith("/*") or stripped.startswith("*")
    if path.endswith(".py"):
        return stripped.startswith("#")
    return False


_HISTORY_LITERAL_RE = re.compile(r"""['"]([^'"]*history(?:/[^'"]*)?)['"]""")
_SUBDIR_BASE_HINT_RE = re.compile(
    r"""(?:path\.join\s*\(|Path\s*\(|join\s*\()\s*(WEN_DIR|wen_dir|wenDir|MIRROR_DIR|mirror_dir|FORMAL_DIR|formal_dir|__dirname|HERE|SCRIPT_DIR|TEST_DIR)\b"""
)


def _resolves_to_root_history(source_path: str, line: str, *, is_file_relative: bool) -> bool:
    """Return True iff a `history/...` string reference on `line` resolves to repo-root `history/`.

    Distinguishes genuine repo-root `history/` dependencies from live subdir-local
    fixtures such as `wen/history/wen4-archive/...` referenced via
    `include_str!("../../../history/...")` or `path.join(WEN_DIR, 'history/...')`.
    """
    matches = _HISTORY_LITERAL_RE.findall(line)
    if not matches:
        return True

    source_dir = posixpath.dirname(source_path)
    base_hint = _SUBDIR_BASE_HINT_RE.search(line)
    hint_dir: str | None = None
    if base_hint:
        tok = base_hint.group(1)
        if tok in ("WEN_DIR", "wen_dir", "wenDir"):
            hint_dir = "wen"
        elif tok in ("MIRROR_DIR", "mirror_dir"):
            hint_dir = "mirror"
        elif tok in ("FORMAL_DIR", "formal_dir"):
            hint_dir = "formal"
        else:
            hint_dir = source_dir

    for raw in matches:
        cleaned = raw.replace("\\", "/").strip()
        while cleaned.startswith("./"):
            cleaned = cleaned[2:]
        if cleaned.startswith("../"):
            resolved = posixpath.normpath(f"{source_dir}/{cleaned}") if source_dir else posixpath.normpath(cleaned)
            if resolved == "history" or resolved.startswith("history/"):
                return True
            continue
        if cleaned.startswith("history/") or cleaned == "history":
            if hint_dir is not None:
                resolved = posixpath.normpath(f"{hint_dir}/{cleaned}") if hint_dir else cleaned
                if resolved == "history" or resolved.startswith("history/"):
                    return True
                continue
            if is_file_relative and source_dir:
                resolved = posixpath.normpath(f"{source_dir}/{cleaned}")
                if resolved == "history" or resolved.startswith("history/"):
                    return True
                continue
            return True
        # Non-relative absolute or prefixed path containing `/history/`
        if cleaned.startswith("/"):
            if "/history/" in cleaned or cleaned.endswith("/history"):
                return True
            continue
        # Subdir-prefixed relative path like `wen/history/...` vs `foo/../history/...`
        resolved = posixpath.normpath(cleaned)
        if resolved == "history" or resolved.startswith("history/"):
            return True
    return False


def _line_matches_history_dep(path: str, line: str) -> bool:
    stripped = line.strip()
    if not stripped or _is_single_line_comment(path, stripped):
        return False
    if path.endswith(".lean"):
        if not any(pat.search(line) for pat in _LEAN_HISTORY_PATTERNS):
            return False
        if "history/" in line and not _resolves_to_root_history(path, line, is_file_relative=False):
            return False
        return True
    if path.endswith(".rs"):
        if not any(pat.search(line) for pat in _RUST_HISTORY_PATTERNS):
            return False
        if "history/" in line:
            is_file_rel = "include_str!" in line or "include_bytes!" in line
            return _resolves_to_root_history(path, line, is_file_relative=is_file_rel)
        return True
    if path.endswith((".js", ".mjs", ".ts")):
        if not any(pat.search(line) for pat in _JS_HISTORY_PATTERNS):
            return False
        if "history/" in line:
            is_file_rel = bool(re.search(r"^\s*import\b|\brequire\s*\(", line))
            return _resolves_to_root_history(path, line, is_file_relative=is_file_rel)
        return True
    return False


def _get_file_diff(
    repo_root: Path,
    rel_path: str,
    base_rev: str | None,
    head_rev: str | None,
    *,
    mode: str,
    is_untracked: bool = False,
) -> str:
    if is_untracked:
        data = _read_blob_bytes(repo_root, None, rel_path, staged=False)
        if data is None:
            return ""
        text = data.decode("utf-8", errors="replace")
        lines = text.splitlines()
        out = [f"@@ -0,0 +1,{len(lines)} @@"]
        out.extend(f"+{ln}" for ln in lines)
        return "\n".join(out)
    if mode == "range" and base_rev is not None and head_rev is not None:
        return _run_git(repo_root, ["diff", "-U0", base_rev, head_rev, "--", rel_path]).stdout
    if mode == "staged":
        if base_rev is not None:
            return _run_git(repo_root, ["diff", "--cached", "-U0", base_rev, "--", rel_path]).stdout
        return _run_git(repo_root, ["diff", "--cached", "-U0", "--", rel_path]).stdout
    if base_rev is not None:
        return _run_git(repo_root, ["diff", "-U0", base_rev, "--", rel_path]).stdout
    return _run_git(repo_root, ["diff", "-U0", "--", rel_path]).stdout


def _parse_multi_file_added_lines(diff_text: str) -> dict[str, list[tuple[int, str]]]:
    """Parse a multi-file `git diff -U0` stream into `{path: [(new_lineno, text), ...]}`."""
    result: dict[str, list[tuple[int, str]]] = {}
    curr_file: str | None = None
    curr_new_line = 0
    in_hunk = False
    for line in diff_text.splitlines():
        if line.startswith("diff --git "):
            curr_file = None
            in_hunk = False
            continue
        if not in_hunk:
            if line.startswith("+++ b/"):
                curr_file = line[6:]
                result.setdefault(curr_file, [])
                continue
            if line.startswith("+++ /dev/null"):
                curr_file = None
                continue
        if line.startswith("@@ "):
            m = _HUNK_HEADER_RE.match(line)
            if m:
                curr_new_line = int(m.group(1))
                in_hunk = True
            continue
        if not in_hunk or curr_file is None:
            continue
        if line.startswith("+"):
            result[curr_file].append((curr_new_line, line[1:]))
            curr_new_line += 1
        elif line.startswith("-"):
            continue
        elif line.startswith(" "):
            curr_new_line += 1
    return result


def _check_live_depends_on_history(
    repo_root: Path,
    changes: Sequence[_FileChange],
    untracked_set: set[str],
    base_rev: str | None,
    head_rev: str | None,
    *,
    mode: str,
    git_errors: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    breaches: list[dict[str, Any]] = []
    after_rev = head_rev if mode == "range" else None
    after_staged = mode == "staged"

    live_paths = [ch.path for ch in changes if ch.status != "D" and _is_live_code_file(ch.path)]
    if not live_paths:
        return []

    added_by_file: dict[str, list[tuple[int, str]]] = {}

    # 1. Batched git diff restricted to files with lines matching `history` (case-insensitive).
    diff_roots = [r.rstrip("/") for r in _LIVE_ROOT_PREFIXES]
    diff_args: list[str]
    if mode == "range" and base_rev is not None and head_rev is not None:
        diff_args = ["diff", "-U0", "-i", "-G", "history", base_rev, head_rev, "--", *diff_roots]
    elif mode == "staged":
        if base_rev is not None:
            diff_args = ["diff", "--cached", "-U0", "-i", "-G", "history", base_rev, "--", *diff_roots]
        else:
            diff_args = ["diff", "--cached", "-U0", "-i", "-G", "history", "--", *diff_roots]
    else:
        if base_rev is not None:
            diff_args = ["diff", "-U0", "-i", "-G", "history", base_rev, "--", *diff_roots]
        else:
            diff_args = ["diff", "-U0", "-i", "-G", "history", "--", *diff_roots]

    live_path_set = set(live_paths)
    batched_proc = _run_git(repo_root, diff_args, check=False)
    if batched_proc.returncode != 0:
        _record_git_error(git_errors, diff_args, batched_proc)
    batched_diff = batched_proc.stdout if batched_proc.returncode == 0 else ""
    if batched_diff:
        for rel_path, lines in _parse_multi_file_added_lines(batched_diff).items():
            if rel_path in live_path_set and lines:
                added_by_file[rel_path] = lines

    # 2. Untracked live code files (working-tree mode only).
    for rel_path in sorted(untracked_set):
        if not _is_live_code_file(rel_path):
            continue
        diff_text = _get_file_diff(
            repo_root, rel_path, base_rev, head_rev, mode=mode, is_untracked=True
        )
        added = _extract_added_lines_with_lineno(diff_text)
        if added:
            added_by_file[rel_path] = added

    for rel_path in sorted(added_by_file):
        added = added_by_file[rel_path]
        if not any("history" in txt.lower() for _, txt in added):
            continue
        if rel_path.endswith(".py"):
            raw = _read_blob_bytes(repo_root, after_rev, rel_path, staged=after_staged)
            if raw is None:
                continue
            source_text = raw.decode("utf-8", errors="replace")
            added_linenos = {ln for ln, _ in added}
            py_hits = _find_python_history_deps(source_text, added_linenos)
            for lineno, snippet in py_hits:
                breaches.append(
                    {
                        "code": "LIVE_DEPENDS_ON_HISTORY",
                        "file": rel_path,
                        "line": lineno,
                        "snippet": snippet,
                        "detail": (
                            f"Live Python code '{rel_path}:{lineno}' introduces a dependency "
                            f"on history/."
                        ),
                    }
                )
        else:
            for lineno, line_text in added:
                if _line_matches_history_dep(rel_path, line_text):
                    breaches.append(
                        {
                            "code": "LIVE_DEPENDS_ON_HISTORY",
                            "file": rel_path,
                            "line": lineno,
                            "snippet": line_text.strip()[:160],
                            "detail": (
                                f"Live code '{rel_path}:{lineno}' introduces a dependency "
                                f"on history/."
                            ),
                        }
                    )
    return sorted(breaches, key=lambda item: (item["file"], item["line"]))


def _extract_de_ids_from_json(raw: bytes | None) -> set[str]:
    if raw is None:
        return set()
    text = raw.decode("utf-8", errors="replace")
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        return set(_DE_ID_RE.findall(text))
    ids: set[str] = set()
    if isinstance(data, dict) and isinstance(data.get("items"), list):
        for item in data["items"]:
            if isinstance(item, dict) and isinstance(item.get("id"), str):
                item_id = item["id"].strip()
                if _DE_ID_RE.fullmatch(item_id):
                    ids.add(item_id)
    elif isinstance(data, list):
        for item in data:
            if isinstance(item, dict) and isinstance(item.get("id"), str):
                item_id = item["id"].strip()
                if _DE_ID_RE.fullmatch(item_id):
                    ids.add(item_id)
    if not ids:
        ids = set(_DE_ID_RE.findall(text))
    return ids


def _check_retractions_and_red_cards(
    repo_root: Path,
    changes: Sequence[_FileChange],
    base_rev: str | None,
    head_rev: str | None,
    *,
    mode: str,
    git_errors: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    breaches: list[dict[str, Any]] = []
    after_rev = head_rev if mode == "range" else None
    after_staged = mode == "staged"

    # 1. Deleted (or renamed away to non-erratum name) ERRATUM*.md files.
    for ch in changes:
        if ch.status == "D" and _ERRATUM_NAME_RE.match(posixpath.basename(ch.path)):
            breaches.append(
                {
                    "code": "RETRACTION_OR_RED_CARD_ERASED",
                    "kind": "ERRATUM_DELETED",
                    "file": ch.path,
                    "detail": f"Erratum file '{ch.path}' was deleted.",
                }
            )
        elif (
            ch.status == "R"
            and ch.old_path is not None
            and _ERRATUM_NAME_RE.match(posixpath.basename(ch.old_path))
            and not _ERRATUM_NAME_RE.match(posixpath.basename(ch.path))
        ):
            breaches.append(
                {
                    "code": "RETRACTION_OR_RED_CARD_ERASED",
                    "kind": "ERRATUM_RENAMED_AWAY",
                    "file": ch.old_path,
                    "new_file": ch.path,
                    "detail": (
                        f"Erratum file '{ch.old_path}' was renamed away to non-erratum "
                        f"path '{ch.path}'."
                    ),
                }
            )

    # 2. Net-removed `STATUS YYYY-MM-DD: RETRACTED` headers in `.lean` / `.md` files.
    retracted_diff_args: list[str]
    if mode == "range" and base_rev is not None and head_rev is not None:
        retracted_diff_args = ["diff", "-U0", "-i", "-G", "RETRACTED", base_rev, head_rev, "--", "*.lean", "*.md"]
    elif mode == "staged":
        if base_rev is not None:
            retracted_diff_args = ["diff", "--cached", "-U0", "-i", "-G", "RETRACTED", base_rev, "--", "*.lean", "*.md"]
        else:
            retracted_diff_args = ["diff", "--cached", "-U0", "-i", "-G", "RETRACTED", "--", "*.lean", "*.md"]
    else:
        if base_rev is not None:
            retracted_diff_args = ["diff", "-U0", "-i", "-G", "RETRACTED", base_rev, "--", "*.lean", "*.md"]
        else:
            retracted_diff_args = ["diff", "-U0", "-i", "-G", "RETRACTED", "--", "*.lean", "*.md"]

    retracted_proc = _run_git(repo_root, retracted_diff_args, check=False)
    if retracted_proc.returncode != 0:
        _record_git_error(git_errors, retracted_diff_args, retracted_proc)
    retracted_diff = retracted_proc.stdout if retracted_proc.returncode == 0 else ""
    if retracted_diff:
        curr_file: str | None = None
        in_hunk = False
        removed_counts: dict[str, int] = {}
        added_counts: dict[str, int] = {}
        for line in retracted_diff.splitlines():
            if line.startswith("diff --git "):
                curr_file = None
                in_hunk = False
            elif not in_hunk and line.startswith("--- a/"):
                curr_file = line[6:]
            elif not in_hunk and line.startswith("+++ b/"):
                curr_file = line[6:]
            elif line.startswith("@@ "):
                in_hunk = True
            elif in_hunk and line.startswith("-"):
                if curr_file and _RETRACTED_HEADER_RE.search(line[1:]):
                    removed_counts[curr_file] = removed_counts.get(curr_file, 0) + 1
            elif in_hunk and line.startswith("+"):
                if curr_file and _RETRACTED_HEADER_RE.search(line[1:]):
                    added_counts[curr_file] = added_counts.get(curr_file, 0) + 1

        for path in sorted(removed_counts):
            rem = removed_counts[path]
            add = added_counts.get(path, 0)
            if rem > add:
                breaches.append(
                    {
                        "code": "RETRACTION_OR_RED_CARD_ERASED",
                        "kind": "RETRACTED_HEADER_REMOVED",
                        "file": path,
                        "removed_count": rem,
                        "added_count": add,
                        "detail": (
                            f"File '{path}' net-removed {rem - add} 'STATUS YYYY-MM-DD: RETRACTED' "
                            f"header line(s) without replacement."
                        ),
                    }
                )

    # 3. Removed DE-NN entry IDs from history/archaeology/data/dead_ends.json.
    de_touched = any(
        ch.path == _DEAD_ENDS_JSON_PATH or ch.old_path == _DEAD_ENDS_JSON_PATH
        for ch in changes
    )
    if de_touched and base_rev is not None:
        base_raw = _read_blob_bytes(repo_root, base_rev, _DEAD_ENDS_JSON_PATH, staged=False)
        head_raw = _read_blob_bytes(repo_root, after_rev, _DEAD_ENDS_JSON_PATH, staged=after_staged)
        base_ids = _extract_de_ids_from_json(base_raw)
        head_ids = _extract_de_ids_from_json(head_raw)
        erased_ids = sorted(base_ids - head_ids)
        if erased_ids:
            breaches.append(
                {
                    "code": "RETRACTION_OR_RED_CARD_ERASED",
                    "kind": "DEAD_END_IDS_REMOVED",
                    "file": _DEAD_ENDS_JSON_PATH,
                    "erased_ids": erased_ids,
                    "detail": (
                        f"'{_DEAD_ENDS_JSON_PATH}' removed existing red-card ID(s): "
                        f"{', '.join(erased_ids)}."
                    ),
                }
            )

    return sorted(breaches, key=lambda item: (item["kind"], item["file"]))


def _parse_retained_modules_toml(
    raw: bytes,
) -> tuple[bool, list[str] | None, str | None]:
    """Parse `formal/layers.toml` for `[policy].retained_audited_modules`.

    Returns `(has_key, modules, error_detail)`:
    - `(False, None, None)` when `[policy]` or `retained_audited_modules` is absent.
    - `(True, sorted_unique_list, None)` when valid.
    - `(True, None, reason)` when TOML or the list schema is invalid.
    """
    try:
        data = tomllib.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        return True, None, f"failed to parse '{_LAYERS_TOML_PATH}': {exc}"
    policy = data.get("policy")
    if not isinstance(policy, dict) or "retained_audited_modules" not in policy:
        return False, None, None
    raw_list = policy["retained_audited_modules"]
    if not isinstance(raw_list, list):
        return True, None, "policy.retained_audited_modules must be a list of dotted 'Dao.*' strings"
    seen: set[str] = set()
    cleaned: list[str] = []
    for item in raw_list:
        if not isinstance(item, str) or not _RETAINED_MODULE_NAME_RE.fullmatch(item):
            return (
                True,
                None,
                f"invalid policy.retained_audited_modules entry {item!r} "
                "(must be a dotted 'Dao.*' module name)",
            )
        if item in seen:
            return (
                True,
                None,
                f"duplicate policy.retained_audited_modules entry '{item}'",
            )
        seen.add(item)
        cleaned.append(item)
    return True, sorted(cleaned), None


def _check_retained_formal_modules_erased(
    repo_root: Path,
    changes: Sequence[_FileChange],
    base_rev: str | None,
    head_rev: str | None,
    *,
    mode: str,
    git_errors: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    del git_errors  # blob reads go through _read_blob_bytes; malformed TOML fails closed below.
    if base_rev is None or base_rev == _EMPTY_TREE_SHA:
        return []
    base_raw = _read_blob_bytes(repo_root, base_rev, _LAYERS_TOML_PATH, staged=False)
    if base_raw is None:
        return []
    has_key, base_retained, base_err = _parse_retained_modules_toml(base_raw)
    if not has_key:
        return []
    if base_err is not None or base_retained is None:
        return [
            {
                "code": "RETAINED_FORMAL_MODULE_ERASED",
                "kind": "RETAINED_LIST_BROKEN",
                "file": _LAYERS_TOML_PATH,
                "detail": f"Base '{_LAYERS_TOML_PATH}' is malformed: {base_err}",
            }
        ]
    if not base_retained:
        return []

    breaches: list[dict[str, Any]] = []
    path_to_mod = {
        f"formal/{mod.replace('.', '/')}.lean": mod
        for mod in base_retained
    }
    for ch in changes:
        if ch.status in ("D", "T") and ch.path in path_to_mod:
            mod = path_to_mod[ch.path]
            breaches.append(
                {
                    "code": "RETAINED_FORMAL_MODULE_ERASED",
                    "kind": "RETAINED_MODULE_DELETED",
                    "file": ch.path,
                    "module": mod,
                    "detail": (
                        f"Retained audited module '{mod}' ('{ch.path}') was "
                        + ("deleted." if ch.status == "D" else "replaced with a non-file.")
                    ),
                }
            )
        elif (
            ch.status == "R"
            and ch.old_path is not None
            and ch.old_path in path_to_mod
            and ch.path != ch.old_path
        ):
            mod = path_to_mod[ch.old_path]
            breaches.append(
                {
                    "code": "RETAINED_FORMAL_MODULE_ERASED",
                    "kind": "RETAINED_MODULE_RENAMED_AWAY",
                    "file": ch.old_path,
                    "new_file": ch.path,
                    "module": mod,
                    "detail": (
                        f"Retained audited module '{mod}' ('{ch.old_path}') was "
                        f"renamed away to '{ch.path}'."
                    ),
                }
            )

    layers_touched = any(
        ch.path == _LAYERS_TOML_PATH or ch.old_path == _LAYERS_TOML_PATH
        for ch in changes
    )
    if layers_touched:
        layers_typechanged = any(
            ch.path == _LAYERS_TOML_PATH and ch.status == "T"
            for ch in changes
        )
        if layers_typechanged:
            breaches.append(
                {
                    "code": "RETAINED_FORMAL_MODULE_ERASED",
                    "kind": "RETAINED_LIST_BROKEN",
                    "file": _LAYERS_TOML_PATH,
                    "detail": f"'{_LAYERS_TOML_PATH}' was replaced with a non-regular file.",
                }
            )
        else:
            after_rev = head_rev if mode == "range" else None
            after_staged = mode == "staged"
            after_raw = _read_blob_bytes(
                repo_root, after_rev, _LAYERS_TOML_PATH, staged=after_staged
            )
            if after_raw is None:
                breaches.append(
                    {
                        "code": "RETAINED_FORMAL_MODULE_ERASED",
                        "kind": "RETAINED_LIST_BROKEN",
                        "file": _LAYERS_TOML_PATH,
                        "detail": f"'{_LAYERS_TOML_PATH}' was deleted or moved away.",
                    }
                )
            else:
                after_has_key, after_retained, after_err = _parse_retained_modules_toml(after_raw)
                if not after_has_key:
                    breaches.append(
                        {
                            "code": "RETAINED_FORMAL_MODULE_ERASED",
                            "kind": "RETAINED_LIST_BROKEN",
                            "file": _LAYERS_TOML_PATH,
                            "detail": (
                                f"'{_LAYERS_TOML_PATH}' removed [policy].retained_audited_modules."
                            ),
                        }
                    )
                elif after_err is not None or after_retained is None:
                    breaches.append(
                        {
                            "code": "RETAINED_FORMAL_MODULE_ERASED",
                            "kind": "RETAINED_LIST_BROKEN",
                            "file": _LAYERS_TOML_PATH,
                            "detail": f"Updated '{_LAYERS_TOML_PATH}' is malformed: {after_err}",
                        }
                    )
                else:
                    for mod in sorted(set(base_retained) - set(after_retained)):
                        breaches.append(
                            {
                                "code": "RETAINED_FORMAL_MODULE_ERASED",
                                "kind": "RETAINED_ENTRY_REMOVED",
                                "file": _LAYERS_TOML_PATH,
                                "module": mod,
                                "detail": (
                                    f"Retained audited module '{mod}' was removed from "
                                    f"[policy].retained_audited_modules in '{_LAYERS_TOML_PATH}'."
                                ),
                            }
                        )

    return sorted(breaches, key=lambda item: (item["kind"], item["file"], item.get("module", "")))


def _is_core_ledger_or_debt_file(path: str) -> bool:
    if path in _CORE_LEDGER_EXACT_PATHS:
        return True
    if path.startswith("history/archaeology/ledgers/"):
        return True
    if _ADDENDUM_NAME_RE.match(posixpath.basename(path)):
        return True
    return False


def _is_test_path(path: str) -> bool:
    base = posixpath.basename(path)
    if "/tests/" in path or path.startswith("tests/"):
        return True
    if base.startswith("test_") or base.endswith(("_test.py", ".test.mjs", ".test.js", ".test.ts")):
        return True
    return False


def _compute_metrics(
    repo_root: Path,
    changes: Sequence[_FileChange],
    untracked_set: set[str],
    insertions: int,
    deletions: int,
    commit_count: int,
    thresholds: CollabThresholds,
) -> dict[str, Any]:
    files_added = 0
    files_modified = 0
    files_deleted = 0
    files_renamed = 0

    net_new_lean = 0
    net_new_py = 0
    net_new_md = 0
    shadow_lean_files = 0
    core_debt_ledger_touches = 0
    raw_new_non_test_files = 0

    for ch in changes:
        if ch.status == "A":
            files_added += 1
            if ch.path.endswith(".lean"):
                net_new_lean += 1
                if ch.path.startswith(_SHADOW_LEAN_PREFIXES):
                    shadow_lean_files += 1
            elif ch.path.endswith(".py"):
                net_new_py += 1
            elif ch.path.endswith(".md"):
                net_new_md += 1
            if not _is_test_path(ch.path) and not _is_core_ledger_or_debt_file(ch.path):
                raw_new_non_test_files += 1
        elif ch.status == "D":
            files_deleted += 1
            if ch.path.endswith(".lean"):
                net_new_lean -= 1
            elif ch.path.endswith(".py"):
                net_new_py -= 1
            elif ch.path.endswith(".md"):
                net_new_md -= 1
        elif ch.status == "R":
            files_renamed += 1
        else:
            files_modified += 1

        if _is_core_ledger_or_debt_file(ch.path) or (
            ch.old_path is not None and _is_core_ledger_or_debt_file(ch.old_path)
        ):
            core_debt_ledger_touches += 1

    # Add line counts for untracked files in working-tree mode.
    for rel_path in sorted(untracked_set):
        raw = _read_blob_bytes(repo_root, None, rel_path, staged=False)
        if raw is not None and b"\x00" not in raw:
            insertions += len(raw.decode("utf-8", errors="replace").splitlines())

    net_insertions = insertions - deletions
    net_new_files = files_added - files_deleted
    unintegrated_sprawl_files = raw_new_non_test_files
    review_load_ratio = Fraction(insertions, thresholds.max_net_insertions)
    sprawl_flag = (
        unintegrated_sprawl_files > thresholds.max_unintegrated_sprawl_files
        or shadow_lean_files > thresholds.max_shadow_lean_files
    )

    return {
        "commit_count": commit_count,
        "files_added": files_added,
        "files_modified": files_modified,
        "files_deleted": files_deleted,
        "files_renamed": files_renamed,
        "insertions": insertions,
        "deletions": deletions,
        "net_insertions": net_insertions,
        "net_new_files": net_new_files,
        "net_new_lean_files": net_new_lean,
        "net_new_py_files": net_new_py,
        "net_new_md_files": net_new_md,
        "shadow_lean_files": shadow_lean_files,
        "core_debt_ledger_touches": core_debt_ledger_touches,
        "raw_new_non_test_files": raw_new_non_test_files,
        "unintegrated_sprawl_files": unintegrated_sprawl_files,
        "review_load_ratio": f"{review_load_ratio.numerator}/{review_load_ratio.denominator}",
        "review_load_ratio_num": review_load_ratio.numerator,
        "review_load_ratio_den": review_load_ratio.denominator,
        "sprawl_flag": sprawl_flag,
    }


def _evaluate_drift(
    metrics: dict[str, Any],
    thresholds: CollabThresholds,
) -> tuple[list[dict[str, Any]], list[str]]:
    signals: list[dict[str, Any]] = []
    probes: list[str] = []

    if metrics["net_new_files"] > thresholds.max_net_new_files:
        signals.append(
            {
                "code": "NET_NEW_FILES_EXCEEDED",
                "metric": "net_new_files",
                "value": metrics["net_new_files"],
                "threshold": thresholds.max_net_new_files,
                "normative_boundary": thresholds.normative_boundary,
                "detail": (
                    f"net_new_files={metrics['net_new_files']} exceeds normative threshold "
                    f"{thresholds.max_net_new_files}."
                ),
            }
        )
        probes.append(
            "Split the window into smaller reviewable commits or confirm whether new files "
            "can reuse an existing module instead of proliferating parallel files."
        )

    if metrics["net_insertions"] > thresholds.max_net_insertions:
        signals.append(
            {
                "code": "NET_INSERTIONS_EXCEEDED",
                "metric": "net_insertions",
                "value": metrics["net_insertions"],
                "threshold": thresholds.max_net_insertions,
                "review_load_ratio": metrics["review_load_ratio"],
                "normative_boundary": thresholds.normative_boundary,
                "detail": (
                    f"net_insertions={metrics['net_insertions']} exceeds normative review-bandwidth "
                    f"threshold {thresholds.max_net_insertions} (review_load_ratio="
                    f"{metrics['review_load_ratio']})."
                ),
            }
        )
        probes.append(
            "Pause for a human review-bandwidth check: does an independent reader still have "
            "capacity to verify the core claims in this diff?"
        )

    if metrics["unintegrated_sprawl_files"] > thresholds.max_unintegrated_sprawl_files:
        signals.append(
            {
                "code": "UNINTEGRATED_SPRAWL_EXCEEDED",
                "metric": "unintegrated_sprawl_files",
                "value": metrics["unintegrated_sprawl_files"],
                "threshold": thresholds.max_unintegrated_sprawl_files,
                "normative_boundary": thresholds.normative_boundary,
                "detail": (
                    f"unintegrated_sprawl_files={metrics['unintegrated_sprawl_files']} "
                    f"(core_debt_ledger_touches={metrics['core_debt_ledger_touches']}) exceeds threshold "
                    f"{thresholds.max_unintegrated_sprawl_files}."
                ),
            }
        )
        probes.append(
            "Check docs/LOOP.md and the original question: record a clear verdict on main "
            "or connect these new files back to an existing test/ledger anchor."
        )

    if metrics["shadow_lean_files"] > thresholds.max_shadow_lean_files:
        signals.append(
            {
                "code": "SHADOW_LEAN_SPRAWL_EXCEEDED",
                "metric": "shadow_lean_files",
                "value": metrics["shadow_lean_files"],
                "threshold": thresholds.max_shadow_lean_files,
                "normative_boundary": thresholds.normative_boundary,
                "detail": (
                    f"shadow_lean_files={metrics['shadow_lean_files']} new .lean files under "
                    f"docs/ or empirical/synthetic/ exceeds threshold "
                    f"{thresholds.max_shadow_lean_files}."
                ),
            }
        )
        probes.append(
            "Keep exploratory Lean proofs on a bounded probe branch and promote only the "
            "distilled verdict or counterexample anchor into main / formal/Dao/."
        )

    return signals, probes


def evaluate_git_history(
    *,
    repo: str | Path | None = None,
    rev_range: str | None = None,
    staged: bool = False,
    working_tree: bool = False,
    thresholds: CollabThresholds | None = None,
) -> dict[str, Any]:
    """Evaluate a Git commit range, staged diff, or working tree against Shengsheng norms."""
    modes_selected = int(rev_range is not None) + int(staged) + int(working_tree)
    if modes_selected != 1:
        raise ValueError("Specify exactly one of: rev_range, staged=True, or working_tree=True")

    cfg = thresholds if thresholds is not None else CollabThresholds()
    repo_root = _resolve_repo_root(repo)

    untracked_set: set[str] = set()
    base_rev: str | None
    head_rev: str | None
    commit_count: int
    mode: str
    target_label: str

    if rev_range is not None:
        mode = "range"
        base_rev, head_rev = _split_range(rev_range, repo_root)
        target_label = rev_range.strip()
        ns_raw = _run_git(
            repo_root, ["diff", "--name-status", "-M", "-z", base_rev, head_rev], binary=True
        ).stdout
        num_raw = _run_git(
            repo_root, ["diff", "--numstat", "-M", "-z", base_rev, head_rev], binary=True
        ).stdout
        changes = _parse_name_status_z(ns_raw)
        insertions, deletions = _parse_numstat_z(num_raw)
        if base_rev == _EMPTY_TREE_SHA:
            count_out = _run_git(repo_root, ["rev-list", "--count", head_rev]).stdout.strip()
        else:
            count_out = _run_git(
                repo_root, ["rev-list", "--count", f"{base_rev}..{head_rev}"]
            ).stdout.strip()
        commit_count = int(count_out) if count_out.isdigit() else 0
    elif staged:
        mode = "staged"
        base_rev = "HEAD" if _has_head_commit(repo_root) else _EMPTY_TREE_SHA
        head_rev = None
        target_label = "--staged"
        ns_raw = _run_git(
            repo_root, ["diff", "--cached", "--name-status", "-M", "-z", base_rev], binary=True
        ).stdout
        num_raw = _run_git(
            repo_root, ["diff", "--cached", "--numstat", "-M", "-z", base_rev], binary=True
        ).stdout
        changes = _parse_name_status_z(ns_raw)
        insertions, deletions = _parse_numstat_z(num_raw)
        commit_count = 0
    else:
        mode = "working-tree"
        base_rev = "HEAD" if _has_head_commit(repo_root) else _EMPTY_TREE_SHA
        head_rev = None
        target_label = "--working-tree"
        ns_raw = _run_git(
            repo_root, ["diff", "--name-status", "-M", "-z", base_rev], binary=True
        ).stdout
        num_raw = _run_git(
            repo_root, ["diff", "--numstat", "-M", "-z", base_rev], binary=True
        ).stdout
        changes = _parse_name_status_z(ns_raw)
        insertions, deletions = _parse_numstat_z(num_raw)
        ut_raw = _run_git(
            repo_root, ["ls-files", "--others", "--exclude-standard", "-z"], binary=True
        ).stdout
        tracked_paths = {ch.path for ch in changes}
        for token in ut_raw.split(b"\x00"):
            if not token:
                continue
            rel = token.decode("utf-8", errors="surrogateescape")
            if rel not in tracked_paths:
                untracked_set.add(rel)
                changes.append(_FileChange(status="A", path=rel, old_path=None))
        commit_count = 0

    hard_breaches: list[dict[str, Any]] = []
    git_errors: list[dict[str, Any]] = []
    malformed_freeze_entries: list[dict[str, Any]] = []
    hard_breaches.extend(
        _check_frozen_specs(
            repo_root,
            changes,
            base_rev,
            head_rev,
            mode=mode,
            git_errors=git_errors,
            malformed_entries_out=malformed_freeze_entries,
        )
    )
    hard_breaches.extend(
        _check_live_depends_on_history(
            repo_root,
            changes,
            untracked_set,
            base_rev,
            head_rev,
            mode=mode,
            git_errors=git_errors,
        )
    )
    hard_breaches.extend(
        _check_retractions_and_red_cards(
            repo_root,
            changes,
            base_rev,
            head_rev,
            mode=mode,
            git_errors=git_errors,
        )
    )
    hard_breaches.extend(
        _check_retained_formal_modules_erased(
            repo_root,
            changes,
            base_rev,
            head_rev,
            mode=mode,
            git_errors=git_errors,
        )
    )
    hard_breaches.extend(git_errors)

    metrics = _compute_metrics(
        repo_root, changes, untracked_set, insertions, deletions, commit_count, cfg
    )
    drift_signals, probes = _evaluate_drift(metrics, cfg)

    if hard_breaches:
        zone = ZONE_HARD_FLOOR_BREACH
        overall_status = "OBSTRUCTED"
        verdict = "BEI"
        blocks_action = True
        silent_clear = False
        exit_code = 1
        summary = (
            f"BEI [{zone}] {target_label}: {len(hard_breaches)} hard-floor breach(es), "
            f"{len(drift_signals)} drift signal(s)."
        )
    elif drift_signals:
        zone = ZONE_SLIPPERY_LIGHTHOUSE
        overall_status = "ADVISORY_LIGHTHOUSE"
        verdict = "WEI"
        blocks_action = False
        silent_clear = False
        exit_code = 2
        summary = (
            f"WEI [{zone}] {target_label}: 0 hard-floor breaches, "
            f"{len(drift_signals)} advisory drift signal(s) "
            f"(+{metrics['insertions']}/-{metrics['deletions']}, "
            f"net_new={metrics['net_new_files']}, shadow_lean={metrics['shadow_lean_files']})."
        )
    else:
        zone = ZONE_FREE_INTERIOR_SILENT
        overall_status = "GROUNDED"
        verdict = "DING"
        blocks_action = False
        silent_clear = True
        exit_code = 0
        summary = (
            f"DING [{zone}] {target_label}: {metrics['commit_count']}c, "
            f"+{metrics['insertions']}/-{metrics['deletions']}, "
            f"0 hard-floor breaches, within norms."
        )

    return {
        "schema": COLLAB_LIGHTHOUSE_SCHEMA,
        "zone": zone,
        "overall_status": overall_status,
        "verdict": verdict,
        "blocks_action": blocks_action,
        "silent_clear": silent_clear,
        "voluntary_refusal_penalty": 0,
        "exit_code": exit_code,
        "mode": mode,
        "target": target_label,
        "repo_root": str(repo_root),
        "base_rev": base_rev,
        "head_rev": head_rev,
        "normative_boundary": cfg.normative_boundary,
        "epistemic_limit": EPISTEMIC_LIMIT_TAG,
        "thresholds": cfg.to_dict(),
        "metrics": metrics,
        "hard_floor_breaches": hard_breaches,
        "git_errors": git_errors,
        "malformed_freeze_entries": malformed_freeze_entries,
        "drift_signals": drift_signals,
        "probes": probes,
        "summary": summary,
    }


def format_report(report: dict[str, Any]) -> str:
    """Format a compact human-readable lighthouse card."""
    lines = [report["summary"]]
    if report["zone"] == ZONE_FREE_INTERIOR_SILENT:
        return lines[0]

    for breach in report["hard_floor_breaches"]:
        lines.append(f"  [HARD] {breach['code']}: {breach['detail']}")
    for signal in report["drift_signals"]:
        lines.append(f"  [DRIFT] {signal['code']}: {signal['detail']}")
    if report["probes"]:
        lines.append("  Probes (voluntary, non-blocking):")
        for probe in report["probes"]:
            lines.append(f"    - {probe}")
    lines.append(f"  Limit: {report['epistemic_limit']}")
    return "\n".join(lines)


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python3 -B -O -m mirror.collab_lighthouse",
        description=(
            "Human-AI collaboration Shengsheng Boundary Lighthouse on Git history "
            "(open-mirror-collab-lighthouse/v1)."
        ),
    )
    parser.add_argument("--repo", default=None, help="Path inside target git repository (default: cwd).")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--range", dest="rev_range", help="Git revision range <base>..<head>.")
    target.add_argument("--staged", action="store_true", help="Inspect staged index changes vs HEAD.")
    target.add_argument(
        "--working-tree",
        action="store_true",
        help="Inspect working-tree changes (including untracked files) vs HEAD.",
    )
    parser.add_argument("--json", action="store_true", help="Emit structured JSON report.")
    parser.add_argument("--max-net-new-files", type=int, default=15)
    parser.add_argument("--max-net-insertions", type=int, default=2500)
    parser.add_argument("--max-unintegrated-sprawl-files", type=int, default=10)
    parser.add_argument("--max-shadow-lean-files", type=int, default=5)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    try:
        thresholds = CollabThresholds(
            max_net_new_files=args.max_net_new_files,
            max_net_insertions=args.max_net_insertions,
            max_unintegrated_sprawl_files=args.max_unintegrated_sprawl_files,
            max_shadow_lean_files=args.max_shadow_lean_files,
        )
        report = evaluate_git_history(
            repo=args.repo,
            rev_range=args.rev_range,
            staged=args.staged,
            working_tree=args.working_tree,
            thresholds=thresholds,
        )
    except Exception as exc:
        err_payload = {
            "schema": COLLAB_LIGHTHOUSE_SCHEMA,
            "error": str(exc),
            "exit_code": 3,
        }
        if args.json:
            print(json.dumps(err_payload, ensure_ascii=False, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 3

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(format_report(report))
    return int(report["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
