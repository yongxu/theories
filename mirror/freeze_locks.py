"""Authoritative versioned freeze-spec parser and verifier (`open-mirror-freeze-locks/v1`).

Pure Python 3.11+ standard library only. Safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math or literals
- Explicit 7-category coverage (`verified`, `mismatched`, `missing_required`,
  `withheld_declared`, `unsupported_layout`, `ambiguous`, `malformed`)
- Zero verified hashes on a freeze spec is NEVER valid/OK (`ok=False`).
- NEVER silently drops an entire hash map when one entry is non-64-hex.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
from typing import Any, Callable, Collection, Mapping

FREEZE_LOCKS_SCHEMA = "open-mirror-freeze-locks/v1"

LIVE_CODE_PREFIXES: tuple[str, ...] = (
    "mirror/",
    "formal/Dao/",
    "wen/crates/",
    "wen/scripts/",
    "wen/spec/",
    "wen/atlas/",
)

_GIT_COMMIT_HEX_RE = re.compile(r"^[0-9a-f]{40}$")
_CODE_SNAPSHOT_VERIFICATION_METHOD = "git_show_sha256"

KNOWN_HASH_MAP_KEYS: frozenset[str] = frozenset({
    "locked_sha256",
    "sha256",
    "files_sha256",
    "hashes",
    "frozen_files_sha256",
    "local_files_sha256",
    "locked_data_sha256",
    "locked_files_sha256",
    "locked_file_sha256",
    "file_sha256",
    "file_hashes",
    "code_sha256",
    "upstream_readonly_sha256",
    "frozen_file_sha256",
    "auditor_sha256",
    "noaa_readonly_sha256",
    "result_hashes",
    "audited_frozen_originals_sha256",
    "dataset_sha256",
    "repo_judge_sha256",
    "repo_archive_sha256",
    "stage1_packet_sha256",
})

NESTED_CONTAINER_KEYS: frozenset[str] = frozenset({
    "files",
    "artifacts",
    "locked_files",
    "entries",
})

_SHA256_HEX_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_HEX_KEY_SUFFIXES: tuple[str, ...] = ("_sha256", "_hashes", "_hash")
_NESTED_PATH_KEYS: tuple[str, ...] = ("repo_relative_path", "path", "file", "relpath", "name")
_NESTED_HASH_KEYS: tuple[str, ...] = ("sha256", "hash", "digest", "expected_sha256")
_READ_CHUNK_BYTES = 65536

SnapshotReader = Callable[[str], bytes | None]


def _reject_float_constant(raw: str) -> Any:
    raise ValueError(f"floating-point or non-finite JSON literal forbidden: {raw!r}")


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val.strip()))


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest of a file using fixed-size reads."""
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(_READ_CHUNK_BYTES)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


@dataclass(frozen=True)
class FreezeLockEntry:
    """Single freeze-lock entry with its verification outcome."""

    key: str
    section: str
    target: str
    expected_sha256: str
    resolved_path: str = ""
    actual_sha256: str = ""
    reason: str = ""

    def to_dict(self) -> dict[str, str]:
        return {
            "key": self.key,
            "section": self.section,
            "target": self.target,
            "expected_sha256": self.expected_sha256,
            "resolved_path": self.resolved_path,
            "actual_sha256": self.actual_sha256,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class FreezeLockReport:
    """Structured 7-category verification report for a FREEZE-SPEC*.json file."""

    schema: str
    spec_path: str
    spec_sha256: str
    verified: tuple[FreezeLockEntry, ...]
    mismatched: tuple[FreezeLockEntry, ...]
    missing_required: tuple[FreezeLockEntry, ...]
    withheld_declared: tuple[FreezeLockEntry, ...]
    unsupported_layout: tuple[str, ...]
    ambiguous: tuple[FreezeLockEntry, ...]
    malformed: tuple[FreezeLockEntry, ...]
    total_verified: int
    ok: bool

    @property
    def public_only(self) -> bool:
        return bool(self.withheld_declared)

    @property
    def fully_verified(self) -> bool:
        return self.ok and not self.withheld_declared

    @property
    def counts(self) -> dict[str, int]:
        return {
            "verified": len(self.verified),
            "mismatched": len(self.mismatched),
            "missing_required": len(self.missing_required),
            "withheld_declared": len(self.withheld_declared),
            "unsupported_layout": len(self.unsupported_layout),
            "ambiguous": len(self.ambiguous),
            "malformed": len(self.malformed),
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "spec_path": self.spec_path,
            "spec_sha256": self.spec_sha256,
            "ok": self.ok,
            "public_only": self.public_only,
            "fully_verified": self.fully_verified,
            "total_verified": self.total_verified,
            "counts": self.counts,
            "verified": [e.to_dict() for e in self.verified],
            "mismatched": [e.to_dict() for e in self.mismatched],
            "missing_required": [e.to_dict() for e in self.missing_required],
            "withheld_declared": [e.to_dict() for e in self.withheld_declared],
            "unsupported_layout": list(self.unsupported_layout),
            "ambiguous": [e.to_dict() for e in self.ambiguous],
            "malformed": [e.to_dict() for e in self.malformed],
        }


def make_git_snapshot_reader(repo_root: Path, rev: str = "HEAD") -> SnapshotReader:
    """Return a SnapshotReader backed by `git show <rev>:<repo_rel_path>`."""
    root = repo_root.resolve()
    clean_rev = rev.strip()
    if not clean_rev or clean_rev.startswith("-"):
        raise ValueError(f"invalid git revision: {rev!r}")

    def _read(repo_rel: str) -> bytes | None:
        norm = repo_rel.replace("\\", "/").lstrip("/")
        if not norm or ".." in Path(norm).parts:
            return None
        try:
            proc = subprocess.run(
                ["git", "-c", "core.fsmonitor=false", "show", f"{clean_rev}:{norm}"],
                cwd=str(root),
                capture_output=True,
                check=False,
            )
        except OSError:
            return None
        if proc.returncode != 0:
            return None
        return proc.stdout

    return _read


def _is_hash_map_key(key: str) -> bool:
    if key in KNOWN_HASH_MAP_KEYS:
        return True
    low = key.lower()
    return any(low.endswith(suf) for suf in _HEX_KEY_SUFFIXES)


def _extract_nested_dict_hash(obj: Mapping[str, Any]) -> str | None:
    for hk in _NESTED_HASH_KEYS:
        if hk in obj:
            raw = obj[hk]
            if isinstance(raw, str):
                return raw.strip()
            return ""
    return None


def _extract_nested_dict_path(obj: Mapping[str, Any]) -> str | None:
    for pk in _NESTED_PATH_KEYS:
        val = obj.get(pk)
        if isinstance(val, str) and val.strip():
            return val.strip()
    return None


def _resolve_corpus_alias(raw_key: str, data: Mapping[str, Any]) -> str:
    if raw_key == "corpus":
        corpus_name = data.get("corpus_name")
        if isinstance(corpus_name, str) and corpus_name.strip():
            return corpus_name.strip()
    return raw_key


def extract_freeze_entries(
    data: Mapping[str, Any],
) -> tuple[list[tuple[str, str, str]], list[FreezeLockEntry], list[str]]:
    """Extract `(section, target_path, expected_sha256)` entries from parsed spec JSON.

    Never drops an entire map when one entry is malformed; malformed entries are
    returned separately in the second list. Unsupported nested layouts are returned
    in the third list.
    """
    valid_entries: list[tuple[str, str, str]] = []
    malformed: list[FreezeLockEntry] = []
    unsupported: list[str] = []

    def _record_entry(section: str, raw_key: str, raw_val: Any) -> None:
        target = _resolve_corpus_alias(raw_key, data)
        if not isinstance(raw_key, str) or not raw_key.strip():
            malformed.append(FreezeLockEntry(
                key=str(raw_key),
                section=section,
                target=str(target),
                expected_sha256="",
                reason="empty_or_non_string_key",
            ))
            return
        if not isinstance(raw_val, str):
            malformed.append(FreezeLockEntry(
                key=raw_key,
                section=section,
                target=target,
                expected_sha256=repr(raw_val),
                reason="non_string_digest",
            ))
            return
        digest = raw_val.strip()
        if not _is_hex64(digest):
            malformed.append(FreezeLockEntry(
                key=raw_key,
                section=section,
                target=target,
                expected_sha256=digest,
                reason="non_64_hex_digest",
            ))
            return
        valid_entries.append((section, target, digest.lower()))

    for key, val in data.items():
        if not isinstance(key, str):
            continue
        if key == "code_snapshot_pins":
            # Verified separately via git show <git_commit>:<path> SHA-256.
            continue
        if isinstance(val, dict) and _is_hash_map_key(key):
            if not val:
                unsupported.append(f"empty_hash_map:{key}")
                continue
            for fn, digest in val.items():
                if isinstance(digest, dict):
                    nested_sha = _extract_nested_dict_hash(digest)
                    if nested_sha is None:
                        malformed.append(FreezeLockEntry(
                            key=str(fn),
                            section=key,
                            target=str(fn),
                            expected_sha256="",
                            reason="nested_dict_missing_sha256",
                        ))
                    else:
                        nested_target = _extract_nested_dict_path(digest) or str(fn)
                        _record_entry(key, nested_target, nested_sha)
                else:
                    _record_entry(key, str(fn), digest)
        elif key in NESTED_CONTAINER_KEYS:
            if isinstance(val, dict):
                found_any = False
                for fn, item in val.items():
                    if isinstance(item, str):
                        found_any = True
                        _record_entry(key, str(fn), item)
                    elif isinstance(item, dict):
                        nested_sha = _extract_nested_dict_hash(item)
                        if nested_sha is not None:
                            found_any = True
                            nested_target = _extract_nested_dict_path(item) or str(fn)
                            _record_entry(key, nested_target, nested_sha)
                        else:
                            malformed.append(FreezeLockEntry(
                                key=str(fn),
                                section=key,
                                target=str(fn),
                                expected_sha256="",
                                reason="nested_entry_missing_sha256",
                            ))
                            found_any = True
                    else:
                        malformed.append(FreezeLockEntry(
                            key=str(fn),
                            section=key,
                            target=str(fn),
                            expected_sha256=repr(item),
                            reason="unsupported_nested_entry_type",
                        ))
                        found_any = True
                if not found_any:
                    unsupported.append(f"empty_container:{key}")
            elif isinstance(val, list):
                if not val:
                    unsupported.append(f"empty_container:{key}")
                    continue
                for idx, item in enumerate(val):
                    if not isinstance(item, dict):
                        malformed.append(FreezeLockEntry(
                            key=f"{key}[{idx}]",
                            section=key,
                            target="",
                            expected_sha256=repr(item),
                            reason="list_entry_not_dict",
                        ))
                        continue
                    nested_target = _extract_nested_dict_path(item)
                    nested_sha = _extract_nested_dict_hash(item)
                    if not nested_target:
                        malformed.append(FreezeLockEntry(
                            key=f"{key}[{idx}]",
                            section=key,
                            target="",
                            expected_sha256="" if nested_sha is None else nested_sha,
                            reason="list_entry_missing_path",
                        ))
                    elif nested_sha is None:
                        malformed.append(FreezeLockEntry(
                            key=nested_target,
                            section=key,
                            target=nested_target,
                            expected_sha256="",
                            reason="list_entry_missing_sha256",
                        ))
                    else:
                        _record_entry(key, nested_target, nested_sha)
            else:
                unsupported.append(f"non_container:{key}")
        elif isinstance(val, dict) and key not in ("firewalls", "metadata", "gates"):
            # Handle arbitrary nested `{path: {"sha256": ...}}` dicts without touching prose/rule dicts.
            dict_items = [
                (fn, item) for fn, item in val.items()
                if isinstance(item, dict) and any(hk in item for hk in _NESTED_HASH_KEYS)
            ]
            if dict_items:
                for fn, item in dict_items:
                    nested_sha = _extract_nested_dict_hash(item)
                    nested_target = _extract_nested_dict_path(item) or str(fn)
                    _record_entry(key, nested_target, "" if nested_sha is None else nested_sha)

    return valid_entries, malformed, unsupported


def _safe_rel_to_root(path: Path, root: Path) -> str | None:
    try:
        resolved = path.resolve()
        return resolved.relative_to(root).as_posix()
    except (OSError, ValueError):
        return None


def _is_safe_rel_str(raw: str) -> bool:
    if not raw or raw.startswith("/") or raw.startswith("\\"):
        return False
    parts = Path(raw.replace("\\", "/")).parts
    return ".." not in parts


def _normalize_withheld_set(withheld_files: Collection[str]) -> tuple[set[str], set[str]]:
    exact: set[str] = set()
    basenames: set[str] = set()
    for item in withheld_files:
        if not isinstance(item, str):
            continue
        norm = item.replace("\\", "/").strip().lstrip("./")
        if not norm:
            continue
        exact.add(norm)
        if "/" not in norm:
            basenames.add(norm)
    return exact, basenames


def _is_withheld_match(
    target: str,
    spec_dir_rel: str | None,
    withheld_exact: set[str],
    withheld_basenames: set[str],
) -> bool:
    norm_t = target.replace("\\", "/").strip().lstrip("./")
    if norm_t in withheld_exact:
        return True
    if "/" not in norm_t and norm_t in withheld_basenames:
        return True
    if spec_dir_rel:
        joined = f"{spec_dir_rel}/{norm_t}"
        if joined in withheld_exact:
            return True
        prefix = f"{spec_dir_rel}/"
        if norm_t.startswith(prefix) and norm_t[len(prefix):] in withheld_exact:
            return True
    if norm_t.startswith("experiments/"):
        stripped = norm_t[len("experiments/"):]
        for w in withheld_exact:
            if w == norm_t or w.endswith("/" + stripped) or w == stripped:
                return True
    return False


def _candidate_repo_rels(
    target: str,
    spec_dir: Path,
    repo_root: Path,
    *,
    section_base_dir: str | None = None,
) -> tuple[list[str], list[str]]:
    """Generate `(primary_candidates, fallback_candidates)` as safe repo-relative paths."""
    norm_t = target.replace("\\", "/").strip()
    if not _is_safe_rel_str(norm_t):
        return [], []

    seen: set[str] = set()
    primary: list[str] = []
    fallback: list[str] = []

    def _add(bucket: list[str], rel: str | None) -> None:
        if not rel or not _is_safe_rel_str(rel):
            return
        clean = rel.replace("\\", "/").strip("./")
        if clean and clean not in seen:
            seen.add(clean)
            bucket.append(clean)

    # Explicit `<prefix>_dir` companion base directory takes strict precedence for that section.
    if section_base_dir:
        base_clean = section_base_dir.replace("\\", "/").strip().strip("/")
        if _is_safe_rel_str(base_clean):
            _add(primary, f"{base_clean}/{norm_t}")
        return primary, fallback

    spec_dir_rel = _safe_rel_to_root(spec_dir, repo_root)
    if spec_dir_rel:
        _add(primary, f"{spec_dir_rel}/{norm_t}")
    _add(primary, norm_t)

    # Parent directory fallback for nested experiment suites (e.g. `rediscovering-rigor-v1/exp1_*`).
    emp_root = (repo_root / "empirical").resolve()
    parent_dir = spec_dir.parent.resolve()
    if parent_dir != emp_root and emp_root in parent_dir.parents:
        parent_rel = _safe_rel_to_root(parent_dir, repo_root)
        if parent_rel:
            _add(fallback, f"{parent_rel}/{norm_t}")

    # Legacy pre-reorg `experiments/<exp_dir>/<rest>` fallback.
    if norm_t.startswith("experiments/"):
        rest = norm_t[len("experiments/"):]
        parts = rest.split("/", 1)
        exp_dir_name = parts[0]
        sub_path = parts[1] if len(parts) == 2 else ""
        if exp_dir_name and sub_path:
            if spec_dir.name == exp_dir_name and spec_dir_rel:
                _add(fallback, f"{spec_dir_rel}/{sub_path}")
            _add(fallback, f"empirical/{rest}")
            if emp_root.is_dir():
                for cat_dir in sorted(emp_root.iterdir()):
                    if not cat_dir.is_dir():
                        continue
                    cand_dir = cat_dir / exp_dir_name
                    if cand_dir.is_dir():
                        cat_rel = _safe_rel_to_root(cand_dir, repo_root)
                        if cat_rel:
                            _add(fallback, f"{cat_rel}/{sub_path}")

    # `data/` fallback for bare filenames (e.g. `l5-oss-commit-split-v5`).
    if "/" not in norm_t and spec_dir_rel:
        _add(fallback, f"{spec_dir_rel}/data/{norm_t}")

    return primary, fallback


def verify_freeze_spec(
    spec_path: Path | str,
    repo_root: Path | None = None,
    *,
    withheld_files: Collection[str] = (),
    snapshot_reader: SnapshotReader | None = None,
) -> FreezeLockReport:
    """Parse and verify a `FREEZE-SPEC*.json` file with explicit 7-category coverage."""
    sp = Path(spec_path)
    root = (repo_root if repo_root is not None else Path(__file__).resolve().parent.parent).resolve()
    spec_rel = _safe_rel_to_root(sp, root) or str(sp)
    spec_dir = sp.resolve().parent
    spec_dir_rel = _safe_rel_to_root(spec_dir, root)

    def _read_rel_bytes(repo_rel: str) -> bytes | None:
        if snapshot_reader is not None:
            return snapshot_reader(repo_rel)
        cand = root / repo_rel
        try:
            resolved = cand.resolve()
            resolved.relative_to(root)
        except (OSError, ValueError):
            return None
        if not resolved.is_file():
            return None
        try:
            return resolved.read_bytes()
        except OSError:
            return None

    spec_bytes: bytes | None
    if snapshot_reader is not None and _safe_rel_to_root(sp, root) is not None:
        spec_bytes = snapshot_reader(spec_rel)
    else:
        try:
            spec_bytes = sp.read_bytes()
        except OSError:
            spec_bytes = None

    if spec_bytes is None:
        return FreezeLockReport(
            schema=FREEZE_LOCKS_SCHEMA,
            spec_path=spec_rel,
            spec_sha256="",
            verified=(),
            mismatched=(),
            missing_required=(),
            withheld_declared=(),
            unsupported_layout=(),
            ambiguous=(),
            malformed=(FreezeLockEntry(
                key=spec_rel,
                section="<file>",
                target=spec_rel,
                expected_sha256="",
                reason="spec_unreadable_or_missing",
            ),),
            total_verified=0,
            ok=False,
        )

    spec_sha = _sha256_bytes(spec_bytes)
    try:
        data = json.loads(
            spec_bytes.decode("utf-8"),
            parse_float=str,
            parse_constant=_reject_float_constant,
        )
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return FreezeLockReport(
            schema=FREEZE_LOCKS_SCHEMA,
            spec_path=spec_rel,
            spec_sha256=spec_sha,
            verified=(),
            mismatched=(),
            missing_required=(),
            withheld_declared=(),
            unsupported_layout=(),
            ambiguous=(),
            malformed=(FreezeLockEntry(
                key=spec_rel,
                section="<json>",
                target=spec_rel,
                expected_sha256="",
                reason=f"invalid_json:{type(exc).__name__}",
            ),),
            total_verified=0,
            ok=False,
        )

    if not isinstance(data, dict):
        return FreezeLockReport(
            schema=FREEZE_LOCKS_SCHEMA,
            spec_path=spec_rel,
            spec_sha256=spec_sha,
            verified=(),
            mismatched=(),
            missing_required=(),
            withheld_declared=(),
            unsupported_layout=("spec_root_not_dict",),
            ambiguous=(),
            malformed=(),
            total_verified=0,
            ok=False,
        )

    valid_entries, malformed_entries, unsupported_items = extract_freeze_entries(data)
    withheld_exact, withheld_basenames = _normalize_withheld_set(withheld_files)

    verified: list[FreezeLockEntry] = []
    mismatched: list[FreezeLockEntry] = []
    missing_required: list[FreezeLockEntry] = []
    withheld_declared: list[FreezeLockEntry] = []
    ambiguous: list[FreezeLockEntry] = []

    for section, target, expected_sha in valid_entries:
        if not _is_safe_rel_str(target):
            malformed_entries.append(FreezeLockEntry(
                key=target,
                section=section,
                target=target,
                expected_sha256=expected_sha,
                reason="unsafe_or_absolute_path",
            ))
            continue

        section_base_dir: str | None = None
        for suf in ("_sha256", "_hashes", "_hash"):
            if section.endswith(suf):
                dir_key = f"{section[:-len(suf)]}_dir"
                cand_dir_val = data.get(dir_key)
                if isinstance(cand_dir_val, str) and cand_dir_val.strip():
                    section_base_dir = cand_dir_val.strip()
                    break

        primary_cands, fallback_cands = _candidate_repo_rels(
            target,
            spec_dir,
            root,
            section_base_dir=section_base_dir,
        )
        found: list[tuple[str, str]] = []
        for rel in primary_cands:
            raw = _read_rel_bytes(rel)
            if raw is not None:
                found.append((rel, _sha256_bytes(raw)))
                # Exact local spec_dir match takes strict precedence over repo-root match.
                if spec_dir_rel and rel == f"{spec_dir_rel}/{target.replace(chr(92), '/').strip()}":
                    break
        if not found:
            for rel in fallback_cands:
                raw = _read_rel_bytes(rel)
                if raw is not None:
                    found.append((rel, _sha256_bytes(raw)))

        if not found:
            if _is_withheld_match(target, spec_dir_rel, withheld_exact, withheld_basenames):
                withheld_declared.append(FreezeLockEntry(
                    key=target,
                    section=section,
                    target=target,
                    expected_sha256=expected_sha,
                    reason="declared_withheld_not_present",
                ))
            else:
                missing_required.append(FreezeLockEntry(
                    key=target,
                    section=section,
                    target=target,
                    expected_sha256=expected_sha,
                    reason="file_not_found",
                ))
            continue

        # Multiple distinct files matched with disagreeing hashes -> ambiguous.
        distinct_hashes = {sha for _, sha in found}
        if len(distinct_hashes) > 1:
            joined = ",".join(rel for rel, _ in found)
            ambiguous.append(FreezeLockEntry(
                key=target,
                section=section,
                target=target,
                expected_sha256=expected_sha,
                resolved_path=joined,
                reason="multiple_candidates_disagree",
            ))
            continue

        resolved_rel, actual_sha = found[0]
        if actual_sha == expected_sha:
            verified.append(FreezeLockEntry(
                key=target,
                section=section,
                target=target,
                expected_sha256=expected_sha,
                resolved_path=resolved_rel,
                actual_sha256=actual_sha,
                reason="ok",
            ))
        else:
            mismatched.append(FreezeLockEntry(
                key=target,
                section=section,
                target=target,
                expected_sha256=expected_sha,
                resolved_path=resolved_rel,
                actual_sha256=actual_sha,
                reason="sha256_mismatch",
            ))

    def _git_commit_exists(rev: str) -> bool:
        try:
            proc = subprocess.run(
                ["git", "-c", "core.fsmonitor=false", "cat-file", "-e", f"{rev}^{{commit}}"],
                cwd=str(root),
                capture_output=True,
                check=False,
            )
            return proc.returncode == 0
        except OSError:
            return False

    if "code_snapshot_pins" in data:
        pins = data["code_snapshot_pins"]
        if not isinstance(pins, dict):
            malformed_entries.append(FreezeLockEntry(
                key="code_snapshot_pins",
                section="code_snapshot_pins",
                target="code_snapshot_pins",
                expected_sha256="",
                reason="code_snapshot_pins_not_dict",
            ))
        else:
            raw_commit = pins.get("git_commit")
            raw_method = pins.get("verification_method")
            raw_files = pins.get("files")
            pins_header_ok = True
            if not isinstance(raw_commit, str) or not _GIT_COMMIT_HEX_RE.fullmatch(raw_commit.strip()):
                malformed_entries.append(FreezeLockEntry(
                    key="git_commit",
                    section="code_snapshot_pins",
                    target="code_snapshot_pins.git_commit",
                    expected_sha256=repr(raw_commit),
                    reason="invalid_git_commit_sha",
                ))
                pins_header_ok = False
            if raw_method != _CODE_SNAPSHOT_VERIFICATION_METHOD:
                malformed_entries.append(FreezeLockEntry(
                    key="verification_method",
                    section="code_snapshot_pins",
                    target="code_snapshot_pins.verification_method",
                    expected_sha256=repr(raw_method),
                    reason="unsupported_verification_method",
                ))
                pins_header_ok = False
            if not isinstance(raw_files, dict) or not raw_files:
                unsupported_items.append("empty_or_invalid_code_snapshot_pins_files")
                pins_header_ok = False
            if pins_header_ok:
                clean_commit = raw_commit.strip()
                commit_present = _git_commit_exists(clean_commit)
                git_reader = make_git_snapshot_reader(root, rev=clean_commit) if commit_present else None
                for raw_path, raw_digest in sorted(raw_files.items()):
                    if not isinstance(raw_path, str) or not _is_safe_rel_str(raw_path.strip()):
                        malformed_entries.append(FreezeLockEntry(
                            key=str(raw_path),
                            section="code_snapshot_pins",
                            target=str(raw_path),
                            expected_sha256="" if not isinstance(raw_digest, str) else raw_digest.strip(),
                            reason="unsafe_or_invalid_pin_path",
                        ))
                        continue
                    norm_pin = raw_path.replace("\\", "/").strip().lstrip("./")
                    if not isinstance(raw_digest, str) or not _is_hex64(raw_digest):
                        malformed_entries.append(FreezeLockEntry(
                            key=norm_pin,
                            section="code_snapshot_pins",
                            target=norm_pin,
                            expected_sha256=repr(raw_digest) if not isinstance(raw_digest, str) else raw_digest.strip(),
                            reason="non_64_hex_digest",
                        ))
                        continue
                    expected_pin_sha = raw_digest.strip().lower()
                    git_ref_label = f"git:{clean_commit[:12]}:{norm_pin}"
                    if not commit_present or git_reader is None:
                        missing_required.append(FreezeLockEntry(
                            key=norm_pin,
                            section="code_snapshot_pins",
                            target=norm_pin,
                            expected_sha256=expected_pin_sha,
                            resolved_path=git_ref_label,
                            reason="git_commit_missing",
                        ))
                        continue
                    blob = git_reader(norm_pin)
                    if blob is None:
                        missing_required.append(FreezeLockEntry(
                            key=norm_pin,
                            section="code_snapshot_pins",
                            target=norm_pin,
                            expected_sha256=expected_pin_sha,
                            resolved_path=git_ref_label,
                            reason="git_snapshot_blob_missing",
                        ))
                        continue
                    actual_pin_sha = _sha256_bytes(blob)
                    if actual_pin_sha == expected_pin_sha:
                        verified.append(FreezeLockEntry(
                            key=norm_pin,
                            section="code_snapshot_pins",
                            target=norm_pin,
                            expected_sha256=expected_pin_sha,
                            resolved_path=git_ref_label,
                            actual_sha256=actual_pin_sha,
                            reason="ok_git_snapshot",
                        ))
                    else:
                        mismatched.append(FreezeLockEntry(
                            key=norm_pin,
                            section="code_snapshot_pins",
                            target=norm_pin,
                            expected_sha256=expected_pin_sha,
                            resolved_path=git_ref_label,
                            actual_sha256=actual_pin_sha,
                            reason="git_snapshot_sha256_mismatch",
                        ))

    total_verified = len(verified)
    if total_verified == 0 and not malformed_entries and not mismatched and not missing_required and not ambiguous and not withheld_declared:
        if "zero_hash_entries" not in unsupported_items:
            unsupported_items.append("zero_hash_entries")

    # Zero verified hashes on a freeze spec is NEVER valid/OK.
    ok = (
        total_verified > 0
        and not mismatched
        and not missing_required
        and not ambiguous
        and not malformed_entries
        and not unsupported_items
    )

    return FreezeLockReport(
        schema=FREEZE_LOCKS_SCHEMA,
        spec_path=spec_rel,
        spec_sha256=spec_sha,
        verified=tuple(verified),
        mismatched=tuple(mismatched),
        missing_required=tuple(missing_required),
        withheld_declared=tuple(withheld_declared),
        unsupported_layout=tuple(unsupported_items),
        ambiguous=tuple(ambiguous),
        malformed=tuple(malformed_entries),
        total_verified=total_verified,
        ok=ok,
    )


def audit_freeze_specs_no_live_code(
    repo_root: Path | str | None = None,
) -> list[dict[str, str]]:
    """Audit all `empirical/**/FREEZE-SPEC*.json` for working-tree live-code locks.

    Returns a deterministic list of violation dicts if ANY freeze spec pins live
    production paths (`LIVE_CODE_PREFIXES`) in its working-tree hash map instead
    of `code_snapshot_pins`. An empty list means zero violations.
    """
    root = (
        Path(repo_root).resolve()
        if repo_root is not None
        else Path(__file__).resolve().parent.parent
    )
    emp_dir = root / "empirical"
    if not emp_dir.is_dir():
        return []

    violations: list[dict[str, str]] = []
    for sp in sorted(emp_dir.rglob("FREEZE-SPEC*.json")):
        if not sp.is_file():
            continue
        spec_rel = _safe_rel_to_root(sp, root) or str(sp)
        try:
            raw_text = sp.read_text(encoding="utf-8")
            data = json.loads(
                raw_text,
                parse_float=str,
                parse_constant=_reject_float_constant,
            )
        except (OSError, ValueError, json.JSONDecodeError):
            continue
        if not isinstance(data, dict):
            continue
        valid_entries, malformed_entries, _ = extract_freeze_entries(data)
        candidates: list[tuple[str, str]] = [
            (section, target) for section, target, _ in valid_entries
        ]
        candidates.extend((entry.section, entry.target) for entry in malformed_entries)
        for section, target in candidates:
            norm = target.replace("\\", "/").strip().lstrip("./")
            if any(norm.startswith(prefix) for prefix in LIVE_CODE_PREFIXES):
                violations.append({
                    "spec_path": spec_rel,
                    "section": section,
                    "target": norm,
                    "reason": "live_code_in_working_tree_freeze_map",
                })
    return violations
