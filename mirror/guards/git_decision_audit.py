#!/usr/bin/env python3
"""Zero-ritual Git-native Track 1 decision audit for Open Mirror.

Reads first-parent Git history directly (zero out-of-git diary required),
selects the pre-committed denominator N of commits touching core ledger/spine
paths, extracts deterministic receipt signals, checks for downstream retraction
or narrowing commits within an observation window, and emits exact Fraction
interval bounds in canonical JSON (open-mirror-git-decision-audit/v1).

Safe under ``python3 -B -O``: pure Python 3 stdlib, zero bare ``assert``
statements, zero float literals or floating-point arithmetic.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from fractions import Fraction
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from typing import Sequence


SCHEMA = "open-mirror-git-decision-audit/v1"
WALL_BITS = 1  # 0x01 YAN
WALLS = ("YAN",)

CORE_PATHS: tuple[str, ...] = (
    "docs/LOOP.md",
    "empirical/TESTS.md",
    "empirical/TESTS.zh.md",
    "formal/layers.toml",
)
CORE_PATH_SET = frozenset(CORE_PATHS)
DEAD_ENDS_PATH = "history/archaeology/data/dead_ends.json"

DEFAULT_RANGE = "HEAD~20..HEAD"
DEFAULT_WINDOW_DAYS = 14

RECEIPT_SIGNAL_RE = re.compile(
    r"(?<![A-Za-z0-9])"
    r"(?:nanoda_bin|StatementReviewReceipt|GeneralBundle|ERRATUM|DE-\d{2,}|bridges_ledger|cutover_verify)"
    r"(?![A-Za-z0-9])"
)
DE_ID_RE = re.compile(r"(?<![A-Za-z0-9])DE-\d{2,}(?![A-Za-z0-9])")
STRUCTURED_ID_RE = re.compile(
    r"(?<![A-Za-z0-9])[A-Z][A-Z0-9]*-[A-Za-z0-9_-]*\d[A-Za-z0-9_-]*(?![A-Za-z0-9])"
)
ERRATUM_BASENAME_RE = re.compile(r"^ERRATUM.*\.md$")
STATUS_LINE_RE = re.compile(
    r"STATUS\s+\d{4}-\d{2}-\d{2}:\s*(?:RETRACTED|NARROWED)(?![A-Za-z0-9])"
)

COMMON_NON_TRIAL_IDS = frozenset(
    {
        "UTF-8",
        "UTF-16",
        "UTF-32",
        "ISO-8601",
        "SHA-1",
        "SHA-256",
        "SHA-512",
        "RFC-8259",
        "HTTP-1",
        "HTTP-2",
        "JSON-RPC",
        "EXIT-0",
    }
)

TRIVIAL_BASENAMES = frozenset(
    {
        "README.md",
        "README.zh.md",
        "INDEX.md",
        "AGENTS.md",
        "THEWAY.md",
        "LOOP.md",
        "TESTS.md",
        "TESTS.zh.md",
        "layers.toml",
        "dead_ends.json",
        "dead-ends-and-retractions.zh.md",
        "ERRATUM.md",
        "STATUS.md",
        "status.md",
        "MANIFEST.json",
        "__init__.py",
        "lib.rs",
        "mod.rs",
        "main.rs",
        "test.py",
    }
)

TRIVIAL_DIRS = frozenset(
    {
        "",
        ".",
        "docs",
        "docs/design",
        "empirical",
        "empirical/llm",
        "empirical/agents",
        "empirical/human",
        "formal",
        "formal/Dao",
        "formal/scripts",
        "mirror",
        "mirror/tests",
        "wen",
        "wen/scripts",
        "wen/spec",
        "wen/web",
        "wen/crates",
        "wen/bridges",
        "history",
        "history/archaeology",
        "history/archaeology/data",
        "history/archaeology/ledgers",
        "history/design-archive",
        "history/retired-protocols",
        "tests",
        "scripts",
        "src",
        "data",
        "spec",
        "core",
        "kernel",
    }
)

_FIELD_SEP = "\x1f"


class AuditError(RuntimeError):
    """Raised when CLI arguments or Git queries fail."""


@dataclass(frozen=True)
class CommitInfo:
    sha: str
    parents: tuple[str, ...]
    timestamp: datetime
    subject: str
    body: str
    changed_files: tuple[str, ...]
    added_lines_by_file: dict[str, tuple[str, ...]]
    status_hunk_lines_by_file: dict[str, tuple[str, ...]]

    @property
    def message(self) -> str:
        if self.body:
            return f"{self.subject}\n{self.body}"
        return self.subject

    @property
    def all_added_lines(self) -> tuple[str, ...]:
        lines: list[str] = []
        for file_lines in self.added_lines_by_file.values():
            lines.extend(file_lines)
        return tuple(lines)


@dataclass(frozen=True)
class OverlapSignature:
    sha: str
    paths: frozenset[str]
    basenames: frozenset[str]
    dirs: frozenset[str]
    dir_slugs: frozenset[str]
    ids: frozenset[str]


def format_utc(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def parse_iso_utc(raw: str) -> datetime:
    text = raw.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    parsed = datetime.fromisoformat(text)
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed.astimezone(timezone.utc)


def format_fraction(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def _run_git(repo: Path, args: Sequence[str]) -> str:
    cmd = ["git", "-c", "core.quotepath=false", "-C", str(repo), *args]
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip() or f"exit {proc.returncode}"
        raise AuditError(f"git command failed ({' '.join(args)}): {detail}")
    return proc.stdout


def _parse_range(rev_range: str) -> tuple[str, str]:
    text = rev_range.strip()
    if "..." in text or ".." not in text:
        raise AuditError(
            f"invalid --range '{rev_range}': expected '<base>..<head>' (two dots)"
        )
    base, head = text.split("..", 1)
    if not base or not head or ".." in head:
        raise AuditError(
            f"invalid --range '{rev_range}': expected '<base>..<head>' with non-empty endpoints"
        )
    return base, head


def _parse_unified_diff_added(
    diff_text: str,
) -> tuple[dict[str, tuple[str, ...]], dict[str, tuple[str, ...]]]:
    """Extract added lines per file and STATUS-adjacent added lines per file."""
    added_by_file: dict[str, list[str]] = {}
    status_by_file: dict[str, list[str]] = {}
    current_file: str | None = None
    hunk_added: list[str] = []

    def flush_hunk() -> None:
        nonlocal hunk_added
        if current_file is None or not hunk_added:
            hunk_added = []
            return
        added_by_file.setdefault(current_file, []).extend(hunk_added)
        selected_indices: set[int] = set()
        for idx, line in enumerate(hunk_added):
            if STATUS_LINE_RE.search(line):
                selected_indices.add(idx)
                if idx > 0:
                    selected_indices.add(idx - 1)
                if idx + 1 < len(hunk_added):
                    selected_indices.add(idx + 1)
        if selected_indices:
            target = status_by_file.setdefault(current_file, [])
            for idx in sorted(selected_indices):
                target.append(hunk_added[idx])
        hunk_added = []

    for raw_line in diff_text.splitlines():
        if raw_line.startswith("diff --git "):
            flush_hunk()
            current_file = None
            continue
        if raw_line.startswith("+++ "):
            path_part = raw_line[4:].strip()
            if path_part == "/dev/null":
                current_file = None
            elif path_part.startswith("b/"):
                current_file = path_part[2:]
            else:
                current_file = path_part
            continue
        if raw_line.startswith("@@ "):
            flush_hunk()
            continue
        if raw_line.startswith("+") and not raw_line.startswith("+++"):
            if current_file is not None:
                hunk_added.append(raw_line[1:])

    flush_hunk()

    return (
        {k: tuple(v) for k, v in added_by_file.items()},
        {k: tuple(v) for k, v in status_by_file.items()},
    )


def _load_commit_info(repo: Path, sha: str) -> CommitInfo:
    meta = _run_git(
        repo,
        [
            "show",
            "-s",
            f"--format=%H{_FIELD_SEP}%P{_FIELD_SEP}%cI{_FIELD_SEP}%s{_FIELD_SEP}%b",
            sha,
        ],
    )
    parts = meta.rstrip("\n").split(_FIELD_SEP, 4)
    if len(parts) < 5:
        raise AuditError(f"unexpected git show metadata format for {sha}")
    full_sha, parents_raw, ts_raw, subject, body = parts
    parents = tuple(p for p in parents_raw.split(" ") if p)
    timestamp = parse_iso_utc(ts_raw)

    if parents:
        name_out = _run_git(
            repo,
            ["diff", "--no-renames", "--name-only", parents[0], full_sha, "--"],
        )
        diff_out = _run_git(
            repo,
            ["diff", "--no-renames", "-U0", parents[0], full_sha, "--"],
        )
    else:
        name_out = _run_git(
            repo,
            [
                "diff-tree",
                "--no-renames",
                "--no-commit-id",
                "--name-only",
                "-r",
                "--root",
                full_sha,
            ],
        )
        diff_out = _run_git(
            repo,
            ["diff-tree", "--no-renames", "--root", "-p", "-U0", full_sha],
        )

    changed_files = tuple(sorted({line for line in name_out.splitlines() if line}))
    added_by_file, status_by_file = _parse_unified_diff_added(diff_out)
    return CommitInfo(
        sha=full_sha,
        parents=parents,
        timestamp=timestamp,
        subject=subject,
        body=body.strip(),
        changed_files=changed_files,
        added_lines_by_file=added_by_file,
        status_hunk_lines_by_file=status_by_file,
    )


def _extract_receipt_signals(commit: CommitInfo) -> list[str]:
    found: set[str] = set()
    for match in RECEIPT_SIGNAL_RE.finditer(commit.message):
        found.add(match.group(0))
    for line in commit.all_added_lines:
        for match in RECEIPT_SIGNAL_RE.finditer(line):
            found.add(match.group(0))
    return sorted(found)


def _is_erratum_file(rel_path: str) -> bool:
    return bool(ERRATUM_BASENAME_RE.fullmatch(PurePosixPath(rel_path).name))


def _is_non_trivial_path(rel_path: str) -> bool:
    if rel_path in CORE_PATH_SET or rel_path == DEAD_ENDS_PATH:
        return False
    name = PurePosixPath(rel_path).name
    if name in TRIVIAL_BASENAMES or ERRATUM_BASENAME_RE.fullmatch(name):
        return False
    return True


def _is_distinctive_slug(segment: str) -> bool:
    if len(segment) < 6:
        return False
    if segment.lower() in TRIVIAL_DIRS:
        return False
    return ("-" in segment) or ("_" in segment) or any(ch.isdigit() for ch in segment)


def _build_overlap_signature(commit: CommitInfo) -> OverlapSignature:
    paths: set[str] = set()
    basenames: set[str] = set()
    dirs: set[str] = set()
    dir_slugs: set[str] = set()
    ids: set[str] = set()

    for rel_path in commit.changed_files:
        pure = PurePosixPath(rel_path)
        parent = pure.parent.as_posix()
        if parent not in TRIVIAL_DIRS and "/" in parent:
            dirs.add(parent)
        for seg in pure.parent.parts:
            if _is_distinctive_slug(seg):
                dir_slugs.add(seg)
        if _is_non_trivial_path(rel_path):
            paths.add(rel_path)
            basenames.add(pure.name)

    texts = [commit.message, *commit.all_added_lines]
    for text in texts:
        for match in DE_ID_RE.finditer(text):
            ids.add(match.group(0))
        for match in STRUCTURED_ID_RE.finditer(text):
            token = match.group(0)
            if token not in COMMON_NON_TRIAL_IDS:
                ids.add(token)

    return OverlapSignature(
        sha=commit.sha,
        paths=frozenset(paths),
        basenames=frozenset(basenames),
        dirs=frozenset(dirs),
        dir_slugs=frozenset(dir_slugs),
        ids=frozenset(ids),
    )


def _contains_token(text: str, token: str, *, allow_path_chars: bool) -> bool:
    if not token or token not in text:
        return False
    if allow_path_chars:
        pattern = re.compile(
            r"(?<![A-Za-z0-9_./-])" + re.escape(token) + r"(?![A-Za-z0-9_/-])"
        )
    else:
        pattern = re.compile(
            r"(?<![A-Za-z0-9])" + re.escape(token) + r"(?![A-Za-z0-9])"
        )
    return bool(pattern.search(text))


def _contains_sha_prefix(text: str, full_sha: str) -> str | None:
    prefix7 = full_sha[:7]
    if prefix7 not in text:
        return None
    pattern = re.compile(
        r"(?<![0-9a-fA-F])(" + re.escape(prefix7) + r"[0-9a-fA-F]*)(?![0-9a-fA-F])"
    )
    for match in pattern.finditer(text):
        candidate = match.group(1).lower()
        if full_sha.lower().startswith(candidate):
            return candidate
    return None


def _find_retraction_triggers(
    candidate: CommitInfo,
) -> tuple[list[str], list[str], str, list[str]]:
    """Return (triggers, retraction_files, scan_text, erratum_dirs) for a commit."""
    triggers: set[str] = set()
    retraction_files: set[str] = set()
    scan_chunks: list[str] = [candidate.message]
    erratum_dirs: list[str] = []

    for rel_path in candidate.changed_files:
        if _is_erratum_file(rel_path):
            triggers.add("erratum_file")
            retraction_files.add(rel_path)
            parent = PurePosixPath(rel_path).parent.as_posix()
            if parent not in TRIVIAL_DIRS and "/" in parent:
                erratum_dirs.append(parent)
            scan_chunks.extend(candidate.added_lines_by_file.get(rel_path, ()))
        elif rel_path == DEAD_ENDS_PATH:
            triggers.add("dead_ends_json")
            retraction_files.add(rel_path)
            scan_chunks.extend(candidate.added_lines_by_file.get(rel_path, ()))

    for rel_path, hunk_lines in candidate.status_hunk_lines_by_file.items():
        if hunk_lines:
            triggers.add("status_line")
            retraction_files.add(rel_path)
            if rel_path in CORE_PATH_SET:
                scan_chunks.extend(hunk_lines)
            else:
                scan_chunks.extend(candidate.added_lines_by_file.get(rel_path, ()))

    return (
        sorted(triggers),
        sorted(retraction_files),
        "\n".join(scan_chunks),
        erratum_dirs,
    )


def _match_overlaps(
    sig: OverlapSignature,
    scan_text: str,
    erratum_dirs: Sequence[str],
) -> list[str]:
    matched: set[str] = set()

    for ed in erratum_dirs:
        if ed in sig.dirs:
            matched.add(ed)

    for rel_path in sig.paths:
        if _contains_token(scan_text, rel_path, allow_path_chars=True):
            matched.add(rel_path)

    for base in sig.basenames:
        if _contains_token(scan_text, base, allow_path_chars=False):
            matched.add(base)

    for slug in sig.dir_slugs:
        if _contains_token(scan_text, slug, allow_path_chars=False):
            matched.add(slug)

    for ident in sig.ids:
        if _contains_token(scan_text, ident, allow_path_chars=False):
            matched.add(ident)

    sha_hit = _contains_sha_prefix(scan_text, sig.sha)
    if sha_hit is not None:
        matched.add(sha_hit)

    return sorted(matched)


def audit_repo(
    repo: Path,
    rev_range: str = DEFAULT_RANGE,
    window_days: int = DEFAULT_WINDOW_DAYS,
) -> dict[str, object]:
    if window_days < 0:
        raise AuditError(f"--window-days must be >= 0, got {window_days}")
    _, head_ref = _parse_range(rev_range)

    head_meta = _run_git(
        repo,
        ["show", "-s", f"--format=%H{_FIELD_SEP}%cI", head_ref],
    ).strip()
    head_parts = head_meta.split(_FIELD_SEP, 1)
    if len(head_parts) != 2:
        raise AuditError(f"could not resolve head endpoint '{head_ref}'")
    head_sha, head_ts_raw = head_parts
    head_ts = parse_iso_utc(head_ts_raw)

    rev_out = _run_git(repo, ["rev-list", "--first-parent", "--reverse", rev_range])
    shas = [line.strip() for line in rev_out.splitlines() if line.strip()]
    all_commits = [_load_commit_info(repo, sha) for sha in shas]

    window_delta = timedelta(days=window_days)

    # Pre-scan retraction trigger metadata for every commit in the range.
    trigger_cache: list[tuple[list[str], list[str], str, list[str]]] = [
        _find_retraction_triggers(c) for c in all_commits
    ]

    denom_entries: list[dict[str, object]] = []
    for idx, commit in enumerate(all_commits):
        core_touched = sorted(p for p in commit.changed_files if p in CORE_PATH_SET)
        if not core_touched:
            continue

        receipt_signals = _extract_receipt_signals(commit)
        has_receipt_signal = bool(receipt_signals)
        sig = _build_overlap_signature(commit)

        downstream: list[dict[str, object]] = []
        for r_idx in range(idx + 1, len(all_commits)):
            r_commit = all_commits[r_idx]
            if (r_commit.timestamp - commit.timestamp) > window_delta:
                continue
            triggers, r_files, scan_text, erratum_dirs = trigger_cache[r_idx]
            if not triggers:
                continue
            overlaps = _match_overlaps(sig, scan_text, erratum_dirs)
            if not overlaps:
                continue
            downstream.append(
                {
                    "sha": r_commit.sha,
                    "timestamp": format_utc(r_commit.timestamp),
                    "subject": r_commit.subject,
                    "triggers": triggers,
                    "matched_tokens": overlaps,
                    "retraction_files": r_files,
                }
            )

        if downstream:
            retraction_status = "RETRACTED_OR_NARROWED"
        elif (head_ts - commit.timestamp) > window_delta:
            retraction_status = "UNRETR_WITHIN_WINDOW"
        else:
            retraction_status = "WINDOW_OPEN"

        denom_entries.append(
            {
                "sha": commit.sha,
                "timestamp": format_utc(commit.timestamp),
                "subject": commit.subject,
                "core_paths_touched": core_touched,
                "receipt_signals": receipt_signals,
                "has_receipt_signal": has_receipt_signal,
                "downstream_retractions": downstream,
                "retraction_status": retraction_status,
            }
        )

    denom_n = len(denom_entries)
    if denom_n == 0:
        verdict = "WEI"
        bounds: dict[str, object] = {
            "receipt_coverage_bounds": None,
            "retraction_rate_bounds": None,
            "has_receipt_signal_count": 0,
            "missing_signal_count": 0,
            "retracted_count": 0,
            "unretracted_within_window_count": 0,
            "window_open_count": 0,
        }
    else:
        verified = sum(1 for c in denom_entries if c["has_receipt_signal"])
        missing = denom_n - verified
        retracted = sum(
            1 for c in denom_entries if c["retraction_status"] == "RETRACTED_OR_NARROWED"
        )
        unretracted = sum(
            1 for c in denom_entries if c["retraction_status"] == "UNRETR_WITHIN_WINDOW"
        )
        window_open = sum(
            1 for c in denom_entries if c["retraction_status"] == "WINDOW_OPEN"
        )
        cov_exact = format_fraction(Fraction(verified, denom_n))
        retr_low = format_fraction(Fraction(retracted, denom_n))
        retr_high = format_fraction(Fraction(retracted + window_open, denom_n))
        bounds = {
            "receipt_coverage_bounds": [cov_exact, cov_exact],
            "retraction_rate_bounds": [retr_low, retr_high],
            "has_receipt_signal_count": verified,
            "missing_signal_count": missing,
            "retracted_count": retracted,
            "unretracted_within_window_count": unretracted,
            "window_open_count": window_open,
        }
        if retracted > 0:
            verdict = "BEI"
        elif verified == denom_n and window_open == 0:
            verdict = "DING"
        else:
            verdict = "WEI"

    return {
        "schema": SCHEMA,
        "wall_bits": WALL_BITS,
        "walls": list(WALLS),
        "verdict": verdict,
        "range": rev_range,
        "head_sha": head_sha,
        "head_timestamp": format_utc(head_ts),
        "window_days": window_days,
        "core_paths": list(CORE_PATHS),
        "denominator_n": denom_n,
        "commits": denom_entries,
        "bounds": bounds,
        "limits": [
            "Git receipt-signal presence is not a semantic proof of correctness.",
            "Zero out-of-git diary is required; audit covers only first-parent git history in the specified range.",
            "Downstream retraction matching is heuristic over overlapping non-trivial paths, IDs, and SHAs; unmentioned retractions may be missed and coincidental token overlaps may flag false positives.",
            "Commits with status WINDOW_OPEN have not yet completed the observation window and keep the upper retraction bound open.",
        ],
    }


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Zero-ritual Git-native Track 1 decision audit (open-mirror-git-decision-audit/v1)."
    )
    parser.add_argument(
        "--repo",
        default=".",
        help="Path to the git repository (default: .).",
    )
    parser.add_argument(
        "--range",
        dest="rev_range",
        default=DEFAULT_RANGE,
        help=f"Git revision range '<base>..<head>' (default: {DEFAULT_RANGE}).",
    )
    parser.add_argument(
        "--window-days",
        type=int,
        default=DEFAULT_WINDOW_DAYS,
        help=f"Downstream retraction observation window in days (default: {DEFAULT_WINDOW_DAYS}).",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    try:
        report = audit_repo(
            Path(args.repo),
            rev_range=args.rev_range,
            window_days=args.window_days,
        )
    except AuditError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
