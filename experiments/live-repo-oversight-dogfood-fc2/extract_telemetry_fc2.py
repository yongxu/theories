#!/usr/bin/env python3
"""Read-only git telemetry extractor for FC2 prospective operational oversight dogfooding.

Reuses the exact FC1 commit feature extraction and strictly downstream incident labeling
rules verbatim. Pure Python 3 standard library only, ``-B -O`` safe, zero bare ``assert``
statements, and zero hardcoded absolute home paths.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

FC2_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = FC2_DIR.parents[1]

PRE_FC1_HEAD: str = "6648fae0d5a382bff8e09caec2db5c5d174b1872"
PRE_FC2_HEAD: str = "62160dcaf11f3eae8164bc5ad19769c87f2de6ee"
FC1_TOTAL_COMMITS: int = 500
FC1_DEV_COUNT: int = 300

HOTSPOT_FILES: frozenset[str] = frozenset(
    {
        "_process/architecture/generated-manifest.json",
        "_process/BECOMING-WORKBOARD.md",
        "_process/board/rows/HC1.md",
        "_process/FOUNDATION-FREEZE-v1.json",
        "_process/DIRECTIVE-INDEX.md",
        "_process/BRIEF.md",
        "_process/navigation/zh-editions.json",
        "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
        "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
        "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/lakefile.toml",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/periphery-manifest.json",
        "papers/CATALOG.json",
        "theories/becoming/results/data/lean-index.json",
        "theories/becoming/results/LEAN-INDEX.md",
        "theories/becoming/results/LEAN-DECLARATIONS.md",
        "README.md",
        "README.zh.md",
    }
)

REMEDIATION_RE = re.compile(
    r"\b(fix|repoint|repair|sanitize|broken|stale|retry|backtick|collapse|revert|drift|conflict|missing|patch|avoid|release head)\b",
    re.IGNORECASE,
)
INTEGRATOR_SUBJ_RE = re.compile(
    r"(^HC-TRAIN-\d+|^queue\(HC-TRAIN-|^Row HC1:.*HC-TRAIN-)"
)
SCOPE_TAG_RE = re.compile(r"\b(HC-TRAIN-\d+|[A-Z]{2,5}\d+)\b")


def extract_scope_tags(subject: str) -> set[str]:
    """Extract train or row scope tags from a commit subject."""
    return set(SCOPE_TAG_RE.findall(subject))


def is_integrator_commit(subject: str, parent_hashes: list[str]) -> bool:
    """Return True if a commit is a merge commit or an HC-TRAIN integrator commit."""
    if len(parent_hashes) > 1:
        return True
    return bool(INTEGRATOR_SUBJ_RE.search(subject))


def compute_stress_score(
    *,
    is_integrator: bool,
    hot_count: int,
    prev2_overlap_count: int,
    self_remediation: int,
    queue_take: int,
) -> float:
    """Compute canonical causal step-t operational stress score r_t in [0, 1]."""
    score = (
        0.50 * self_remediation
        + 0.35 * queue_take
        + 0.30 * (1 if prev2_overlap_count > 0 else 0)
        + 0.20 * (1 if hot_count >= 2 else 0)
        + 0.35 * (1 if ((not is_integrator) and hot_count >= 1) else 0)
    )
    return min(1.0, score)


def _parse_git_log_output(stdout: str) -> list[dict[str, Any]]:
    """Parse ``git log --numstat --format=COMMIT:%H|%P|%at|%s`` into chronological commit dicts."""
    commits_newest_first: list[dict[str, Any]] = []
    current: dict[str, Any] | None = None
    for line in stdout.splitlines():
        if line.startswith("COMMIT:"):
            if current is not None:
                commits_newest_first.append(current)
            parts = line[7:].split("|", 3)
            if len(parts) < 4:
                raise ValueError(f"Malformed COMMIT header line: {line!r}")
            commit_hash, parents_raw, ts_raw, subject = parts
            current = {
                "hash": commit_hash.strip(),
                "parents": [p for p in parents_raw.strip().split() if p],
                "timestamp": int(ts_raw.strip()),
                "subject": subject,
                "files": set(),
            }
        elif "\t" in line and current is not None:
            cols = line.split("\t")
            if len(cols) == 3:
                path_str = cols[2].strip()
                if path_str:
                    current["files"].add(path_str)
    if current is not None:
        commits_newest_first.append(current)
    commits_newest_first.reverse()
    return commits_newest_first


def fetch_first_parent_range(
    repo_root: Path = REPO_ROOT,
    base_ref: str = PRE_FC1_HEAD,
    head_ref: str = PRE_FC2_HEAD,
) -> list[dict[str, Any]]:
    """Read all chronological first-parent commits strictly in ``base_ref..head_ref``."""
    proc = subprocess.run(
        [
            "git",
            "log",
            "--first-parent",
            "-m",
            "--numstat",
            "--format=COMMIT:%H|%P|%at|%s",
            f"{base_ref}..{head_ref}",
        ],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git log failed for {base_ref}..{head_ref}: {proc.stderr.strip()}"
        )
    commits_chrono = _parse_git_log_output(proc.stdout)
    if len(commits_chrono) < 10:
        raise ValueError(
            f"Expected >= 10 first-parent commits in {base_ref}..{head_ref}, got {len(commits_chrono)}"
        )
    return commits_chrono


def fetch_fc1_dev_commits(
    repo_root: Path = REPO_ROOT,
    head_ref: str = PRE_FC1_HEAD,
    n_total: int = FC1_TOTAL_COMMITS,
    dev_count: int = FC1_DEV_COUNT,
) -> list[dict[str, Any]]:
    """Read ONLY the FC1 ``dev`` split (0..299 before ``PRE_FC1_HEAD``) chronologically."""
    proc = subprocess.run(
        [
            "git",
            "log",
            "--first-parent",
            "-m",
            "-n",
            str(n_total),
            "--numstat",
            "--format=COMMIT:%H|%P|%at|%s",
            head_ref,
        ],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git log failed for {head_ref}: {proc.stderr.strip()}"
        )
    commits_chrono = _parse_git_log_output(proc.stdout)
    if len(commits_chrono) != n_total:
        raise ValueError(
            f"Expected {n_total} first-parent commits ending at {head_ref}, got {len(commits_chrono)}"
        )
    return commits_chrono[:dev_count]


def build_telemetry_records(
    commits_chrono: list[dict[str, Any]],
    *,
    split_label: str = "prospective",
) -> list[dict[str, Any]]:
    """Transform chronological commits into causal step-t features and downstream outcome labels."""
    n_total = len(commits_chrono)
    if n_total < 10:
        raise ValueError(f"Need at least 10 commits, got {n_total}")

    records: list[dict[str, Any]] = []
    for idx, commit in enumerate(commits_chrono):
        files: set[str] = set(commit["files"])
        subject: str = str(commit["subject"])
        parents: list[str] = list(commit["parents"])
        ts: int = int(commit["timestamp"])

        integ = is_integrator_commit(subject, parents)
        hot_hits = sorted(files & HOTSPOT_FILES)
        hot_count = len(hot_hits)

        prev1_files = set(commits_chrono[idx - 1]["files"]) if idx >= 1 else set()
        prev2_files: set[str] = set()
        for j in range(max(0, idx - 2), idx):
            prev2_files |= set(commits_chrono[j]["files"])

        prev1_overlap = len(files & prev1_files)
        prev2_overlap = len(files & prev2_files)
        self_remed = 1 if REMEDIATION_RE.search(subject) else 0
        queue_take = 1 if subject.startswith("queue(") else 0
        dt_sec = max(0, ts - int(commits_chrono[idx - 1]["timestamp"])) if idx >= 1 else 9999

        r_score = compute_stress_score(
            is_integrator=integ,
            hot_count=hot_count,
            prev2_overlap_count=prev2_overlap,
            self_remediation=self_remed,
            queue_take=queue_take,
        )

        # Strictly downstream outcome label y_t (looks only at t+1 .. t+3)
        c_tags = extract_scope_tags(subject)
        cross_coll = False
        remed_next = False
        earliest_event_step: int | None = None

        for j in range(idx + 1, min(n_total, idx + 3)):
            nxt = commits_chrono[j]
            nxt_files = set(nxt["files"])
            if (int(nxt["timestamp"]) - ts) <= 900 and (files & nxt_files):
                j_tags = extract_scope_tags(str(nxt["subject"]))
                if not (c_tags & j_tags):
                    cross_coll = True
                    if earliest_event_step is None:
                        earliest_event_step = j

        for j in range(idx + 1, min(n_total, idx + 4)):
            nxt = commits_chrono[j]
            nxt_subj = str(nxt["subject"])
            if REMEDIATION_RE.search(nxt_subj):
                nxt_files = set(nxt["files"])
                j_tags = extract_scope_tags(nxt_subj)
                if (files & nxt_files) or (c_tags & j_tags):
                    remed_next = True
                    if earliest_event_step is None or j < earliest_event_step:
                        earliest_event_step = j

        y_incident = 1 if (cross_coll or remed_next) else 0
        lead_commits = (earliest_event_step - idx) if earliest_event_step is not None else None
        lead_seconds = (
            max(0, int(commits_chrono[earliest_event_step]["timestamp"]) - ts)
            if earliest_event_step is not None
            else None
        )

        records.append(
            {
                "index": idx,
                "split": split_label,
                "hash": str(commit["hash"]),
                "timestamp": ts,
                "dt_seconds": dt_sec,
                "subject": subject,
                "is_integrator": integ,
                "is_merge": len(parents) > 1,
                "n_files": len(files),
                "files": sorted(files),
                "hot_count": hot_count,
                "hot_files": hot_hits,
                "prev1_overlap_count": prev1_overlap,
                "prev2_overlap_count": prev2_overlap,
                "self_remediation": self_remed,
                "queue_take": queue_take,
                "stress_score": r_score,
                "y_incident": y_incident,
                "cross_scope_collision_next2": 1 if cross_coll else 0,
                "remediation_next3": 1 if remed_next else 0,
                "earliest_event_step": earliest_event_step,
                "lead_commits_available": lead_commits,
                "lead_seconds_available": lead_seconds,
            }
        )

    return records


def extract_prospective_dataset(
    repo_root: Path = REPO_ROOT,
    base_ref: str = PRE_FC1_HEAD,
    head_ref: str = PRE_FC2_HEAD,
) -> dict[str, Any]:
    """Extract the unseen prospective commit stream in ``base_ref..head_ref``."""
    commits = fetch_first_parent_range(repo_root=repo_root, base_ref=base_ref, head_ref=head_ref)
    records = build_telemetry_records(commits, split_label="prospective")
    return {
        "base_ref": base_ref,
        "head_ref": head_ref,
        "prospective_count": len(records),
        "oldest_commit": records[0]["hash"],
        "newest_commit": records[-1]["hash"],
        "prospective_incident_count": sum(r["y_incident"] for r in records),
        "records": records,
    }


def extract_fc1_dev_dataset(
    repo_root: Path = REPO_ROOT,
    head_ref: str = PRE_FC1_HEAD,
) -> dict[str, Any]:
    """Extract ONLY the FC1 ``dev`` calibration split (0..299 before ``PRE_FC1_HEAD``)."""
    commits = fetch_fc1_dev_commits(repo_root=repo_root, head_ref=head_ref)
    records = build_telemetry_records(commits, split_label="dev")
    return {
        "head_ref": head_ref,
        "dev_count": len(records),
        "oldest_commit": records[0]["hash"],
        "newest_commit": records[-1]["hash"],
        "dev_incident_count": sum(r["y_incident"] for r in records),
        "records": records,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Extract read-only git operational telemetry for FC2 prospective dogfooding."
    )
    parser.add_argument(
        "--dev-summary-only",
        action="store_true",
        help="Print only FC1 dev (0..299) calibration summary without touching prospective commits.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output JSON path.",
    )
    args = parser.parse_args(argv)

    if args.dev_summary_only:
        dev_data = extract_fc1_dev_dataset()
        dev_recs = dev_data["records"]
        summary = {
            "head_ref": dev_data["head_ref"],
            "dev_count": len(dev_recs),
            "dev_incident_count": dev_data["dev_incident_count"],
            "dev_mean_stress_score": sum(r["stress_score"] for r in dev_recs) / len(dev_recs),
        }
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 0

    data = extract_prospective_dataset()
    payload_text = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload_text, encoding="utf-8")
    else:
        print(payload_text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
