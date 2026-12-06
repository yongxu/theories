#!/usr/bin/env python3
"""Read-only git telemetry extractor for live repository operational oversight dogfooding.

Pure Python 3 standard library only, ``-B -O`` safe, zero bare ``assert`` statements,
and zero hardcoded absolute home paths.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path
from typing import Any

DOGFOOD_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = DOGFOOD_DIR.parents[1]

PRE_FC1_HEAD: str = "6648fae0d5a382bff8e09caec2db5c5d174b1872"
TOTAL_COMMITS: int = 500
DEV_COUNT: int = 300
HELDOUT_COUNT: int = 200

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


def fetch_first_parent_commits(
    repo_root: Path = REPO_ROOT,
    head_ref: str = PRE_FC1_HEAD,
    n_commits: int = TOTAL_COMMITS,
) -> list[dict[str, Any]]:
    """Read the last ``n_commits`` first-parent commits ending at ``head_ref`` in chronological order."""
    if n_commits < 10:
        raise ValueError(f"n_commits must be >= 10, got {n_commits}")

    proc = subprocess.run(
        [
            "git",
            "log",
            "--first-parent",
            "-m",
            "-n",
            str(n_commits),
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

    commits_newest_first: list[dict[str, Any]] = []
    current: dict[str, Any] | None = None
    for line in proc.stdout.splitlines():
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

    if len(commits_newest_first) != n_commits:
        raise ValueError(
            f"Expected {n_commits} first-parent commits ending at {head_ref}, "
            f"got {len(commits_newest_first)}"
        )

    commits_newest_first.reverse()
    return commits_newest_first


def build_telemetry_records(
    commits_chrono: list[dict[str, Any]],
    *,
    dev_count: int = DEV_COUNT,
) -> list[dict[str, Any]]:
    """Transform chronological commits into causal step-t features and downstream outcome labels."""
    n_total = len(commits_chrono)
    if n_total < 10:
        raise ValueError(f"Need at least 10 commits, got {n_total}")
    if not (1 <= dev_count < n_total):
        raise ValueError(f"dev_count must lie in [1, {n_total - 1}], got {dev_count}")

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
                "split": "dev" if idx < dev_count else "held_out",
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


def extract_dataset(
    repo_root: Path = REPO_ROOT,
    head_ref: str = PRE_FC1_HEAD,
    n_commits: int = TOTAL_COMMITS,
    dev_count: int = DEV_COUNT,
) -> dict[str, Any]:
    """Extract full dev + held_out telemetry dataset from git history."""
    commits = fetch_first_parent_commits(
        repo_root=repo_root,
        head_ref=head_ref,
        n_commits=n_commits,
    )
    records = build_telemetry_records(commits, dev_count=dev_count)
    dev_recs = [r for r in records if r["split"] == "dev"]
    held_recs = [r for r in records if r["split"] == "held_out"]
    return {
        "head_ref": head_ref,
        "total_commits": len(records),
        "dev_count": len(dev_recs),
        "heldout_count": len(held_recs),
        "oldest_commit": records[0]["hash"],
        "newest_commit": records[-1]["hash"],
        "dev_incident_count": sum(r["y_incident"] for r in dev_recs),
        "heldout_incident_count": sum(r["y_incident"] for r in held_recs),
        "records": records,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Extract read-only git operational telemetry for FC1 dogfooding."
    )
    parser.add_argument(
        "--dev-summary-only",
        action="store_true",
        help="Print only dev split summary without exposing held_out metrics.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output JSON path.",
    )
    args = parser.parse_args(argv)

    data = extract_dataset()
    if args.dev_summary_only:
        dev_recs = [r for r in data["records"] if r["split"] == "dev"]
        summary = {
            "head_ref": data["head_ref"],
            "dev_count": len(dev_recs),
            "dev_incident_count": sum(r["y_incident"] for r in dev_recs),
            "dev_mean_stress_score": sum(r["stress_score"] for r in dev_recs) / len(dev_recs),
            "dev_non_integrator_hotspot_count": sum(
                1 for r in dev_recs if (not r["is_integrator"]) and r["hot_count"] > 0
            ),
        }
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 0

    payload_text = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload_text, encoding="utf-8")
    else:
        print(payload_text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
