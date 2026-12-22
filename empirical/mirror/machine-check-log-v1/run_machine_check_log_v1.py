#!/usr/bin/env python3
"""Runnable snapshot wrapper for Open Mirror machine-check log v1."""

from __future__ import annotations

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.machine_check_log import main as mcl_main


def main() -> int:
    return mcl_main([
        "--repo-root", str(REPO_ROOT),
        "--range", "HEAD~60..HEAD",
        "--short-range", "HEAD~20..HEAD",
        "--out-json", str(HERE / "results" / "machine_check_log_report.json"),
        "--out-md", str(HERE / "RESULTS.md"),
    ])


if __name__ == "__main__":
    raise SystemExit(main())
