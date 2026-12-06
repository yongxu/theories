#!/usr/bin/env python3
"""Post-freeze pure-stdlib auditor invoking `tools/daoli.py` (`audit-trajectory` & `check --verify-lean`).

AI-written (7 December 2026, Row EVCG1). Strictly `-B -O`-safe (zero bare `assert`).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import score_and_audit as sa  # noqa: E402


def audit_heldout(results_path: Path) -> dict[str, Any]:
    return sa.score_and_audit(results_path, require_heldout=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Post-freeze tools/daoli.py audit for G1-G2")
    parser.add_argument("--results", type=Path, default=sa.RESULTS_DIR / "heldout_results.json")
    args = parser.parse_args(argv)
    print(json.dumps(audit_heldout(args.results), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
