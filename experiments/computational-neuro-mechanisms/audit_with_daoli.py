#!/usr/bin/env python3
"""Post-freeze pure-stdlib auditor invoking `tools/daoli.py` (`audit-trajectory` & `check --verify-lean`).

AI-written (5 December 2026, Phase 3 Empirical Contact).
Strictly `-B -O`-safe (zero bare `assert` statements). Leaves all frozen files in
`FREEZE-SPEC.json` and `results/heldout_results.json` byte-for-byte untouched.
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
    parser = argparse.ArgumentParser(
        description="Post-freeze tools/daoli.py audit for N1-N4 computational neuroscience held-out run"
    )
    parser.add_argument(
        "--results",
        type=Path,
        default=sa.RESULTS_DIR / "heldout_results.json",
    )
    args = parser.parse_args(argv)
    summary = audit_heldout(args.results)
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
