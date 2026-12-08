"""Unit tests for the guarded-alignment runtime."""

from __future__ import annotations

import os
from pathlib import Path

_LEAN_REL_DIR = Path("experiments/integrated-correction/general-framework/generative-basis/lean")


def should_skip_live_lean(
    *oleans: str,
    repo_root: Path | None = None,
    require_lake_build: bool = False,
) -> bool:
    """Return True when EXACT_LEAN=0 and required .olean artifacts (or lake build) are unavailable."""
    if os.environ.get("EXACT_LEAN") != "0":
        return False
    if require_lake_build:
        return True
    root = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parents[3]
    lean_dir = root / _LEAN_REL_DIR
    lean_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    mathlib_init = lean_dir / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib" / "Init.olean"
    if not lean_lib.is_dir() or not mathlib_init.is_file():
        return True
    wanted = oleans or ("CompilerTarget.olean",)
    return any(not (lean_lib / rel).is_file() for rel in wanted)

