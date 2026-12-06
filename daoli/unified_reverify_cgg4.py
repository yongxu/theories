#!/usr/bin/env python3
"""Read-only empirical re-verification of CGG4 (`Option C`) walls under Unified v4.0 (`Row CGG5`).

Pure Python 3.11+ standard library (`-B -O`-safe, ZERO `assert`, ZERO `float` arithmetic).
Re-exports `run_reverification` and constants from `daoli.unified_compiler` to keep module
imports strictly acyclic.
"""
from __future__ import annotations

from daoli.unified_compiler import (
    EXPECTED_REPLAY_SHA256,
    EXPECTED_RUNS_SHA256,
    _cgg4_dir_clean,
    _fmt_rat_dec4,
    _rat_str,
    _reverify_gate_f5,
    _reverify_wall_e1,
    _reverify_wall_e2,
    _reverify_wall_e3,
    _reverify_wall_e4,
    _reverify_wall_e5,
    _sha256,
    _verify_sha256,
    run_reverification,
)

__all__ = [
    "EXPECTED_REPLAY_SHA256",
    "EXPECTED_RUNS_SHA256",
    "run_reverification",
]
