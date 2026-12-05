"""Compatibility aliasing shim for the sealed `guarded_alignment.trajectory_audit` engine (`RS-B1`).

Preserves the exact sealed SHA-256 (`REPAIRED_ENGINE_SHA256`) on
`experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py` so
`python3 -B -O tools/daoli.py audit-llm` verifies the KT engine seal directly while
keeping `daoli.trajectory_audit is guarded_alignment.trajectory_audit`.
"""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[1]
_RUNTIME_ROOT = _REPO_ROOT / "experiments" / "guarded-alignment-runtime"
for _p in (str(_RUNTIME_ROOT), str(_REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

_target = importlib.import_module("guarded_alignment.trajectory_audit")
sys.modules[__name__] = _target
