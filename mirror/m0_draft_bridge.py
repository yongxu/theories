"""Backward-compatible executable shim for `mirror/m0_draft_bridge.py`.

Preserves direct filesystem invocation (`python3 -B mirror/m0_draft_bridge.py`,
used by `wen/crates/daoli-wen-m0/tests/m1_cli_gates.rs`) while keeping the
canonical implementation in `mirror/wen/m0_draft_bridge.py`.

Pure Python 3.11+ standard library only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

from pathlib import Path
import sys

if not __package__:
    _root = str(Path(__file__).resolve().parent.parent)
    if _root not in sys.path:
        sys.path.insert(0, _root)

from mirror.wen.m0_draft_bridge import *  # noqa: F401,F403
from mirror.wen.m0_draft_bridge import main

if __name__ == "__main__":
    raise SystemExit(main())
