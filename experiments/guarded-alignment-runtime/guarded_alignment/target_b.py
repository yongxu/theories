"""Compatibility shim delegating `guarded_alignment.target_b` to `daoli.target_b` (`RS-B1`)."""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_target = importlib.import_module("daoli.target_b")
sys.modules[__name__] = _target
