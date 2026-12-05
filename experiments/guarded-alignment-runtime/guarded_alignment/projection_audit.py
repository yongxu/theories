"""Compatibility shim delegating `guarded_alignment.projection_audit` to `daoli.projection_audit` (`RS-B1`)."""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_target = importlib.import_module("daoli.projection_audit")
sys.modules[__name__] = _target
