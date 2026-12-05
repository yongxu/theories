"""Compatibility shim delegating `guarded_alignment.cgg_reference` to `daoli.cgg_reference` (`RS-B1`)."""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_target = importlib.import_module("daoli.cgg_reference")
sys.modules[__name__] = _target
