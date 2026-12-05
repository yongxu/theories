"""Compatibility shim delegating `guarded_alignment.double_kernel` to `daoli.double_kernel` (`RS-B1`)."""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_target = importlib.import_module("daoli.double_kernel")
sys.modules[__name__] = _target
