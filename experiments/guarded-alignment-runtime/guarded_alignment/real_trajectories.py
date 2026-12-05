"""Compatibility shim delegating `guarded_alignment.real_trajectories` to `daoli.real_trajectories` (`RS-B1`)."""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_target = importlib.import_module("daoli.real_trajectories")
sys.modules[__name__] = _target
