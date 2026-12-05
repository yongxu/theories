"""Compatibility shim delegating `guarded_alignment.prc_cases` to `daoli.prc_cases` (`RS-B1`)."""
from __future__ import annotations

import importlib
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[4]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_target = importlib.import_module("daoli.prc_cases")
sys.modules[__name__] = _target
