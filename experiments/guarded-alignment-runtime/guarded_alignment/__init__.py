"""Compatibility shim re-exporting top-level `daoli` package (`RS-B1`)."""
from __future__ import annotations

import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import daoli as _daoli  # noqa: E402

if hasattr(_daoli, "__all__"):
    from daoli import *  # noqa: F401, F403, E402
    __all__ = list(_daoli.__all__)


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(getattr(_daoli, "__all__", ())))


def __getattr__(name: str):
    return getattr(_daoli, name)
