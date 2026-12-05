"""Compatibility entrypoint delegating ``python3 -m guarded_alignment`` to ``daoli.cli`` (`RS-B1`)."""
from __future__ import annotations

import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli.cli import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main())
