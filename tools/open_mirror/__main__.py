"""Canonical CLI/MCP entry point for ``python3 -B -O -m tools.open_mirror``."""

from __future__ import annotations

import sys

from tools.non_sovereign_mirror.cli import main

if __name__ == "__main__":
    sys.exit(main())
