"""Module entrypoint for `python3 -B -O -m agent_guard`."""

from __future__ import annotations

import sys

from .cli import main

if __name__ == "__main__":
    sys.exit(main())
