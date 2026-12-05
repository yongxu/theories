"""Package entrypoint for ``python3 -m daoli``."""
from __future__ import annotations

from .daoli_cli import main

if __name__ == "__main__":
    raise SystemExit(main())
